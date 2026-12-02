// Nonogram solver: CDCL SAT solver (watched literals, VSIDS, Luby restarts,
// clause learning with LBD-based deletion, phase saving + periodic rephasing)
// over a block-start encoding of each line's clue. Two encodings are used in a
// deterministic portfolio: "both" (prefix variables + pairwise at-most-one and
// ordering clauses) and "pb" (pairwise + bound clauses, no prefix variables).
// Branching is on cell variables only. All budgets are conflict counts, never
// the clock, so two runs on the same set produce identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const [w, h] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return { w, h, rows: lines.slice(1, 1 + h).map(clue), cols: lines.slice(1 + h, 1 + h + w).map(clue) };
}

class Solver {
  constructor(nVars) {
    this.n = nVars;
    this.assign = new Int8Array(nVars + 1);
    this.level = new Int32Array(nVars + 1);
    this.reason = new Int32Array(nVars + 1).fill(-1);
    this.phase = new Int8Array(nVars + 1).fill(1);
    this.activity = new Float64Array(nVars + 1);
    this.branchable = new Uint8Array(nVars + 1);
    this.trail = [];
    this.trailLim = [];
    this.qhead = 0;
    this.pool = new Int32Array(1 << 20);
    this.poolLen = 0;
    this.cOff = []; this.cLen = []; this.cAct = []; this.cLbd = []; this.cDel = [];
    this.watch = Array.from({ length: 2 * (nVars + 1) }, () => []);
    this.watchBin = Array.from({ length: 2 * (nVars + 1) }, () => []);
    this.conflA = -1; this.conflB = -1;
    this.varInc = 1;
    this.claInc = 1;
    this.conflicts = 0; this.decisions = 0;
    this.heap = []; this.heapPos = new Int32Array(nVars + 1).fill(-1);
    this.seen = new Uint8Array(nVars + 1);
    this.ok = true;
    this.learntStart = -1;
    this.rngState = 0x9e3779b9;
    this.initPhase = null; this.targetPhase = null;
    this.bestTrail = 0; this.lastRephase = 0; this.rephaseMode = 0;
    this.levelStamp = new Int32Array(100000); this.stampId = 0;
    this.tmpLits = [0, 0];
  }
  rng() {
    let x = this.rngState; x ^= x << 13; x ^= x >>> 17; x ^= x << 5;
    this.rngState = x >>> 0; return this.rngState / 4294967296;
  }
  addClause(lits, isLearnt = false) {
    if (lits.length === 1) { if (!this.enqueue(lits[0], -1)) this.ok = false; return -1; }
    if (lits.length === 2) {
      let cid = -1;
      if (isLearnt) {
        cid = this.cOff.length;
        this.cOff.push(-1); this.cLen.push(2); this.cAct.push(0); this.cLbd.push(0); this.cDel.push(0);
      }
      this.watchBin[lits[0] ^ 1].push(lits[1], cid);
      this.watchBin[lits[1] ^ 1].push(lits[0], cid);
      return cid;
    }
    const need = this.poolLen + lits.length;
    if (need > this.pool.length) {
      const np = new Int32Array(Math.max(need, this.pool.length * 2));
      np.set(this.pool); this.pool = np;
    }
    const off = this.poolLen;
    for (let i = 0; i < lits.length; i++) this.pool[off + i] = lits[i];
    this.poolLen = need;
    const id = this.cOff.length;
    this.cOff.push(off); this.cLen.push(lits.length); this.cAct.push(0); this.cLbd.push(0); this.cDel.push(0);
    this.watch[lits[0] ^ 1].push(id);
    this.watch[lits[1] ^ 1].push(id);
    return id;
  }
  enqueue(lit, reason) {
    const v = lit >> 1, val = (lit & 1) === 0 ? 1 : -1;
    const cur = this.assign[v];
    if (cur !== 0) return cur === val;
    this.assign[v] = val;
    this.level[v] = this.trailLim.length;
    this.reason[v] = reason;
    this.trail.push(lit);
    return true;
  }
  // Returns -1 (no conflict), a clause id, or -2 for a binary-clause conflict
  // (its literals are in conflA/conflB). Binary reasons are encoded in
  // reason[v] as -(otherTrueLit + 2).
  propagate() {
    const assign = this.assign, trail = this.trail, pool = this.pool;
    const cOff = this.cOff, cLen = this.cLen, cDel = this.cDel;
    const watch = this.watch, watchBin = this.watchBin;
    const level = this.level, reason = this.reason, curLvl = this.trailLim.length;
    let confl = -1;
    while (this.qhead < trail.length) {
      const p = trail[this.qhead++];
      const bs = watchBin[p];
      let bi = 0, bj = 0, binConfl = false;
      while (bi < bs.length) {
        const q = bs[bi], cid = bs[bi + 1]; bi += 2;
        if (cid >= 0 && cDel[cid]) continue;
        bs[bj++] = q; bs[bj++] = cid;
        const qa = assign[q >> 1];
        if (qa !== 0) {
          if (((q & 1) === 0) !== (qa === 1)) { this.conflA = p ^ 1; this.conflB = q; binConfl = true; break; }
        } else {
          const v = q >> 1;
          assign[v] = (q & 1) === 0 ? 1 : -1;
          level[v] = curLvl; reason[v] = -(p + 2);
          trail.push(q);
        }
      }
      while (bi < bs.length) bs[bj++] = bs[bi++];
      bs.length = bj;
      if (binConfl) { confl = -2; this.qhead = trail.length; break; }
      const ws = watch[p];
      let i = 0, j = 0;
      while (i < ws.length) {
        const cid = ws[i++];
        if (cDel[cid]) continue;
        const off = cOff[cid], len = cLen[cid];
        if (pool[off] === (p ^ 1)) { pool[off] = pool[off + 1]; pool[off + 1] = p ^ 1; }
        const first = pool[off];
        const fa = assign[first >> 1];
        if (fa !== 0 && ((first & 1) === 0) === (fa === 1)) { ws[j++] = cid; continue; }
        let found = false;
        for (let k = 2; k < len; k++) {
          const lit = pool[off + k], la = assign[lit >> 1];
          if (la === 0 || ((lit & 1) === 0) === (la === 1)) {
            pool[off + 1] = lit; pool[off + k] = p ^ 1;
            watch[lit ^ 1].push(cid);
            found = true; break;
          }
        }
        if (found) continue;
        ws[j++] = cid;
        if (fa !== 0) {
          while (i < ws.length) ws[j++] = ws[i++];
          confl = cid;
          this.qhead = trail.length;
          break;
        } else {
          const v = first >> 1;
          assign[v] = (first & 1) === 0 ? 1 : -1;
          level[v] = curLvl; reason[v] = cid;
          trail.push(first);
        }
      }
      ws.length = j;
      if (confl !== -1) break;
    }
    return confl;
  }
  heapUp(idx) {
    const h = this.heap;
    let i = idx;
    while (i > 0) {
      const par = (i - 1) >> 1;
      if (this.activity[h[par]] >= this.activity[h[i]]) break;
      const tmp = h[par]; h[par] = h[i]; h[i] = tmp;
      this.heapPos[h[par]] = par; this.heapPos[h[i]] = i;
      i = par;
    }
  }
  heapDown(idx) {
    const h = this.heap, n = h.length;
    let i = idx;
    for (;;) {
      const l = 2 * i + 1, r = l + 1;
      let best = i;
      if (l < n && this.activity[h[l]] > this.activity[h[best]]) best = l;
      if (r < n && this.activity[h[r]] > this.activity[h[best]]) best = r;
      if (best === i) break;
      const tmp = h[best]; h[best] = h[i]; h[i] = tmp;
      this.heapPos[h[best]] = best; this.heapPos[h[i]] = i;
      i = best;
    }
  }
  heapPush(v) {
    if (this.heapPos[v] !== -1) return;
    this.heapPos[v] = this.heap.length;
    this.heap.push(v);
    this.heapUp(this.heap.length - 1);
  }
  heapPop() {
    const h = this.heap, top = h[0], last = h.pop();
    this.heapPos[top] = -1;
    if (h.length) { h[0] = last; this.heapPos[last] = 0; this.heapDown(0); }
    return top;
  }
  bumpVar(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 1; i <= this.n; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    const pos = this.heapPos[v];
    if (pos !== -1) this.heapUp(pos);
  }
  cancelUntil(lvl) {
    if (this.trailLim.length <= lvl) return;
    const target = this.trailLim[lvl];
    for (let i = this.trail.length - 1; i >= target; i--) {
      const v = this.trail[i] >> 1;
      this.phase[v] = this.assign[v];
      this.assign[v] = 0;
      this.reason[v] = -1;
      if (this.branchable[v]) this.heapPush(v);
    }
    this.trail.length = target;
    this.qhead = Math.min(this.qhead, target);
    this.trailLim.length = lvl;
  }
  analyze(confl) {
    const learnt = [0];
    let idx = this.trail.length - 1;
    let pathC = 0;
    let p = -1;
    const curLevel = this.trailLim.length;
    if (curLevel + 2 > this.levelStamp.length) this.levelStamp = new Int32Array(curLevel * 2 + 16);
    const stamp = ++this.stampId;
    let lbdLevels = 0;
    do {
      let lits, litsOff = 0, litsLen;
      if (p === -1 && confl === -2) { lits = this.tmpLits; lits[0] = this.conflA; lits[1] = this.conflB; litsLen = 2; }
      else if (confl <= -2) { lits = this.tmpLits; lits[0] = p; lits[1] = (-confl - 2) ^ 1; litsLen = 2; }
      else {
        lits = this.pool; litsOff = this.cOff[confl]; litsLen = this.cLen[confl];
        if (confl >= this.learntStart && this.learntStart !== -1) {
          this.cAct[confl] += this.claInc;
          if (this.cAct[confl] > 1e20) {
            for (let i = this.learntStart; i < this.cAct.length; i++) this.cAct[i] *= 1e-20;
            this.claInc *= 1e-20;
          }
        }
      }
      for (let j = p === -1 ? 0 : 1; j < litsLen; j++) {
        const lit = lits[litsOff + j], v = lit >> 1;
        if (!this.seen[v] && this.level[v] > 0) {
          this.bumpVar(v);
          this.seen[v] = 1;
          if (this.level[v] >= curLevel) pathC++;
          else {
            learnt.push(lit);
            const lv = this.level[v];
            if (this.levelStamp[lv] !== stamp) { this.levelStamp[lv] = stamp; lbdLevels++; }
          }
        }
      }
      while (!this.seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx--];
      this.seen[p >> 1] = 0;
      pathC--;
      confl = this.reason[p >> 1];
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    let btLevel = 0, maxIdx = 1;
    for (let i = 1; i < learnt.length; i++) {
      const lv = this.level[learnt[i] >> 1];
      if (lv > btLevel) { btLevel = lv; maxIdx = i; }
    }
    if (learnt.length > 1) { const t = learnt[1]; learnt[1] = learnt[maxIdx]; learnt[maxIdx] = t; }
    for (let i = 1; i < learnt.length; i++) this.seen[learnt[i] >> 1] = 0;
    return { learnt, btLevel, lbd: lbdLevels + 1 };
  }
  reduceDB() {
    const reasons = new Set();
    for (const lit of this.trail) { const r = this.reason[lit >> 1]; if (r >= 0) reasons.add(r); }
    const cand = [];
    for (let i = this.learntStart; i < this.cOff.length; i++)
      if (!this.cDel[i] && this.cLbd[i] > 2 && !reasons.has(i)) cand.push(i);
    cand.sort((a, b) => this.cAct[a] - this.cAct[b]);
    const del = cand.length >> 1;
    for (let i = 0; i < del; i++) this.cDel[cand[i]] = 1;
  }
  // Solve with an additional conflict budget; resumable after 'unknown'.
  solve(conflictBudget) {
    if (!this.ok) return 'unsat';
    const conflictTarget = this.conflicts + conflictBudget;
    if (!this.initPhase) {
      this.initPhase = this.phase.slice();
      this.targetPhase = this.phase.slice();
    }
    for (let v = 1; v <= this.n; v++) if (this.branchable[v] && !this.assign[v]) this.heapPush(v);
    let confl = this.propagate();
    if (confl !== -1) return 'unsat';
    let lubyIdx = 1;
    let conflictsAtRestart = this.conflicts;
    let nextReduce = this.conflicts + 2000;
    const luby = (i) => {
      let k = 1;
      while ((1 << k) - 1 < i) k++;
      if (i === (1 << k) - 1) return 1 << (k - 1);
      return luby(i - (1 << (k - 1)) + 1);
    };
    while (this.conflicts < conflictTarget) {
      confl = this.propagate();
      if (confl !== -1) {
        this.conflicts++;
        if (this.trailLim.length === 0) return 'unsat';
        const { learnt, btLevel, lbd } = this.analyze(confl);
        this.cancelUntil(btLevel);
        if (learnt.length === 1) {
          if (!this.enqueue(learnt[0], -1)) return 'unsat';
        } else if (learnt.length === 2) {
          const cid = this.addClause(learnt, true);
          this.cLbd[cid] = lbd;
          this.enqueue(learnt[0], -((learnt[1] ^ 1) + 2));
        } else {
          const cid = this.addClause(learnt, true);
          this.cLbd[cid] = lbd;
          this.enqueue(learnt[0], cid);
        }
        this.varInc *= 1 / 0.95;
        this.claInc *= 1 / 0.999;
        if (this.conflicts - conflictsAtRestart >= luby(lubyIdx) * 100) {
          this.cancelUntil(0);
          conflictsAtRestart = this.conflicts;
          lubyIdx++;
          if (this.conflicts - this.lastRephase >= 2000) {
            this.lastRephase = this.conflicts;
            const mode = this.rephaseMode++ % 4;
            for (let v = 1; v <= this.n; v++) {
              if (!this.branchable[v]) continue;
              if (mode === 0) { if (this.targetPhase[v]) this.phase[v] = this.targetPhase[v]; }
              else if (mode === 1) this.phase[v] = this.initPhase[v];
              else if (mode === 2) this.phase[v] = -this.phase[v];
              else this.phase[v] = this.rng() < 0.5 ? 1 : -1;
            }
          }
        }
        if (this.conflicts >= nextReduce) {
          this.reduceDB();
          nextReduce = this.conflicts + 2000;
        }
      } else {
        if (this.trail.length > this.bestTrail) {
          this.bestTrail = this.trail.length;
          for (let v = 1; v <= this.n; v++) if (this.assign[v]) this.targetPhase[v] = this.assign[v];
        }
        let v = -1;
        while (this.heap.length) {
          const cand = this.heapPop();
          if (!this.assign[cand]) { v = cand; break; }
        }
        if (v === -1) {
          let rest = -1;
          for (let i = 1; i <= this.n; i++) if (!this.assign[i]) { rest = i; break; }
          if (rest === -1) return 'sat';
          v = rest;
        }
        this.decisions++;
        this.trailLim.push(this.trail.length);
        this.enqueue(this.phase[v] === 1 ? v * 2 : v * 2 + 1, -1);
      }
    }
    this.cancelUntil(0);
    return 'unknown';
  }
}

// Encoding: cell variables 1..w*h, then per line and block a start variable
// for each feasible start position. A block starts exactly once (at-least-one
// clause + pairwise at-most-one), consecutive blocks are ordered with a gap
// (pairwise clauses, plus prefix variables in "both" mode or bound clauses in
// "pb" mode), a start forces its cells filled and neighbours empty, and a
// filled cell must be covered by a row start and by a column start.
function encode(puz, mode, seed) {
  const { w, h, rows, cols } = puz;
  const usePrefix = mode === 'both';
  const lines = [];
  for (let y = 0; y < h; y++) lines.push({ clue: rows[y], n: w, cellAt: (i) => y * w + i + 1 });
  for (let x = 0; x < w; x++) lines.push({ clue: cols[x], n: h, cellAt: (i) => i * w + x + 1 });
  let nextVar = w * h + 1;
  for (const ln of lines) {
    const k = ln.clue.length;
    ln.blocks = [];
    let prefix = 0;
    const suffix = new Array(k + 1).fill(0);
    for (let j = k - 1; j >= 0; j--) suffix[j] = suffix[j + 1] + ln.clue[j];
    for (let j = 0; j < k; j++) {
      const lo = prefix, hi = ln.n - suffix[j] - (k - 1 - j);
      const starts = [], prefs = [];
      for (let p = lo; p <= hi; p++) starts.push(nextVar++);
      if (usePrefix) for (let p = lo; p < hi; p++) prefs.push(nextVar++);
      ln.blocks.push({ len: ln.clue[j], lo, hi, starts, prefs });
      prefix += ln.clue[j] + 1;
    }
  }
  const S = new Solver(nextVar - 1);
  const pos = (v) => v * 2, neg = (v) => v * 2 + 1;
  const coverRow = Array.from({ length: w * h }, () => []);
  const coverCol = Array.from({ length: w * h }, () => []);
  lines.forEach((ln, li) => {
    const cover = li < h ? coverRow : coverCol;
    ln.blocks.forEach((b, j) => {
      S.addClause(b.starts.map(pos));
      for (let a = 0; a < b.starts.length; a++)
        for (let c = a + 1; c < b.starts.length; c++)
          S.addClause([neg(b.starts[a]), neg(b.starts[c])]);
      b.starts.forEach((sv, si) => {
        const p = b.lo + si;
        if (usePrefix && p < b.hi) S.addClause([neg(sv), pos(b.prefs[si])]);
        if (usePrefix && p > b.lo) S.addClause([neg(sv), neg(b.prefs[si - 1])]);
        for (let t = 0; t < b.len; t++) {
          const cv = ln.cellAt(p + t);
          S.addClause([neg(sv), pos(cv)]);
          cover[cv - 1].push(sv);
        }
        if (p > 0) S.addClause([neg(sv), neg(ln.cellAt(p - 1))]);
        if (p + b.len < ln.n) S.addClause([neg(sv), neg(ln.cellAt(p + b.len))]);
      });
      if (usePrefix) {
        b.prefs.forEach((pv, pi) => {
          if (pi === 0) S.addClause([neg(pv), pos(b.starts[0])]);
          else {
            S.addClause([neg(pv), pos(b.prefs[pi - 1]), pos(b.starts[pi])]);
            S.addClause([neg(b.prefs[pi - 1]), pos(pv)]);
          }
        });
      }
      if (j + 1 < ln.blocks.length) {
        const nb = ln.blocks[j + 1];
        b.starts.forEach((sv, si) => {
          const p = b.lo + si;
          nb.starts.forEach((nv, ni) => {
            if (nb.lo + ni <= p + b.len) S.addClause([neg(sv), neg(nv)]);
          });
        });
        if (usePrefix) {
          for (let q = nb.lo; q < nb.hi; q++) {
            const pIdx = q - b.len - 1 - b.lo;
            if (pIdx < 0 || pIdx >= b.prefs.length) continue;
            S.addClause([neg(nb.prefs[q - nb.lo]), pos(b.prefs[pIdx])]);
          }
        } else {
          nb.starts.forEach((nv, ni) => {
            const q = nb.lo + ni;
            const allowed = b.starts.filter((sv, si) => b.lo + si <= q - b.len - 1);
            S.addClause([neg(nv), ...allowed.map(pos)]);
          });
          b.starts.forEach((sv, si) => {
            const p = b.lo + si;
            const allowed = nb.starts.filter((nv, ni) => nb.lo + ni >= p + b.len + 1);
            S.addClause([neg(sv), ...allowed.map(pos)]);
          });
        }
      }
    });
    if (ln.clue.length === 0) for (let i = 0; i < ln.n; i++) S.addClause([neg(ln.cellAt(i))]);
    // A filled cell whose predecessor is empty starts a block here; a filled
    // cell whose successor is empty ends a block here.
    const startsAt = Array.from({ length: ln.n }, () => []);
    const endsAt = Array.from({ length: ln.n }, () => []);
    for (const b of ln.blocks) b.starts.forEach((sv, si) => {
      startsAt[b.lo + si].push(sv);
      endsAt[b.lo + si + b.len - 1].push(sv);
    });
    for (let i = 0; i < ln.n; i++) {
      const cv = ln.cellAt(i);
      const a = [neg(cv)];
      if (i > 0) a.push(pos(ln.cellAt(i - 1)));
      a.push(...startsAt[i].map(pos));
      S.addClause(a);
      const c = [neg(cv)];
      if (i + 1 < ln.n) c.push(pos(ln.cellAt(i + 1)));
      c.push(...endsAt[i].map(pos));
      S.addClause(c);
    }
  });
  for (let c = 0; c < w * h; c++) {
    if (coverRow[c].length) S.addClause([neg(c + 1), ...coverRow[c].map(pos)]);
    else S.addClause([neg(c + 1)]);
    if (coverCol[c].length) S.addClause([neg(c + 1), ...coverCol[c].map(pos)]);
    else S.addClause([neg(c + 1)]);
  }
  for (let c = 1; c <= w * h; c++) { S.branchable[c] = 1; S.phase[c] = 1; S.activity[c] = 1; }
  for (const ln of lines) for (const b of ln.blocks) for (const sv of b.starts) {
    S.phase[sv] = -1; S.activity[sv] = 0.5;
  }
  if (seed) {
    let st = seed >>> 0 || 1;
    const rnd = () => { st ^= st << 13; st ^= st >>> 17; st ^= st << 5; st >>>= 0; return st / 4294967296; };
    for (let v = 1; v <= S.n; v++) if (S.branchable[v]) S.activity[v] *= 0.25 + rnd() * 1.5;
    S.rngState = (seed * 2654435761) >>> 0 || 1;
  }
  S.learntStart = S.cOff.length;
  return S;
}

function verify(puz, grid) {
  const clueOf = (cells) => {
    const o = []; let r = 0;
    for (const c of cells) { if (c) r++; else if (r) { o.push(r); r = 0; } }
    if (r) o.push(r);
    return o;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < puz.h; y++) {
    const row = [];
    for (let x = 0; x < puz.w; x++) row.push(grid[y * puz.w + x] === 1);
    if (!same(clueOf(row), puz.rows[y])) return false;
  }
  for (let x = 0; x < puz.w; x++) {
    const col = [];
    for (let y = 0; y < puz.h; y++) col.push(grid[y * puz.w + x] === 1);
    if (!same(clueOf(col), puz.cols[x])) return false;
  }
  return true;
}

// Deterministic work budget in abstract units (roughly proportional to time):
// one conflict on a 2000-cell puzzle in "both" mode costs 1 unit.
const UNIT_BUDGET = 110000;
const CONFIG_FACTOR = { both: 1, pb: 0.75 };

const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(inputDir).sort();
const puzzles = ids.map((id) => {
  const puz = parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
  return { id, puz, area: puz.w * puz.h, solvers: {}, solved: null, fallback: null };
});
const tier = (p) => (p.area <= 900 ? 'small' : p.area <= 2600 ? 'medium' : 'big');
// Attempt rounds in priority order: [tier, config, additional conflicts].
// Medium puzzles (solvable but sometimes hard) get deep budgets before big
// puzzles get more than an initial slice.
const ROUNDS = [
  ['small', 'both', 20000],
  ['medium', 'both', 5000],
  ['medium', 'both', 7000],
  ['medium', 'pb', 7000],
  ['big', 'both', 2500],
  ['medium', 'both', 14000],
  ['medium', 'pb', 14000],
  ['big', 'pb', 5000],
  ['big', 'both', 5000],
  ['medium', 'both', 30000],
  ['big', 'both', 10000],
  ['big', 'pb', 10000],
  ['medium', 'pb', 30000],
  ['big', 'both', 20000],
  ['big', 'pb', 20000],
  ['medium', 'both', 60000],
  ['big', 'both', 40000],
];
let unitsUsed = 0;
for (const [t, mode, budget] of ROUNDS) {
  for (const p of puzzles) {
    if (p.solved || tier(p) !== t) continue;
    const unitCost = (p.area / 2000) * CONFIG_FACTOR[mode];
    let conflicts = budget;
    if (!p.solvers[mode]) {
      const encodeUnits = p.area / 2;
      if (unitsUsed + encodeUnits > UNIT_BUDGET) continue;
      unitsUsed += encodeUnits;
      p.solvers[mode] = encode(p.puz, mode, mode === 'pb' ? 7 : 0);
    }
    const remaining = UNIT_BUDGET - unitsUsed;
    if (remaining <= 0) continue;
    conflicts = Math.min(conflicts, Math.floor(remaining / unitCost));
    if (conflicts < 200) continue;
    const solver = p.solvers[mode];
    const before = solver.conflicts;
    const res = solver.solve(conflicts);
    unitsUsed += (solver.conflicts - before) * unitCost;
    if (res === 'sat') {
      const grid = new Int8Array(p.area);
      for (let c = 0; c < p.area; c++) grid[c] = solver.assign[c + 1] === 1 ? 1 : 0;
      if (verify(p.puz, grid)) p.solved = grid;
    }
    if (!p.solved && solver.targetPhase) {
      const grid = new Int8Array(p.area);
      for (let c = 0; c < p.area; c++) grid[c] = solver.targetPhase[c + 1] === 1 ? 1 : 0;
      p.fallback = grid;
      if (verify(p.puz, grid)) p.solved = grid;
    }
  }
}
for (const p of puzzles) {
  const grid = p.solved ?? p.fallback ?? new Int8Array(p.area);
  const rowsOut = [];
  for (let y = 0; y < p.puz.h; y++) {
    let s = '';
    for (let x = 0; x < p.puz.w; x++) s += grid[y * p.puz.w + x] === 1 ? '#' : '.';
    rowsOut.push(s);
  }
  mkdirSync(join(outputDir, p.id), { recursive: true });
  writeFileSync(join(outputDir, p.id, 'solution.txt'), rowsOut.join('\n') + '\n');
}
