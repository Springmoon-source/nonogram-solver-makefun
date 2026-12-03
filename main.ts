// Nonogram solver: CDCL SAT solver (watched literals, VSIDS, Luby restarts,
// clause learning with LBD-based deletion, phase saving + periodic rephasing)
// over a block-start encoding of each line's clue. Two encodings are used in a
// deterministic portfolio: "both" (prefix variables + pairwise at-most-one and
// ordering clauses) and "pb" (pairwise + bound clauses, no prefix variables).
// Branching is on cell variables only. All budgets are conflict counts, never
// the clock, so two runs on the same set produce identical output.
//
// Memory discipline (the grader gives 512 MB; a big puzzle's pairwise encoding
// has ~2M binary clauses, which as JS arrays of numbers cost ~90 MB of heap
// per solver): static binary clauses are flattened into a CSR Int32Array,
// watcher lists are allocated lazily, the learnt-clause pool is compacted
// when it grows past a fixed size, solved/finished solvers are released, and
// big puzzles are attempted one at a time so at most two big solvers (the two
// encodings of one puzzle) are alive at once. All triggers are deterministic
// counts, never measured memory, so regrades reproduce byte for byte.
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
    this.pool = new Int32Array(1 << 16);
    this.poolLen = 0;
    this.cOff = []; this.cLen = []; this.cAct = []; this.cLbd = []; this.cDel = [];
    // Watcher lists allocated lazily (null until first use): with ~80k
    // variables, two eager arrays-of-arrays would be 320k array objects.
    this.watch = new Array(2 * (nVars + 1)).fill(null);
    this.watchBin = new Array(2 * (nVars + 1)).fill(null);
    // Static binary clauses collected as pairs during encoding, then
    // flattened by finalizeBinaries() into CSR form: for a true literal p,
    // binImp[binOff[p]..binOff[p+1]) are the literals it implies.
    // watchBin then only holds learnt binary clauses (with clause ids).
    this.binPairs = new Int32Array(1 << 16);
    this.binCount = 0;
    this.binOff = null; this.binImp = null;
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
    this.levelStamp = new Int32Array(1024); this.stampId = 0;
    this.tmpLits = [0, 0];
    this.learntBuf = [0]; this.btLevel = 0; this.lbd = 0;
    this.claStamp = new Int32Array(1024); this.claStampId = 0;
    this.candBuf = [];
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
      if (!isLearnt && !this.binOff) {
        if (2 * (this.binCount + 1) > this.binPairs.length) {
          const np = new Int32Array(this.binPairs.length + (this.binPairs.length >> 1));
          np.set(this.binPairs); this.binPairs = np;
        }
        this.binPairs[2 * this.binCount] = lits[0];
        this.binPairs[2 * this.binCount + 1] = lits[1];
        this.binCount++;
        return cid;
      }
      (this.watchBin[lits[0] ^ 1] ??= []).push(lits[1], cid);
      (this.watchBin[lits[1] ^ 1] ??= []).push(lits[0], cid);
      return cid;
    }
    const need = this.poolLen + lits.length;
    if (need > this.pool.length) {
      const np = new Int32Array(Math.max(need, this.pool.length + (this.pool.length >> 1)));
      np.set(this.pool); this.pool = np;
    }
    const off = this.poolLen;
    for (let i = 0; i < lits.length; i++) this.pool[off + i] = lits[i];
    this.poolLen = need;
    const id = this.cOff.length;
    this.cOff.push(off); this.cLen.push(lits.length); this.cAct.push(0); this.cLbd.push(0); this.cDel.push(0);
    (this.watch[lits[0] ^ 1] ??= []).push(id);
    (this.watch[lits[1] ^ 1] ??= []).push(id);
    return id;
  }
  // Pool-direct clause building for encoding: beginClause(), pushLit() per
  // literal, endClause(). Avoids allocating a literal array per clause
  // (a big "pb" encoding adds ~90k long clauses; those arrays get promoted
  // to old space and inflate the heap far beyond the live data).
  beginClause() { this.clauseStart = this.poolLen; }
  pushLit(lit) {
    if (this.poolLen === this.pool.length) {
      const np = new Int32Array(this.pool.length + (this.pool.length >> 1));
      np.set(this.pool); this.pool = np;
    }
    this.pool[this.poolLen++] = lit;
  }
  endClause() {
    const off = this.clauseStart, len = this.poolLen - off;
    if (len === 0) { this.ok = false; return -1; }
    if (len === 1) {
      const lit = this.pool[off];
      this.poolLen = off;
      if (!this.enqueue(lit, -1)) this.ok = false;
      return -1;
    }
    if (len === 2) {
      const a = this.pool[off], b = this.pool[off + 1];
      this.poolLen = off;
      this.addBinary(a, b);
      return -1;
    }
    const id = this.cOff.length;
    this.cOff.push(off); this.cLen.push(len); this.cAct.push(0); this.cLbd.push(0); this.cDel.push(0);
    (this.watch[this.pool[off] ^ 1] ??= []).push(id);
    (this.watch[this.pool[off + 1] ^ 1] ??= []).push(id);
    return id;
  }
  // Static binary clause without allocating a literal array per clause
  // (encoding a big puzzle adds ~1M of them).
  addBinary(a, b) {
    if (2 * (this.binCount + 1) > this.binPairs.length) {
      const np = new Int32Array(this.binPairs.length + (this.binPairs.length >> 1));
      np.set(this.binPairs); this.binPairs = np;
    }
    this.binPairs[2 * this.binCount] = a;
    this.binPairs[2 * this.binCount + 1] = b;
    this.binCount++;
  }
  // Flatten collected static binary clauses into CSR watcher form and drop
  // the pair buffer. Called once at the end of encoding.
  finalizeBinaries() {
    const nLit = 2 * (this.n + 1);
    const off = new Int32Array(nLit + 1);
    for (let i = 0; i < this.binCount; i++) {
      off[(this.binPairs[2 * i] ^ 1) + 1]++;
      off[(this.binPairs[2 * i + 1] ^ 1) + 1]++;
    }
    for (let i = 0; i < nLit; i++) off[i + 1] += off[i];
    const imp = new Int32Array(off[nLit]);
    const cur = off.slice(0, nLit);
    for (let i = 0; i < this.binCount; i++) {
      const a = this.binPairs[2 * i], b = this.binPairs[2 * i + 1];
      imp[cur[a ^ 1]++] = b;
      imp[cur[b ^ 1]++] = a;
    }
    this.binOff = off; this.binImp = imp;
    this.binPairs = null; this.binCount = 0;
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
    const binOff = this.binOff, binImp = this.binImp;
    while (this.qhead < trail.length) {
      const p = trail[this.qhead++];
      let binConfl = false;
      if (binOff) {
        for (let bi = binOff[p]; bi < binOff[p + 1]; bi++) {
          const q = binImp[bi];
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
      }
      const bs = binConfl ? null : watchBin[p];
      if (bs) {
        let bi = 0, bj = 0;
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
      }
      if (binConfl) { confl = -2; this.qhead = trail.length; break; }
      const ws = watch[p];
      if (!ws) continue;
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
            (watch[lit ^ 1] ??= []).push(cid);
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
  // Fills this.learntBuf; backtrack level and LBD land in this.btLevel/lbd.
  analyze(confl) {
    const learnt = this.learntBuf;
    learnt.length = 1; learnt[0] = 0;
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
    this.btLevel = btLevel; this.lbd = lbdLevels + 1;
  }
  reduceDB() {
    if (this.claStamp.length < this.cOff.length)
      this.claStamp = new Int32Array(this.cOff.length * 2);
    const stamp = ++this.claStampId;
    for (const lit of this.trail) { const r = this.reason[lit >> 1]; if (r >= 0) this.claStamp[r] = stamp; }
    const cand = this.candBuf;
    cand.length = 0;
    for (let i = this.learntStart; i < this.cOff.length; i++)
      if (!this.cDel[i] && this.cLbd[i] > 2 && this.claStamp[i] !== stamp) cand.push(i);
    cand.sort((a, b) => this.cAct[a] - this.cAct[b]);
    const del = cand.length >> 1;
    for (let i = 0; i < del; i++) this.cDel[cand[i]] = 1;
    // Learnt clauses are appended to the pool forever; deleted ones keep
    // their literals and watcher entries. Compact deterministically once
    // the pool passes a fixed size: copy live clauses to a fresh pool and
    // rebuild watcher lists from each clause's two watched literals.
    // Clause ids (and therefore reasons) are unchanged.
    if (this.poolLen > 1500000) {
      let live = 0;
      for (let i = 0; i < this.cOff.length; i++)
        if (!this.cDel[i] && this.cOff[i] >= 0) live += this.cLen[i];
      const np = new Int32Array(Math.max(live + (live >> 2), 1 << 16));
      const watch = new Array(2 * (this.n + 1)).fill(null);
      let o = 0;
      for (let i = 0; i < this.cOff.length; i++) {
        if (this.cDel[i] || this.cOff[i] < 0) continue;
        const off = this.cOff[i], len = this.cLen[i];
        for (let k = 0; k < len; k++) np[o + k] = this.pool[off + k];
        this.cOff[i] = o;
        (watch[np[o] ^ 1] ??= []).push(i);
        (watch[np[o + 1] ^ 1] ??= []).push(i);
        o += len;
      }
      this.pool = np; this.poolLen = o; this.watch = watch;
    }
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
        this.analyze(confl);
        const learnt = this.learntBuf, btLevel = this.btLevel, lbd = this.lbd;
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
// clause + at-most-one), consecutive blocks are ordered with a gap, a start
// forces its cells filled and neighbours empty, and a filled cell must be
// covered by a row start and by a column start. Small/medium puzzles use
// pairwise at-most-one and pairwise ordering clauses on top of the prefix
// variables ("both") or bound clauses ("pb"). Big puzzles (area > 2600) use
// the slim form instead: pairwise clauses are quadratic in the number of
// feasible starts and dominate memory, while the prefix encoding ("both")
// and bound clauses ("pb", with a sequential-counter at-most-one) already
// imply them.
function encode(puz, mode, seed) {
  const { w, h, rows, cols } = puz;
  const usePrefix = mode === 'both';
  const slim = w * h > 2600;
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
      const starts = new Int32Array(hi - lo + 1);
      for (let p = lo; p <= hi; p++) starts[p - lo] = nextVar++;
      const prefs = new Int32Array(usePrefix ? hi - lo : 0);
      for (let i = 0; i < prefs.length; i++) prefs[i] = nextVar++;
      const seq = new Int32Array(slim && !usePrefix ? hi - lo : 0);
      for (let i = 0; i < seq.length; i++) seq[i] = nextVar++;
      ln.blocks.push({ len: ln.clue[j], lo, hi, starts, prefs, seq });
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
      S.beginClause();
      for (const sv of b.starts) S.pushLit(pos(sv));
      S.endClause();
      if (!slim) {
        for (let a = 0; a < b.starts.length; a++)
          for (let c = a + 1; c < b.starts.length; c++)
            S.addBinary(neg(b.starts[a]), neg(b.starts[c]));
      } else if (!usePrefix && b.seq.length) {
        // Sequential-counter at-most-one over the start variables.
        const xs = b.starts, ss = b.seq;
        S.addBinary(neg(xs[0]), pos(ss[0]));
        S.addBinary(neg(xs[xs.length - 1]), neg(ss[ss.length - 1]));
        for (let i = 1; i < xs.length - 1; i++) {
          S.addBinary(neg(xs[i]), pos(ss[i]));
          S.addBinary(neg(ss[i - 1]), pos(ss[i]));
          S.addBinary(neg(xs[i]), neg(ss[i - 1]));
        }
      }
      b.starts.forEach((sv, si) => {
        const p = b.lo + si;
        if (usePrefix && p < b.hi) S.addBinary(neg(sv), pos(b.prefs[si]));
        if (usePrefix && p > b.lo) S.addBinary(neg(sv), neg(b.prefs[si - 1]));
        for (let t = 0; t < b.len; t++) {
          const cv = ln.cellAt(p + t);
          S.addBinary(neg(sv), pos(cv));
          cover[cv - 1].push(sv);
        }
        if (p > 0) S.addBinary(neg(sv), neg(ln.cellAt(p - 1)));
        if (p + b.len < ln.n) S.addBinary(neg(sv), neg(ln.cellAt(p + b.len)));
      });
      if (usePrefix) {
        b.prefs.forEach((pv, pi) => {
          if (pi === 0) S.addBinary(neg(pv), pos(b.starts[0]));
          else {
            S.beginClause();
            S.pushLit(neg(pv)); S.pushLit(pos(b.prefs[pi - 1])); S.pushLit(pos(b.starts[pi]));
            S.endClause();
            S.addBinary(neg(b.prefs[pi - 1]), pos(pv));
          }
        });
      }
      if (j + 1 < ln.blocks.length) {
        const nb = ln.blocks[j + 1];
        if (!slim) b.starts.forEach((sv, si) => {
          const p = b.lo + si;
          nb.starts.forEach((nv, ni) => {
            if (nb.lo + ni <= p + b.len) S.addBinary(neg(sv), neg(nv));
          });
        });
        if (usePrefix) {
          for (let q = nb.lo; q < nb.hi; q++) {
            const pIdx = q - b.len - 1 - b.lo;
            if (pIdx < 0 || pIdx >= b.prefs.length) continue;
            S.addBinary(neg(nb.prefs[q - nb.lo]), pos(b.prefs[pIdx]));
          }
        } else {
          nb.starts.forEach((nv, ni) => {
            const q = nb.lo + ni;
            S.beginClause();
            S.pushLit(neg(nv));
            b.starts.forEach((sv, si) => { if (b.lo + si <= q - b.len - 1) S.pushLit(pos(sv)); });
            S.endClause();
          });
          b.starts.forEach((sv, si) => {
            const p = b.lo + si;
            S.beginClause();
            S.pushLit(neg(sv));
            nb.starts.forEach((nv, ni) => { if (nb.lo + ni >= p + b.len + 1) S.pushLit(pos(nv)); });
            S.endClause();
          });
        }
      }
    });
    if (ln.clue.length === 0) for (let i = 0; i < ln.n; i++) S.addClause([neg(ln.cellAt(i))]);
    // A filled cell whose predecessor is empty starts a block here; a filled
    // cell whose successor is empty ends a block here.
    for (let i = 0; i < ln.n; i++) {
      const cv = ln.cellAt(i);
      S.beginClause();
      S.pushLit(neg(cv));
      if (i > 0) S.pushLit(pos(ln.cellAt(i - 1)));
      for (const b of ln.blocks)
        if (i >= b.lo && i <= b.hi) S.pushLit(pos(b.starts[i - b.lo]));
      S.endClause();
      S.beginClause();
      S.pushLit(neg(cv));
      if (i + 1 < ln.n) S.pushLit(pos(ln.cellAt(i + 1)));
      for (const b of ln.blocks) {
        const e = i - b.len + 1;
        if (e >= b.lo && e <= b.hi) S.pushLit(pos(b.starts[e - b.lo]));
      }
      S.endClause();
    }
  });
  for (let c = 0; c < w * h; c++) {
    for (const cover of [coverRow[c], coverCol[c]]) {
      S.beginClause();
      S.pushLit(neg(c + 1));
      for (const sv of cover) S.pushLit(pos(sv));
      S.endClause();
    }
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
  S.finalizeBinaries();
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
// Attempt rounds: [tier, config, additional conflicts]. Small and medium
// puzzles (the solvable tiers) go first with deep budgets, capped at
// PHASE1_CAP units so big puzzles always get a share. Big puzzles are then
// attempted one at a time, each with an equal share of the remaining units,
// and their solvers are released before the next puzzle starts: keeping all
// big solvers alive at once is what blew the 512 MB grader limit.
const PHASE1_ROUNDS = [
  ['small', 'both', 20000],
  ['medium', 'both', 5000],
  ['medium', 'both', 7000],
  ['medium', 'pb', 7000],
  ['medium', 'both', 14000],
  ['medium', 'pb', 14000],
  ['medium', 'both', 30000],
  ['medium', 'pb', 30000],
  ['medium', 'both', 60000],
];
const BIG_ROUNDS = [
  ['both', 2500],
  ['pb', 5000],
  ['both', 5000],
  ['pb', 10000],
  ['both', 10000],
  ['pb', 20000],
  ['both', 20000],
  ['both', 40000],
];
const PHASE1_CAP = 75000;
let unitsUsed = 0;

function writeSolution(p) {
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
// Format-valid placeholder for every instance up front, so even a killed
// run leaves complete output behind; solved grids overwrite theirs at once.
for (const p of puzzles) writeSolution(p);

// One attempt slice, clamped so total units stay within unitCap.
function attempt(p, mode, budget, unitCap) {
  if (p.solved) return;
  const unitCost = (p.area / 2000) * CONFIG_FACTOR[mode];
  if (!p.solvers[mode]) {
    const encodeUnits = p.area / 2;
    if (unitsUsed + encodeUnits > unitCap) return;
    unitsUsed += encodeUnits;
    p.solvers[mode] = encode(p.puz, mode, mode === 'pb' ? 7 : 0);
  }
  const remaining = unitCap - unitsUsed;
  if (remaining <= 0) return;
  const conflicts = Math.min(budget, Math.floor(remaining / unitCost));
  if (conflicts < 200) return;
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
  if (p.solved) {
    writeSolution(p);
    p.solvers = {};
  }
}

// Live heap is only ~55 MB, but with a large heap limit V8 collects old
// space lazily and heapTotal (hence RSS) grows past 300 MB on garbage from
// encoding/solving. Dropping a large ArrayBuffer creates external-memory
// pressure that makes V8 collect promptly. This cannot affect results:
// every budget is a conflict count, never measured memory or time.
function collectHint() { new ArrayBuffer(64 << 20); }

for (const [t, mode, budget] of PHASE1_ROUNDS)
  for (const p of puzzles)
    if (tier(p) === t) attempt(p, mode, budget, PHASE1_CAP);
// Release every small/medium solver before the big tier.
for (const p of puzzles) p.solvers = {};
collectHint();

const bigs = puzzles.filter((p) => tier(p) === 'big');
bigs.forEach((p, i) => {
  const shareCap = unitsUsed + Math.floor((UNIT_BUDGET - unitsUsed) / (bigs.length - i));
  for (const [mode, budget] of BIG_ROUNDS) attempt(p, mode, budget, shareCap);
  p.solvers = {};
  collectHint();
});

for (const p of puzzles) writeSolution(p);
