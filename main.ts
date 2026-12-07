// Rubik's Cube solver: Kociemba two-phase search, written from scratch in this session.
// Cubie-level coordinates; all move and pruning tables are built at runtime (no tables
// committed, no dependencies, no network, no wall clock). Deterministic: every budget is
// a node count, never a time, so two runs on the same set write identical bytes.
// Input: /input/<id>/cube.txt (54-letter Kociemba facelet string, faces U,R,F,D,L,B).
// Output: /output/<id>/solution.txt, moves separated by spaces, half-turn metric.
//
// Phase 1 reaches the subgroup G1 (corners/edges oriented, slice edges in the slice)
// using coordinates twist (3^7), flip (2^11) and FRtoBR (11880), pruned by a combined
// twist+flip table (2187*2048) and a slice table. Phase 2 finishes inside G1 with
// coordinates URFtoDLF (20160, folded with corner parity) and URtoDF (665280).
// For each phase-1 depth we try a few phase-1 solutions and keep the shortest total,
// so the answer is well under a plain first-solution two-phase solve.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = ['U', "U2", "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];

// The six face turns as cubie permutations / orientation deltas (the cube's own
// definition: a quarter turn of a face as seen looking at it).
const BCP = [
  [3, 0, 1, 2, 4, 5, 6, 7], [4, 1, 2, 0, 7, 5, 6, 3], [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4], [0, 2, 6, 3, 4, 1, 5, 7], [0, 1, 3, 7, 4, 5, 2, 6],
];
const BCO = [
  [0, 0, 0, 0, 0, 0, 0, 0], [2, 0, 0, 1, 1, 0, 0, 2], [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 1, 2, 0, 0, 2, 1],
];
const BEP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BEO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// Facelet positions (Kociemba order, faces U,R,F,D,L,B). Corner facelets and edge
// facelets, plus the colour (face letter) each cubie carries.
const CF = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EF = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CCOL = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const ECOL = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// Binomial coefficients C[n][k] for n <= 12, and factorials.
const CNK = [];
for (let n = 0; n <= 12; n++) {
  CNK.push(new Array(13).fill(0));
  for (let k = 0; k <= n; k++) CNK[n][k] = k === 0 || k === n ? 1 : CNK[n - 1][k - 1] + CNK[n - 1][k];
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const POW3 = [1, 3, 9, 27, 81, 243, 729, 2187];

// ---- cubie helpers (scratch arrays, reused to avoid allocation in hot loops) ----
const _cp = new Array(8), _co = new Array(8), _ep = new Array(12), _eo = new Array(12);
const _ncp = new Array(8), _nco = new Array(8), _nep = new Array(12), _neo = new Array(12);

// Applies move m (0..17) to the cubie state in _cp/_co/_ep/_eo, in place.
function applyMove(m) {
  const f = (m / 3) | 0, pw = m % 3;
  for (let k = 0; k <= pw; k++) {
    for (let i = 0; i < 8; i++) { _ncp[i] = _cp[BCP[f][i]]; _nco[i] = (_co[BCP[f][i]] + BCO[f][i]) % 3; }
    for (let i = 0; i < 12; i++) { _nep[i] = _ep[BEP[f][i]]; _neo[i] = (_eo[BEP[f][i]] + BEO[f][i]) % 2; }
    for (let i = 0; i < 8; i++) { _cp[i] = _ncp[i]; _co[i] = _nco[i]; }
    for (let i = 0; i < 12; i++) { _ep[i] = _nep[i]; _eo[i] = _neo[i]; }
  }
}

// Parses a 54-letter facelet string into the scratch cubie state; false if invalid.
function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return false;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return false;
  for (let i = 0; i < 8; i++) { _cp[i] = 0; _co[i] = 0; }
  for (let i = 0; i < 12; i++) { _ep[i] = 0; _eo[i] = 0; }
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CF[i][ori]] !== 'U' && s[CF[i][ori]] !== 'D') ori++;
    if (ori === 3) return false;
    const c1 = s[CF[i][(ori + 1) % 3]], c2 = s[CF[i][(ori + 2) % 3]];
    let j = -1;
    for (let t = 0; t < 8; t++) if (CCOL[t][0] === s[CF[i][ori]] && CCOL[t][1] === c1 && CCOL[t][2] === c2) { j = t; break; }
    if (j < 0 || seenC.has(j)) return false;
    seenC.add(j);
    _cp[i] = j; _co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EF[i][0]], b = s[EF[i][1]];
    let j = -1, o = 0;
    for (let t = 0; t < 12; t++) if (ECOL[t][0] === a && ECOL[t][1] === b) { j = t; break; }
    if (j < 0) {
      for (let t = 0; t < 12; t++) if (ECOL[t][0] === b && ECOL[t][1] === a) { j = t; o = 1; break; }
    }
    if (j < 0 || seenE.has(j)) return false;
    seenE.add(j);
    _ep[i] = j; _eo[i] = o;
  }
  return true;
}

function isSolvedScratch() {
  for (let i = 0; i < 8; i++) if (_cp[i] !== i || _co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (_ep[i] !== i || _eo[i] !== 0) return false;
  return true;
}

// ---- coordinates ----
function twistOf(co) { let t = 0; for (let i = 0; i < 7; i++) t += co[i] * POW3[i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 0; i < 11; i++) f += eo[i] << i; return f; }

function combIndex(pos, k) {
  let idx = 0;
  for (let j = 0; j < k; j++) idx += CNK[pos[j]][j + 1];
  return idx;
}
function permIndex(ids, universe) {
  // Lehmer code of ids (in position order) relative to the sorted universe.
  let idx = 0;
  const rest = universe.slice();
  for (let i = 0; i < ids.length; i++) {
    const p = rest.indexOf(ids[i]);
    idx += p * FACT[rest.length - 1];
    rest.splice(p, 1);
  }
  return idx;
}
function sliceOf(ep) {
  const pos = [], ids = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { pos.push(i); ids.push(ep[i]); }
  return combIndex(pos, 4) * 24 + permIndex(ids, [8, 9, 10, 11]);
}
function urfOf(cp) {
  const pos = [], ids = [];
  for (let i = 0; i < 8; i++) if (cp[i] <= 5) { pos.push(i); ids.push(cp[i]); }
  return combIndex(pos, 6) * 720 + permIndex(ids, [0, 1, 2, 3, 4, 5]);
}
function urdOf(ep) {
  const pos = [], ids = [];
  for (let i = 0; i < 12; i++) if (ep[i] <= 5) { pos.push(i); ids.push(ep[i]); }
  return combIndex(pos, 6) * 720 + permIndex(ids, [0, 1, 2, 3, 4, 5]);
}
function parityOf(cp) {
  let inv = 0;
  for (let i = 0; i < 8; i++) for (let j = i + 1; j < 8; j++) if (cp[i] > cp[j]) inv++;
  return inv & 1;
}

// ---- coordinate -> representative cubie (for building move tables) ----
function unrankComb(idx, n, k) {
  const pos = new Array(k);
  let rest = idx;
  for (let j = k; j >= 1; j--) {
    let v = n - 1;
    while (CNK[v][j] > rest) v--;
    pos[j - 1] = v;
    rest -= CNK[v][j];
    n = v;
  }
  return pos;
}
function unrankPerm(idx, universe) {
  const rest = universe.slice(), out = [];
  for (let i = 0; i < universe.length; i++) {
    const f = FACT[rest.length - 1];
    const d = (idx / f) | 0;
    idx %= f;
    out.push(rest[d]);
    rest.splice(d, 1);
  }
  return out;
}
function setIdentityScratch() {
  for (let i = 0; i < 8; i++) { _cp[i] = i; _co[i] = 0; }
  for (let i = 0; i < 12; i++) { _ep[i] = i; _eo[i] = 0; }
}
function setTwist(t) {
  setIdentityScratch();
  let s = 0;
  for (let i = 0; i < 7; i++) { _co[i] = t % 3; s += _co[i]; t = (t / 3) | 0; }
  _co[7] = (3 - (s % 3)) % 3;
}
function setFlip(f) {
  setIdentityScratch();
  let s = 0;
  for (let i = 0; i < 11; i++) { _eo[i] = f & 1; s += _eo[i]; f >>= 1; }
  _eo[11] = s & 1;
}
function setSlice(c) {
  setIdentityScratch();
  const pos = unrankComb((c / 24) | 0, 12, 4);
  const ids = unrankPerm(c % 24, [8, 9, 10, 11]);
  const rest = [0, 1, 2, 3, 4, 5, 6, 7];
  let r = 0;
  for (let i = 0; i < 12; i++) {
    const p = pos.indexOf(i);
    _ep[i] = p >= 0 ? ids[p] : rest[r++];
  }
}
function setUrf(c) {
  setIdentityScratch();
  const pos = unrankComb((c / 720) | 0, 8, 6);
  const ids = unrankPerm(c % 720, [0, 1, 2, 3, 4, 5]);
  const rest = [6, 7];
  let r = 0;
  for (let i = 0; i < 8; i++) {
    const p = pos.indexOf(i);
    _cp[i] = p >= 0 ? ids[p] : rest[r++];
  }
}
function setUrd(c) {
  setIdentityScratch();
  const pos = unrankComb((c / 720) | 0, 12, 6);
  const ids = unrankPerm(c % 720, [0, 1, 2, 3, 4, 5]);
  const rest = [6, 7, 8, 9, 10, 11];
  let r = 0;
  for (let i = 0; i < 12; i++) {
    const p = pos.indexOf(i);
    _ep[i] = p >= 0 ? ids[p] : rest[r++];
  }
}

// ---- move tables (built once at runtime) ----
let twistMove, flipMove, sliceMove, urfMove, urdMove;
let tfPrun, slicePrun, urfPrun, urdPrun;

function buildMoveTables() {
  twistMove = new Int16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    setTwist(t);
    for (let m = 0; m < 18; m++) {
      const sCp = _cp.slice(), sCo = _co.slice(), sEp = _ep.slice(), sEo = _eo.slice();
      applyMove(m);
      twistMove[t * 18 + m] = twistOf(_co);
      for (let i = 0; i < 8; i++) { _cp[i] = sCp[i]; _co[i] = sCo[i]; }
      for (let i = 0; i < 12; i++) { _ep[i] = sEp[i]; _eo[i] = sEo[i]; }
    }
  }
  flipMove = new Int16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    setFlip(f);
    for (let m = 0; m < 18; m++) {
      const sCp = _cp.slice(), sCo = _co.slice(), sEp = _ep.slice(), sEo = _eo.slice();
      applyMove(m);
      flipMove[f * 18 + m] = flipOf(_eo);
      for (let i = 0; i < 8; i++) { _cp[i] = sCp[i]; _co[i] = sCo[i]; }
      for (let i = 0; i < 12; i++) { _ep[i] = sEp[i]; _eo[i] = sEo[i]; }
    }
  }
  sliceMove = new Int16Array(11880 * 18);
  for (let s = 0; s < 11880; s++) {
    setSlice(s);
    for (let m = 0; m < 18; m++) {
      const sEp = _ep.slice();
      applyMove(m);
      sliceMove[s * 18 + m] = sliceOf(_ep);
      for (let i = 0; i < 12; i++) _ep[i] = sEp[i];
      for (let i = 0; i < 8; i++) { _cp[i] = i; _co[i] = 0; }
      for (let i = 0; i < 12; i++) _eo[i] = 0;
    }
  }
  urfMove = new Int16Array(20160 * 18);
  for (let u = 0; u < 20160; u++) {
    setUrf(u);
    for (let m = 0; m < 18; m++) {
      const sCp = _cp.slice();
      applyMove(m);
      urfMove[u * 18 + m] = urfOf(_cp);
      for (let i = 0; i < 8; i++) _cp[i] = sCp[i];
      for (let i = 0; i < 12; i++) { _ep[i] = i; _eo[i] = 0; }
      for (let i = 0; i < 8; i++) _co[i] = 0;
    }
  }
  // URtoDF move table, phase-2 moves only (U,U2,U',D,D2,D',R2,L2,F2,B2), stored
  // as 10 columns. Edge-only application via composed permutations.
  const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
  urdMove = new Int32Array(665280 * 10);
  const ep2 = new Array(12);
  for (let u = 0; u < 665280; u++) {
    setUrd(u);
    for (let j = 0; j < 10; j++) {
      const p = P2EPERM[j];
      for (let i = 0; i < 12; i++) ep2[i] = _ep[p[i]];
      urdMove[u * 10 + j] = urdOf(ep2);
    }
  }
}

// Composed edge permutations of the 10 phase-2 moves (newEp[i] = oldEp[p[i]]),
// and the inverse phase-2 move index for each (U<->U', D<->D', halves self-inverse).
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const P2EPERM = P2.map((m) => {
  const f = (m / 3) | 0, pw = m % 3;
  let p = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  for (let k = 0; k <= pw; k++) p = p.map((x) => BEP[f][x]);
  return p;
});
const P2INV = [2, 1, 0, 5, 4, 3, 6, 7, 8, 9];

// Breadth-first pruning table over a coordinate space.
// next(state, move) -> new state; moves: array of move indices; size: state count.
function bfsPrun(size, moves, next) {
  const prun = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  prun[0] = 0;
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const s = queue[head++];
    const d = prun[s];
    for (let j = 0; j < moves.length; j++) {
      const ns = next(s, moves[j], j);
      if (prun[ns] < 0) { prun[ns] = d + 1; queue[tail++] = ns; }
    }
  }
  return prun;
}

const ALL18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];

function buildPrunTables() {
  // Slice pruning: distance to the goal SET (slice edges in the slice, any order),
  // i.e. combination 494 (positions [8,9,10,11]) with any of the 24 permutations.
  // BFS seeded from all 24 goal states.
  slicePrun = new Int8Array(11880).fill(-1);
  {
    const queue = new Int32Array(11880);
    let head = 0, tail = 0;
    for (let p = 0; p < 24; p++) { slicePrun[494 * 24 + p] = 0; queue[tail++] = 494 * 24 + p; }
    while (head < tail) {
      const s = queue[head++];
      const d = slicePrun[s];
      for (let m = 0; m < 18; m++) {
        const ns = sliceMove[s * 18 + m];
        if (slicePrun[ns] < 0) { slicePrun[ns] = d + 1; queue[tail++] = ns; }
      }
    }
  }
  // Combined twist+flip table: state = twist * 2048 + flip.
  const N = 2187 * 2048;
  tfPrun = new Int8Array(N).fill(-1);
  const queue = new Int32Array(N);
  tfPrun[0] = 0;
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const s = queue[head++];
    const d = tfPrun[s];
    const tw = (s / 2048) | 0, fl = s % 2048;
    const baseT = tw * 18, baseF = fl * 18;
    for (let m = 0; m < 18; m++) {
      const ns = twistMove[baseT + m] * 2048 + flipMove[baseF + m];
      if (tfPrun[ns] < 0) { tfPrun[ns] = d + 1; queue[tail++] = ns; }
    }
  }
  // Phase-2 tables: URFtoDLF folded with corner parity (state = urf * 2 + parity).
  urfPrun = bfsPrun(20160 * 2, P2, (s, m) => {
    const par = s & 1, urf = s >> 1;
    return urfMove[urf * 18 + m] * 2 + (par ^ (m % 3 !== 1 ? 1 : 0));
  });
  urdPrun = bfsPrun(665280, P2, (s, m, j) => urdMove[s * 10 + j]);
}

// ---- search ----
// Deterministic work budgets (node counts, never wall time).
const NODE_BUDGET = 10000000; // per cube, phase 1 + phase 2 together
const P2_NODE_CAP = 300000;  // per single phase-2 call in the optimisation loop
const P2_NODE_CAP_FIRST = 2000000; // per phase-2 call while securing the first solution
const MAX_P1_SOLS = 10;      // phase-1 solutions tried per depth
let nodes = 0;
let aborted = false;
let p2Start = 0;
let p2Over = false;
let p2Cap = P2_NODE_CAP;

const p1Path = new Array(14);
const p2Path = new Array(24);
let p2Top = 0;
let bestTotal = 99;
let bestSol = null;

// Canonical move order: never the same face twice, and opposite faces only in the
// order U D, R L, F B (any sequence rewrites to one obeying this, same length).
function faceBlocked(face, prevFace) {
  if (prevFace < 0) return false;
  if (face === prevFace) return true;
  if (prevFace >= 3 && face === prevFace - 3) return true;
  return false;
}

// Phase-2 IDA* from (urf, urd, par) with the edge array carried alongside: the
// coordinates give the pruning, the array gives the exact goal check (the three
// coordinates alone do not determine the cube: a slice 3-cycle with DL/DB fixed
// satisfies urf=urd=par=0 but is not solved). Goal = the cube really solved.
const _ep2 = new Array(12);
const _ep2t = new Array(12);
function searchP2(urf, urd, par, ep0, maxDepth, cap) {
  for (let j = 0; j < 12; j++) _ep2[j] = ep0[j];
  p2Start = nodes;
  p2Over = false;
  p2Cap = cap === undefined ? P2_NODE_CAP : cap;
  for (let d = Math.max(urfPrun[urf * 2 + par], urdPrun[urd]); d <= maxDepth; d++) {
    p2Top = d;
    if (dfsP2(urf, urd, par, d, -1)) return p2Path.slice(0, d);
    if (p2Over || aborted) break;
  }
  return null;
}
function dfsP2(urf, urd, par, depth, prevFace) {
  if (aborted || p2Over) return false;
  nodes++;
  if (nodes > NODE_BUDGET) { aborted = true; return false; }
  if (nodes - p2Start > p2Cap) { p2Over = true; return false; }
  if (depth === 0) {
    return urf === 0 && urd === 0 && par === 0 &&
      _ep2[6] === 6 && _ep2[7] === 7 && _ep2[8] === 8 && _ep2[9] === 9 && _ep2[10] === 10 && _ep2[11] === 11;
  }
  if (Math.max(urfPrun[urf * 2 + par], urdPrun[urd]) > depth) return false;
  for (let j = 0; j < 10; j++) {
    const m = P2[j];
    const face = (m / 3) | 0;
    if (faceBlocked(face, prevFace)) continue;
    const nurf = urfMove[urf * 18 + m];
    const nurd = urdMove[urd * 10 + j];
    const npar = par ^ (m % 3 !== 1 ? 1 : 0);
    const p = P2EPERM[j];
    for (let i = 0; i < 12; i++) _ep2t[i] = _ep2[p[i]];
    for (let i = 0; i < 12; i++) _ep2[i] = _ep2t[i];
    p2Path[p2Top - depth] = m;
    if (dfsP2(nurf, nurd, npar, depth - 1, face)) return true;
    const ip = P2EPERM[P2INV[j]];
    for (let i = 0; i < 12; i++) _ep2t[i] = _ep2[ip[i]];
    for (let i = 0; i < 12; i++) _ep2[i] = _ep2t[i];
  }
  return false;
}

// Phase-1 IDA* to exactly targetDepth; calls onSol(path) for each solution found.
// Returns true when the caller wants the enumeration to stop.
function dfsP1(tw, fl, sl, depth, prevFace, targetDepth, onSol) {
  if (aborted) return true;
  nodes++;
  if (nodes > NODE_BUDGET) { aborted = true; return true; }
  if (depth === 0) {
    // Phase 1 reaches G1: corners/edges oriented and the slice edges in the slice
    // (combination 494 = positions [8,9,10,11], any of the 24 orders).
    if (tw === 0 && fl === 0 && (sl / 24 | 0) === 494) return onSol(p1Path.slice(0, targetDepth));
    return false;
  }
  if (Math.max(tfPrun[tw * 2048 + fl], slicePrun[sl]) > depth) return false;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (faceBlocked(face, prevFace)) continue;
    const ntw = twistMove[tw * 18 + m];
    const nfl = flipMove[fl * 18 + m];
    const nsl = sliceMove[sl * 18 + m];
    p1Path[targetDepth - depth] = m;
    if (dfsP1(ntw, nfl, nsl, depth - 1, face, targetDepth, onSol)) return true;
  }
  return false;
}

// Solves one cube given as cubie arrays; returns the move-number array.
function solveCube(cp0, co0, ep0, eo0) {
  nodes = 0;
  aborted = false;
  bestTotal = 99;
  bestSol = null;
  const tw0 = twistOf(co0), fl0 = flipOf(eo0), sl0 = sliceOf(ep0);
  const p1min = Math.max(tfPrun[tw0 * 2048 + fl0], slicePrun[sl0]);
  // Replay a phase-1 solution on the real cube and complete it in phase 2.
  // Returns true when a solution was found (best updated).
  const tryP1 = (path1, d1, cap) => {
    for (let i = 0; i < 8; i++) { _cp[i] = cp0[i]; _co[i] = co0[i]; }
    for (let i = 0; i < 12; i++) { _ep[i] = ep0[i]; _eo[i] = eo0[i]; }
    for (const m of path1) applyMove(m);
    // Defensive: a phase-1 solution must land in G1 (orientations 0).
    if (_co.some((x) => x !== 0) || _eo.some((x) => x !== 0)) return false;
    const urf = urfOf(_cp), urd = urdOf(_ep), par = parityOf(_cp);
    const ep1 = _ep.slice();
    const limit = bestTotal - 1 - d1;
    if (limit < 0) return false;
    const sol2 = searchP2(urf, urd, par, ep1, limit, cap);
    if (sol2 !== null) {
      bestTotal = d1 + sol2.length;
      bestSol = path1.concat(sol2);
      return true;
    }
    return false;
  };
  // Stage A: secure one valid solution first (first phase-1 solutions at minimal
  // depth, generous phase-2 cap). This is the safety net: a cube must never be
  // left unanswered because the optimiser burnt the budget.
  if (!aborted) {
    let triedA = 0;
    dfsP1(tw0, fl0, sl0, p1min, -1, p1min, (path1) => {
      triedA++;
      if (tryP1(path1, p1min, P2_NODE_CAP_FIRST)) return true;
      if (triedA >= 4 || aborted) return true;
      return false;
    });
  }
  // Stage B: optimise. More phase-1 solutions per depth, deeper phase-1 depths,
  // each phase-2 call capped so a bad phase-1 state cannot eat the budget.
  for (let d1 = p1min; d1 < bestTotal && d1 <= 13; d1++) {
    let tried = 0;
    dfsP1(tw0, fl0, sl0, d1, -1, d1, (path1) => {
      tried++;
      tryP1(path1, d1, P2_NODE_CAP);
      if (tried >= MAX_P1_SOLS || aborted) return true;
      return false;
    });
    if (aborted) break;
  }
  return bestSol;
}

// ---- main: read /input, solve every instance, write /output ----
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildMoveTables();
buildPrunTables();

for (const id of readdirSync(I).sort()) {
  let sol = [];
  const text = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  if (fromFacelets(text) && !isSolvedScratch()) {
    const cp0 = _cp.slice(), co0 = _co.slice(), ep0 = _ep.slice(), eo0 = _eo.slice();
    const found = solveCube(cp0, co0, ep0, eo0);
    if (found !== null) sol = found;
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), sol.map((m) => MOVE_NAMES[m]).join(' ') + '\n');
}
