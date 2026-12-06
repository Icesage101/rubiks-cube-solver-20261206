// Rubik's Cube solver for make.fun rubiks-cube-solver-01-run-20261206.
// Kociemba's two-phase algorithm written from its own definitions (cubie model,
// twist/flip/slice coordinates, BFS pruning tables, IDA* phase 1 + phase 2).
// No kit starter or baseline code is used; the tables are the cube's geometry.
//
// Phase 1 reaches the subgroup <U,D,R2,F2,L2,B2> (twist 0, flip 0, slice edges
// home); phase 2 finishes inside it. Each search enumerates phase-1 solutions
// to depth 12, completes each in phase 2, and keeps the shortest total until a
// fixed NODE budget is spent. Budgets are node counts only, never the clock or
// randomness, so two runs write identical bytes. Six searches per cube (three
// phase-1 axes by face relabelling, direct and inverse cube) share one best
// length: later searches only look for strictly shorter solutions, which prunes
// their phase-2 work and leaves more of their budget for phase 1. The budget is
// deliberately conservative: a previous run at a much larger budget timed out
// on the final set, so this entry trades a little score for a wide time margin.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const moveFace = (m: number): number => (m / 3) | 0;

// Cubie model. Corner slots URF UFL ULB UBR DFR DLF DBL DRB (0..7); edge slots
// UR UF UL UB DR DF DL DB FR FL BL BR (0..11). A face turn is stored as the
// cubie that moves INTO each slot, with the orientation it gains.
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 moves (move m = face*3 + power; power 0 quarter, 1 half, 2 counter)
// as flat cubie tables, composed from the six clockwise turns.
const MOVE_CP = new Int8Array(18 * 8);
const MOVE_CO = new Int8Array(18 * 8);
const MOVE_EP = new Int8Array(18 * 12);
const MOVE_EO = new Int8Array(18 * 12);
for (let f = 0; f < 6; f++) {
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let p = 0; p < 3; p++) {
    const ncp = new Array<number>(8);
    const nco = new Array<number>(8);
    const nep = new Array<number>(12);
    const neo = new Array<number>(12);
    for (let i = 0; i < 8; i++) {
      ncp[i] = BASIC_CP[f][cp[i]];
      nco[i] = (BASIC_CO[f][cp[i]] + co[i]) % 3;
    }
    for (let i = 0; i < 12; i++) {
      nep[i] = BASIC_EP[f][ep[i]];
      neo[i] = (BASIC_EO[f][ep[i]] + eo[i]) % 2;
    }
    cp = ncp; co = nco; ep = nep; eo = neo;
    const m = f * 3 + p;
    for (let i = 0; i < 8; i++) { MOVE_CP[m * 8 + i] = cp[i]; MOVE_CO[m * 8 + i] = co[i]; }
    for (let i = 0; i < 12; i++) { MOVE_EP[m * 12 + i] = ep[i]; MOVE_EO[m * 12 + i] = eo[i]; }
  }
}

// Apply move m in place to a cube held in four plain arrays. Only used while
// building tables, never inside a search, so scratch arrays are shared.
const S_CP = new Array<number>(8);
const S_CO = new Array<number>(8);
const S_EP = new Array<number>(12);
const S_EO = new Array<number>(12);
function applyMove(cp: number[], co: number[], ep: number[], eo: number[], m: number): void {
  const b8 = m * 8;
  const b12 = m * 12;
  for (let i = 0; i < 8; i++) {
    S_CP[i] = cp[MOVE_CP[b8 + i]];
    S_CO[i] = (co[MOVE_CP[b8 + i]] + MOVE_CO[b8 + i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    S_EP[i] = ep[MOVE_EP[b12 + i]];
    S_EO[i] = (eo[MOVE_EP[b12 + i]] + MOVE_EO[b12 + i]) % 2;
  }
  for (let i = 0; i < 8; i++) { cp[i] = S_CP[i]; co[i] = S_CO[i]; }
  for (let i = 0; i < 12; i++) { ep[i] = S_EP[i]; eo[i] = S_EO[i]; }
}

// Combinatorics for permutation coordinates, allocation-free via scratch.
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function cnk(n: number, k: number): number {
  if (k < 0 || k > n) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = 0; i < k; i++) s = (s * (n - i)) / (i + 1);
  return s;
}
const POS = new Int8Array(8);
const VALS = new Int8Array(8);
// Permutation index of cubies lo..hi inside perm[0..n-1]: combination rank of
// their slots times k! plus Lehmer rank of their order.
function permGet(perm: number[], n: number, lo: number, hi: number): number {
  const k = hi - lo + 1;
  let t = 0;
  for (let j = 0; j < n; j++) {
    const v = perm[j];
    if (v >= lo && v <= hi) { POS[t] = j; VALS[t] = v - lo; t++; }
  }
  let comb = 0;
  for (let i = 0; i < k; i++) comb += cnk(POS[i], i + 1);
  let leh = 0;
  for (let i = 0; i < k; i++) {
    let c = 0;
    for (let u = i + 1; u < k; u++) if (VALS[u] < VALS[i]) c++;
    leh += c * FACT[k - 1 - i];
  }
  return comb * FACT[k] + leh;
}
// Inverse of permGet. Untracked slots get the remaining cubies in order, or -1
// when fillRest is false.
function permSet(perm: number[], n: number, lo: number, hi: number, index: number, fillRest: boolean): void {
  const k = hi - lo + 1;
  let rem = index % FACT[k];
  let comb = (index / FACT[k]) | 0;
  for (let t = k - 1; t >= 0; t--) {
    let p = t;
    while (p + 1 < n && cnk(p + 1, t + 1) <= comb) p++;
    POS[t] = p;
    comb -= cnk(p, t + 1);
  }
  const avail = [0, 1, 2, 3, 4, 5, 6, 7];
  for (let t = 0; t < k; t++) {
    const f = FACT[k - 1 - t];
    const d = (rem / f) | 0;
    rem -= d * f;
    VALS[t] = avail[d];
    avail.splice(d, 1);
  }
  for (let j = 0; j < n; j++) perm[j] = -1;
  for (let t = 0; t < k; t++) perm[POS[t]] = lo + VALS[t];
  if (fillRest) {
    let v = 0;
    for (let j = 0; j < n; j++) {
      if (perm[j] !== -1) continue;
      while (v >= lo && v <= hi) v++;
      perm[j] = v++;
    }
  }
}

// Facelets in Kociemba's order (faces U R F D L B, 9 stickers each).
const faceIdx = (face: string, n: number): number => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [faceIdx('U', 9), faceIdx('R', 1), faceIdx('F', 3)],
  [faceIdx('U', 7), faceIdx('F', 1), faceIdx('L', 3)],
  [faceIdx('U', 1), faceIdx('L', 1), faceIdx('B', 3)],
  [faceIdx('U', 3), faceIdx('B', 1), faceIdx('R', 3)],
  [faceIdx('D', 3), faceIdx('F', 9), faceIdx('R', 7)],
  [faceIdx('D', 1), faceIdx('L', 9), faceIdx('F', 7)],
  [faceIdx('D', 7), faceIdx('B', 9), faceIdx('L', 7)],
  [faceIdx('D', 9), faceIdx('R', 9), faceIdx('B', 7)],
];
const EDGE_FACELET = [
  [faceIdx('U', 6), faceIdx('R', 2)],
  [faceIdx('U', 8), faceIdx('F', 2)],
  [faceIdx('U', 4), faceIdx('L', 2)],
  [faceIdx('U', 2), faceIdx('B', 2)],
  [faceIdx('D', 6), faceIdx('R', 8)],
  [faceIdx('D', 2), faceIdx('F', 8)],
  [faceIdx('D', 4), faceIdx('L', 8)],
  [faceIdx('D', 8), faceIdx('B', 8)],
  [faceIdx('F', 6), faceIdx('R', 4)],
  [faceIdx('F', 4), faceIdx('L', 6)],
  [faceIdx('B', 6), faceIdx('L', 4)],
  [faceIdx('B', 4), faceIdx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

interface Cubie { cp: number[]; co: number[]; ep: number[]; eo: number[] }
function solvedCube(): Cubie {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}
function faceletsOf(c: Cubie): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
function cubeFromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] &&
        cc[1] === s[CORNER_FACELET[i][(ori + 1) % 3]] &&
        cc[2] === s[CORNER_FACELET[i][(ori + 2) % 3]],
    );
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return faceletsOf(c) === s ? c : null;
}

// Coordinates: twist 0..2186 (first 7 corner orientations, base 3), flip
// 0..2047 (first 11 edge orientations, base 2), FRtoBR 0..11879 (permutation
// index of slice edges 8..11; index/24 is the slice combination 0..494, 494 =
// slice home), URFtoDLF 0..20159 (corners 0..5), URtoDF 0..20159 (edges 0..5
// over slots 0..7, phase 2 only), URtoUL/UBtoDF 0..1319 (edges 0..2 / 3..5,
// merged into URtoDF at the end of phase 1), corner parity.
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_FRTOBR = 11880;
const N_URFTODLF = 20160;
const N_URTODF = 20160;
const N_URTOUL = 1320;
const SLICE_HOME = 494;

function twistGet(co: number[]): number {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + co[i];
  return v;
}
function twistSet(co: number[], v: number): void {
  let parity = 0;
  for (let i = 6; i >= 0; i--) {
    co[i] = v % 3;
    v = (v / 3) | 0;
    parity += co[i];
  }
  co[7] = (3 - (parity % 3)) % 3;
}
function flipGet(eo: number[]): number {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + eo[i];
  return v;
}
function flipSet(eo: number[], v: number): void {
  let parity = 0;
  for (let i = 10; i >= 0; i--) {
    eo[i] = v % 2;
    v = (v / 2) | 0;
    parity += eo[i];
  }
  eo[11] = (2 - (parity % 2)) % 2;
}
function cornerParity(cp: number[]): number {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cp[j] > cp[i]) s++;
  return s % 2;
}
function urtoDFGet(ep: number[]): number {
  return permGet(ep, 8, 0, 5);
}
function urtoDFSet(ep: number[], index: number): void {
  permSet(ep, 8, 0, 5, index, true);
  for (let i = 8; i < 12; i++) ep[i] = i;
}

// Move tables: (coordinate, move) -> new coordinate, built by setting a scratch
// cube to the coordinate, turning it, and reading the coordinate back. Uint16
// keeps them cache-friendly in the search.
function buildMoveTable(
  size: number,
  set: (c: Cubie, v: number) => void,
  get: (c: Cubie) => number,
): Uint16Array {
  const table = new Uint16Array(size * 18);
  const c = solvedCube();
  for (let v = 0; v < size; v++) {
    for (let i = 0; i < 8; i++) { c.cp[i] = i; c.co[i] = 0; }
    for (let i = 0; i < 12; i++) { c.ep[i] = i; c.eo[i] = 0; }
    set(c, v);
    for (let f = 0; f < 6; f++) {
      for (let p = 0; p < 3; p++) {
        applyMove(c.cp, c.co, c.ep, c.eo, f * 3);
        table[v * 18 + f * 3 + p] = get(c);
      }
      applyMove(c.cp, c.co, c.ep, c.eo, f * 3);
    }
  }
  return table;
}
const T_TWIST = buildMoveTable(N_TWIST, (c, v) => twistSet(c.co, v), (c) => twistGet(c.co));
const T_FLIP = buildMoveTable(N_FLIP, (c, v) => flipSet(c.eo, v), (c) => flipGet(c.eo));
const T_FRTOBR = buildMoveTable(N_FRTOBR, (c, v) => permSet(c.ep, 12, 8, 11, v, true), (c) => permGet(c.ep, 12, 8, 11));
const T_URFTODLF = buildMoveTable(N_URFTODLF, (c, v) => permSet(c.cp, 8, 0, 5, v, true), (c) => permGet(c.cp, 8, 0, 5));
const T_URTODF = buildMoveTable(N_URTODF, (c, v) => urtoDFSet(c.ep, v), (c) => urtoDFGet(c.ep));
const T_URTOUL = buildMoveTable(N_URTOUL, (c, v) => permSet(c.ep, 12, 0, 2, v, true), (c) => permGet(c.ep, 12, 0, 2));
const T_UBTODF = buildMoveTable(N_URTOUL, (c, v) => permSet(c.ep, 12, 3, 5, v, true), (c) => permGet(c.ep, 12, 3, 5));

// Slice combination transitions, and slice-permutation transitions inside
// phase 2 (combination fixed at SLICE_HOME, permutation = FRtoBR mod 24).
const T_SLICE = new Uint16Array(N_SLICE * 18);
for (let s = 0; s < N_SLICE; s++)
  for (let m = 0; m < 18; m++) T_SLICE[s * 18 + m] = (T_FRTOBR[s * 24 * 18 + m] / 24) | 0;
const T_PERM = new Uint8Array(24 * 18);
for (let p = 0; p < 24; p++)
  for (let m = 0; m < 18; m++) T_PERM[p * 18 + m] = T_FRTOBR[(SLICE_HOME * 24 + p) * 18 + m] % 24;

// Merge URtoUL and UBtoDF (both < 336 inside phase 2) into URtoDF.
const T_MERGE = new Uint16Array(336 * 336);
{
  const aParts: number[][] = [];
  const bParts: number[][] = [];
  for (let x = 0; x < 336; x++) {
    const a = new Array<number>(12).fill(-1);
    const b = new Array<number>(12).fill(-1);
    permSet(a, 12, 0, 2, x, false);
    permSet(b, 12, 3, 5, x, false);
    aParts.push(a);
    bParts.push(b);
  }
  const ep = new Array<number>(12).fill(-1);
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      for (let i = 0; i < 8; i++) {
        const av = aParts[x][i];
        const bv = bParts[y][i];
        ep[i] = av >= 0 && av <= 2 ? av : bv >= 3 && bv <= 5 ? bv : -1;
      }
      T_MERGE[x * 336 + y] = urtoDFGet(ep);
    }
  }
}

// Phase 2 moves: U U2 U' R2 F2 D D2 D' L2 B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

// Pruning tables by BFS. Queues pack the coordinates so the inner loop needs
// no division. Phase 1: distance of (twist, slice), (flip, slice) and
// (twist, flip) to the subgroup; the search takes the max of the three.
function bfsSlice(coordTable: Uint16Array, nCoord: number): Uint8Array {
  const size = nCoord * N_SLICE;
  const table = new Uint8Array(size).fill(255);
  table[SLICE_HOME] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  queue[tail++] = SLICE_HOME;
  while (head < tail) {
    const packed = queue[head++];
    const slice = packed & 511;
    const coord = packed >> 9;
    const d = table[coord * N_SLICE + slice] + 1;
    const cb = coord * 18;
    const sb = slice * 18;
    for (let m = 0; m < 18; m++) {
      const nc = coordTable[cb + m];
      const ns = T_SLICE[sb + m];
      const j = nc * N_SLICE + ns;
      if (table[j] === 255) {
        table[j] = d;
        queue[tail++] = (nc << 9) | ns;
      }
    }
  }
  return table;
}
const P_SLICE_TWIST = bfsSlice(T_TWIST, N_TWIST);
const P_SLICE_FLIP = bfsSlice(T_FLIP, N_FLIP);
const P_TWIST_FLIP = ((): Uint8Array => {
  const size = N_TWIST * N_FLIP;
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const packed = queue[head++];
    const flip = packed & 2047;
    const twist = packed >> 11;
    const d = table[twist * N_FLIP + flip] + 1;
    const tb = twist * 18;
    const fb = flip * 18;
    for (let m = 0; m < 18; m++) {
      const nt = T_TWIST[tb + m];
      const nf = T_FLIP[fb + m];
      const j = nt * N_FLIP + nf;
      if (table[j] === 255) {
        table[j] = d;
        queue[tail++] = (nt << 11) | nf;
      }
    }
  }
  return table;
})();
// Phase 2: distance of (coord, slicePerm, parity) to (0, 0, 0). A quarter turn
// flips corner parity; a half turn keeps it.
function bfsPhase2(coordTable: Uint16Array): Uint8Array {
  const size = N_URFTODLF * 24 * 2;
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const packed = queue[head++];
    const parity = packed & 1;
    const perm = (packed >> 1) & 31;
    const coord = packed >> 6;
    const d = table[(coord * 24 + perm) * 2 + parity] + 1;
    const cb = coord * 18;
    const pb = perm * 18;
    for (let k = 0; k < MOVES2.length; k++) {
      const m = MOVES2[k];
      const nc = coordTable[cb + m];
      const np = T_PERM[pb + m];
      const npar = parity ^ (m % 3 === 1 ? 0 : 1);
      const j = (nc * 24 + np) * 2 + npar;
      if (table[j] === 255) {
        table[j] = d;
        queue[tail++] = (nc << 6) | (np << 1) | npar;
      }
    }
  }
  return table;
}
const P2_URFTODLF = bfsPhase2(T_URFTODLF);
const P2_URTODF = bfsPhase2(T_URTODF);

// Search. Moves allowed after a move of face `last` (6 = start): no face twice
// running, and opposite faces only in the order U D, R L, F B (they commute).
const NEXT1: Int8Array[] = [];
const NEXT2: Int8Array[] = [];
for (let last = 0; last < 7; last++) {
  const a: number[] = [];
  const b: number[] = [];
  for (let f = 0; f < 6; f++) {
    if (last === 6 || (f !== last && f !== last - 3)) {
      for (let p = 0; p < 3; p++) a.push(f * 3 + p);
    }
  }
  for (const m of MOVES2) {
    const f = moveFace(m);
    if (last === 6 || (f !== last && f !== last - 3)) b.push(m);
  }
  NEXT1.push(Int8Array.from(a));
  NEXT2.push(Int8Array.from(b));
}

const PATH = new Int8Array(64);
let bestMoves: number[] | null = null;
let bestLen = 23;
let spentNodes = 0;
let nodeCap = 0;
let stopSearch = false;
// Phase-2 coordinates of the cube under search, before any phase-1 move. The
// phase-1 recursion tracks only flip/twist/FRtoBR; at a phase-1 leaf the path
// is replayed over these to get the phase-2 start, which keeps the hot loop
// narrow.
let initUrftodlf = 0;
let initUrtoul = 0;
let initUbtodf = 0;
let initParity = 0;

function phase2(
  depth: number, togo: number, urtodf: number, urftodlf: number,
  perm: number, parity: number, last: number,
): boolean {
  if (++spentNodes > nodeCap) {
    stopSearch = true;
    return false;
  }
  if (togo === 0) return urtodf === 0 && urftodlf === 0 && perm === 0 && parity === 0;
  const a = P2_URTODF[(urtodf * 24 + perm) * 2 + parity];
  const b = P2_URFTODLF[(urftodlf * 24 + perm) * 2 + parity];
  if ((a > b ? a : b) > togo) return false;
  const next = NEXT2[last];
  const uBase = urtodf * 18;
  const cBase = urftodlf * 18;
  const pBase = perm * 18;
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    PATH[depth] = m;
    if (phase2(
      depth + 1, togo - 1,
      T_URTODF[uBase + m], T_URFTODLF[cBase + m], T_PERM[pBase + m],
      parity ^ (m % 3 === 1 ? 0 : 1), (m / 3) | 0,
    )) return true;
    if (stopSearch) return false;
  }
  return false;
}

// At a phase-1 solution of depth d1: replay the path for the phase-2 start,
// then complete it in as few phase-2 moves as beats the standing best.
function startPhase2(d1: number, frtoBR: number): void {
  let urftodlf = initUrftodlf;
  let urtoul = initUrtoul;
  let ubtodf = initUbtodf;
  let parity = initParity;
  for (let i = 0; i < d1; i++) {
    const m = PATH[i];
    urftodlf = T_URFTODLF[urftodlf * 18 + m];
    urtoul = T_URTOUL[urtoul * 18 + m];
    ubtodf = T_UBTODF[ubtodf * 18 + m];
    parity ^= m % 3 === 1 ? 0 : 1;
  }
  const urtodf = T_MERGE[urtoul * 336 + ubtodf];
  const perm = frtoBR % 24;
  const last = d1 === 0 ? 6 : moveFace(PATH[d1 - 1]);
  const a = P2_URTODF[(urtodf * 24 + perm) * 2 + parity];
  const b = P2_URFTODLF[(urftodlf * 24 + perm) * 2 + parity];
  for (let d2 = a > b ? a : b; d1 + d2 < bestLen; d2++) {
    if (phase2(d1, d2, urtodf, urftodlf, perm, parity, last)) {
      bestMoves = Array.from(PATH.subarray(0, d1 + d2));
      bestLen = d1 + d2;
      return;
    }
    if (stopSearch) return;
  }
}

function phase1(
  depth: number, togo: number, flip: number, twist: number,
  frtoBR: number, last: number,
): void {
  if (++spentNodes > nodeCap) {
    stopSearch = true;
    return;
  }
  if (togo === 0) {
    // A phase-1 solution whose last move is already a phase-2 move would be
    // found again with a shorter phase 1, so skip it.
    if (flip === 0 && twist === 0 && ((frtoBR / 24) | 0) === SLICE_HOME &&
      (depth === 0 || !IN_MOVES2[PATH[depth - 1]])) {
      startPhase2(depth, frtoBR);
    }
    return;
  }
  const slice = (frtoBR / 24) | 0;
  const ha = P_SLICE_FLIP[flip * N_SLICE + slice];
  const hb = P_SLICE_TWIST[twist * N_SLICE + slice];
  const hc = P_TWIST_FLIP[twist * N_FLIP + flip];
  const h = ha > hb ? (ha > hc ? ha : hc) : hb > hc ? hb : hc;
  if (h > togo) return;
  const next = NEXT1[last];
  const flBase = flip * 18;
  const twBase = twist * 18;
  const frBase = frtoBR * 18;
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    PATH[depth] = m;
    phase1(
      depth + 1, togo - 1,
      T_FLIP[flBase + m], T_TWIST[twBase + m], T_FRTOBR[frBase + m],
      (m / 3) | 0,
    );
    if (stopSearch) return;
  }
}

// One two-phase search: phase-1 depths 0..12, keeping totals under maxLen.
// With firstOnly it stops at the first solution found.
function twoPhase(
  cube: Cubie, cap: number, firstOnly: boolean, maxLen: number,
): { moves: number[] | null; nodes: number } {
  initUrftodlf = permGet(cube.cp, 8, 0, 5);
  initUrtoul = permGet(cube.ep, 12, 0, 2);
  initUbtodf = permGet(cube.ep, 12, 3, 5);
  initParity = cornerParity(cube.cp);
  bestMoves = null;
  bestLen = maxLen + 1;
  spentNodes = 0;
  nodeCap = cap;
  stopSearch = false;
  for (let d1 = 0; d1 <= 12 && d1 < bestLen && !stopSearch; d1++) {
    phase1(0, d1, flipGet(cube.eo), twistGet(cube.co), permGet(cube.ep, 12, 8, 11), 6);
    if (firstOnly && bestMoves !== null) break;
  }
  return { moves: bestMoves, nodes: spentNodes };
}

// Axes: a whole-cube rotation relabels the faces, giving a different phase-1
// subgroup. Facelet (f, r, c) sits at a 3D position with an outward normal;
// rotating both gives the facelet it moves to.
function faceletGeom(f: number, r: number, c: number): number[] {
  switch (f) {
    case 0: return [c - 1, 1, r - 1, 0, 1, 0];
    case 1: return [1, 1 - r, 1 - c, 1, 0, 0];
    case 2: return [c - 1, 1 - r, 1, 0, 0, 1];
    case 3: return [c - 1, -1, 1 - r, 0, -1, 0];
    case 4: return [-1, 1 - r, c - 1, -1, 0, 0];
    default: return [1 - c, 1 - r, -1, 0, 0, -1];
  }
}
const GEOM_KEY = new Map<string, number>();
for (let f = 0; f < 6; f++)
  for (let r = 0; r < 3; r++)
    for (let c = 0; c < 3; c++) GEOM_KEY.set(faceletGeom(f, r, c).join(','), f * 9 + r * 3 + c);

interface Axis { perm: Int8Array; relabel: number[]; invRelabel: number[] }
function makeAxis(rot: (x: number, y: number, z: number) => number[], relabel: number[]): Axis {
  const perm = new Int8Array(54);
  for (let f = 0; f < 6; f++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const g = faceletGeom(f, r, c);
        const p = rot(g[0], g[1], g[2]);
        const n = rot(g[3], g[4], g[5]);
        const j = GEOM_KEY.get([...p, ...n].join(','));
        if (j === undefined) throw new Error('rotation maps a facelet nowhere');
        perm[f * 9 + r * 3 + c] = j;
      }
    }
  }
  const invRelabel = new Array<number>(6);
  for (let old = 0; old < 6; old++) invRelabel[relabel[old]] = old;
  return { perm, relabel, invRelabel };
}
// Identity (axis UD); X rotation, new U = old F (axis FB); Z rotation, new U =
// old L (axis RL).
const AXES: Axis[] = [
  makeAxis((x, y, z) => [x, y, z], [0, 1, 2, 3, 4, 5]),
  makeAxis((x, y, z) => [x, z, -y], [5, 1, 0, 2, 4, 3]),
  makeAxis((x, y, z) => [y, -x, z], [1, 3, 2, 4, 0, 5]),
];
function rotateFacelets(s: string, axis: Axis): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) out[axis.perm[i]] = FACES[axis.relabel[FACES.indexOf(s[i])]];
  return out.join('');
}
function mapMovesBack(moves: number[], axis: Axis): number[] {
  return moves.map((m) => axis.invRelabel[moveFace(m)] * 3 + (m % 3));
}

// The inverse cube, and inverting a move sequence. Solving the inverse and
// inverting the solution explores different two-phase decompositions.
function invertCube(c: Cubie): Cubie {
  const cp = new Array<number>(8);
  const co = new Array<number>(8);
  const ep = new Array<number>(12);
  const eo = new Array<number>(12);
  for (let i = 0; i < 8; i++) {
    cp[c.cp[i]] = i;
    co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[c.ep[i]] = i;
    eo[c.ep[i]] = c.eo[i];
  }
  return { cp, co, ep, eo };
}
function invertMoves(moves: number[]): number[] {
  const out = new Array<number>(moves.length);
  for (let i = 0; i < moves.length; i++) {
    const m = moves[moves.length - 1 - i];
    const p = m % 3;
    out[i] = moveFace(m) * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
  }
  return out;
}

// Node budget per search (one cube, one axis, direct or inverse). The safety
// pass (first solution, max 22) runs only if no search has found anything.
const SEARCH_NODES = 3500000;
const SAFETY_NODES = 2000000;

function solveCube(cube: Cubie): number[] {
  let best: number[] | null = null;
  const consider = (candidate: number[] | null): void => {
    if (candidate !== null && (best === null || candidate.length < best.length)) best = candidate;
  };
  const runSearch = (target: Cubie, axis: Axis, invert: boolean): void => {
    if (best !== null && best.length <= 15) return;
    const rotated = cubeFromFacelets(rotateFacelets(faceletsOf(target), axis));
    if (rotated === null) return;
    const maxLen = best === null ? 22 : best.length - 1;
    let r = twoPhase(rotated, SEARCH_NODES, false, maxLen);
    if (r.moves === null && best === null) r = twoPhase(rotated, SAFETY_NODES, true, 22);
    if (r.moves !== null) {
      const back = mapMovesBack(r.moves, axis);
      consider(invert ? invertMoves(back) : back);
    }
  };
  const inv = invertCube(cube);
  // Inverse first on each axis: in rehearsal it set the standing best more
  // often, so the shared bound pruned the later searches harder.
  for (let a = 0; a < 3; a++) {
    runSearch(inv, AXES[a], true);
    runSearch(cube, AXES[a], false);
  }
  return best ?? [];
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const cube = cubeFromFacelets(readFileSync(join(I, id, 'cube.txt'), 'utf8').trim());
  const moves = cube === null ? [] : solveCube(cube);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
