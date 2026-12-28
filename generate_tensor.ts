// Run: node generate_tensor.ts. Centred closed lattice ball indicators,
// uncropped on Z^d. All table entries are integers; PGFPlots divides the two
// slope numerators by 3 and 18 respectively at rendering time.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";

const range = (n: number) => Array.from({ length: n }, (_, i) => i + 1);
function table(name: string, header: string, rows: (number | string)[][]) {
  const data = [header, ...rows.map(row => row.join(" "))].join("\n") + "\n";
  writeFileSync(new URL(`tensor-${name}.dat`, import.meta.url), data);
  console.log(data);
}

// Nested rows are independent after removing repetitions.
function levels(R: number, axes: number): number[] {
  let sums = [0];
  const squares = [0, ...range(R).map(k => k * k)];
  for (let i = 0; i < axes; i++) {
    sums = [...new Set(sums.flatMap(a => squares.map(b => a + b).filter(n => n <= R * R)))];
  }
  return sums;
}
function flat(R: number, a: number, b: number) {
  const cols = levels(R, b);
  return new Set(levels(R, a).map(x => cols.filter(y => x + y <= R * R).length)).size;
}
function gaps(R: number) {
  let count = 0;
  for (let t = 1; 7 * t <= R * R; t *= 4)
    for (let n = 7 * t; n <= R * R; n += 8 * t) count++;
  return count;
}

// Lemma 4.4 (mod-8 sphere recursion): the six-axis sphere bound at square levels.
function sphere6(N: number): number {
  if (N % 4 === 1) return 3 * (N - 1) / 4 + 2;
  return sphere6(N / 4) + (N % 8 === 0 ? 2 : 3) * (N / 4);
}
const six = range(16).map(R => {
  const N = R * R, g = gaps(R), q = Math.floor(N / 4);
  const hi = R % 2 ? 3 * q + 2 : 2 * q + q % 2 + sphere6(q);
  const lo = N + 1 - 2 * g;
  assert.equal(flat(R, 3, 3), lo);
  assert.equal(flat(R, 3, 4), N + 1 - g);
  assert(lo <= hi && (R < 3 || hi < N + 1));
  return [R, N + 1, N + 1 - g, hi, lo, hi === lo ? lo : "nan"];
});
assert.deepEqual(six.slice(0, 10).map(row => row[3]), [2,5,8,13,20,27,38,45,62,71]);
assert.deepEqual(six.filter(row => row[3] === row[4]).map(row => row[0]), [1,2,3,4,5,6,8,10,16]);
assert.equal(six[15][4], 173);

// 1:2:2 Koszul certificate, exterior degree one. Project slice k^2 to
// (1,k,k^2); each simple tensor contributes at most two to the skew rank.
// Eliminate modulo 1000003 without divisions. Each update has magnitude
// < 2p^2 < 2^53, so every nonzero pivot certifies rank in characteristic zero.
function koszul(R: number) {
  const L = levels(R, 2), p = 1_000_003;
  const slices = L.map(x => L.map(y => {
    const v = [0, 0, 0];
    for (let k = 0; k * k + x + y <= R * R; k++) {
      v[0]++; v[1] += k; v[2] += k * k;
    }
    return v;
  }));
  const M = [0,1,2].flatMap(i => slices.map(row => [0,1,2].flatMap(j =>
    row.map(v => i === j ? 0 : ((j - i + 3) % 3 === 1 ? 1 : -1) * v[3 - i - j]))));
  let rank = 0;
  for (let c = 0; c < M.length; c++) {
    const pivot = M.findIndex((row, i) => i >= rank && row[c] !== 0);
    if (pivot < 0) continue;
    [M[pivot], M[rank]] = [M[rank], M[pivot]];
    for (let i = rank + 1; i < M.length; i++) {
      const entry = M[i][c];
      for (let j = c; j < M.length; j++) M[i][j] = (M[rank][c] * M[i][j] - entry * M[rank][j]) % p;
    }
    rank++;
  }
  assert.equal(rank % 2, 0);
  return rank / 2;
}
const dyadic = (R: number) => (R & (R - 1)) === 0;
const five = range(10).map(R => {
  const N = R * R, matrix = flat(R, 2, 3);
  const lo = R === 1 ? matrix : Math.max(matrix, koszul(R));
  const hi = R % 2 ? (3 * N + 5) / 4 : dyadic(R) ? (N + 8) / 3 : N / 2 + 2;
  assert(lo <= hi);
  return [R, matrix, lo, hi, lo === hi ? lo : "nan", hi - lo];
});
assert.deepEqual(five.map(row => row[1]), [2,4,7,8,14,18,24,23,37,41]);
assert.deepEqual(five.map(row => row[2]), [2,4,8,8,17,20,30,24,49,49]);
assert.deepEqual(five.map(row => row[3]), [2,4,8,8,20,20,38,24,62,52]);

// Theorem 5.9 (radius three) and Theorem 5.5 (radius two). At d=4 the two windows meet at 8.
const ranks = range(12).map(d => {
  const cp2 = d <= 3 ? [1,3,4][d-1] : 2*d - 3;
  const br2 = d <= 5 ? [1,3,3,3,4][d-1] : 5;
  const lo = d <= 5 ? [1,flat(3,1,1),5,8,11][d-1] : 4*d - (d % 3 === 2 ? 9 : 8);
  const hi = d <= 5 ? [1,3,5,10,14][d-1] : 5*d - 14;
  const brLo = d <= 6 ? [1,3,4,flat(3,2,2),five[2][2],six[2][4]][d-1] : 10;
  const brHi = d === 4 ? 8 : brLo;
  assert(brHi <= lo && lo <= hi);
  return [d, cp2, br2, lo, hi, lo === hi ? lo : "nan", brLo, brHi, brHi === brLo ? brLo : "nan"];
});
assert.deepEqual(ranks.slice(0, 8).map(row => row.slice(3, 5)), [[1,1],[3,3],[5,5],[8,10],[11,14],[16,16],[20,21],[23,26]]);
assert.deepEqual(ranks.slice(0, 7).map(row => row.slice(6, 8)), [[1,1],[3,3],[4,4],[6,8],[8,8],[8,8],[10,10]]);

const slopes = range(12).slice(1).map(R => {
  const u = (j: number) => range(R).filter(k => j*k*k <= R*R).length;
  const K = R*R - gaps(R) - Number(dyadic(R)) + 2*R + 1 - u(2) - u(3);
  return [R, (R-1)**2 + 1, K, 5*R*R, 0];
});
assert.deepEqual([0,1,4,8].map(i => slopes[i][2]), [6,12,37,94]);
table("threshold", "R stable flat34 upper flat33 exact", six);
table("five", "R flat23 lower upper exact span", five);
table("ranks", "d cp2 br2 cpLo cpHi cp3 brLo brHi br3", ranks);
table("slopes", "R upper K3 ref18 border", slopes);
