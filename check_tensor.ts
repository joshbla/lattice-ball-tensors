import assert from "node:assert/strict";

// Standalone independent finite checks for "Rank and Border Rank of Centred
// Lattice Ball Tensors".
// Usage: node check_tensor.ts (Node.js 22.18+ / 24+, zero external dependencies).
// Closed centred integer balls; identical sign slices are represented once.
// Numeric checks of bounds use the stated theorems; samples do not prove asymptotics.
const eq = assert.deepStrictEqual;
const seq = (n: number, start = 0) => Array.from({ length: n }, (_, i) => i + start);
const sum = (a: number[]) => a.reduce((x, y) => x + y, 0);
const sq = (x: number) => x * x;
const unique = (a: number[]) => [...new Set(a)].sort((a, b) => a - b);
const bit = Number;
let groups = 0;
function check(name: string, run: () => void) {
  run();
  console.log(`${++groups}. ${name}`);
}

// Dynamic programming on the actual coordinate boxes, including truncated ones.
function levels(bounds: number[], cap = Infinity) {
  let a = [0];
  for (const u of bounds) {
    const b = new Set<number>();
    for (const s of a) for (let x = 0; x <= u && s + x * x <= cap; x++) b.add(s + x * x);
    a = [...b];
  }
  return a.sort((x, y) => x - y);
}
const cache = new Map<string, number[]>();
function L(R: number, k: number) {
  const key = `${R}:${k}`;
  if (!cache.has(key)) cache.set(key, levels(Array(k).fill(R), R * R));
  return cache.get(key)!;
}
function thresholds(R: number, b: number, c: number) {
  const cols = L(R, c);
  let i = cols.length - 1;
  return L(R, b).map(x => {
    while (cols[i] + x > R * R) i--;
    return cols[i];
  });
}
const flat = (R: number, b: number, c: number) => unique(thresholds(R, b, c)).length;
const represented = new Set(L(200, 3));
let missing = 0;
const g = seq(40001).map(n => (missing += bit(!represented.has(n))));
const gaps = (R: number) => seq(R * R + 1).filter(n => !represented.has(n));
function exponent(x: number) {
  let a = 0;
  while (x > 0 && x % 4 === 0) {
    x /= 4;
    a++;
  }
  return a;
}

check("§2: TT profile, nested flattenings, Legendre gaps and collisions", () => {
  for (let n = 1; n <= 40000; n++) {
    eq(!represented.has(n), (n / 4 ** exponent(n)) % 8 === 7);
    if (4 * n <= 40000) for (const h of [0, 1]) eq(g[4 * n - h], Math.floor(n / 2) + g[n - h]);
  }
  eq(unique([0, 4, 7].flatMap(x => [0, 4, 7].map(y => (x + y) % 8))), [0, 3, 4, 6, 7]);
  eq(unique(seq(8).flatMap(x => seq(8).map(y => (x * x + y * y) % 8))), [0, 1, 2, 4, 5]);
  const collisions: number[][] = [];
  for (const R of seq(32, 1)) {
    const N = R * R;
    eq(flat(R, 1, 1), 2 * R + 1 - Math.floor(Math.sqrt(2 * N)));
    eq(flat(R, 1, 3), R + 1);
    eq(flat(R, 3, 3), N + 1 - 2 * g[N]);
    eq(flat(R, 3, 4), N + 1 - g[N]);
    eq(flat(R, 4, 4), N + 1);
    for (const k of seq(7, 1)) eq(flat(R, k, 8 - k), Math.min(L(R, k).length, L(R, 8 - k).length));
    for (const x of gaps(R)) assert(represented.has(N - x));
    const a = L(R, 2);
    for (const k of [2, 3]) {
      const t = thresholds(R, 2, k);
      let count = 0;
      for (let i = 1; i < a.length; i++) {
        const absent = !L(R, k).some(y => N - a[i] < y && y <= N - a[i - 1]);
        eq(t[i] === t[i - 1], absent);
        if (!absent) continue;
        count++;
        if (k === 3) {
          assert(a[i] - a[i - 1] <= 2);
          if (R % 2) {
            eq(a[i] - a[i - 1], 1);
            assert(exponent(N - a[i - 1]) >= 2);
            collisions.push([R, N, N - a[i - 1], a[i - 1], a[i]]);
          }
        }
      }
      eq(flat(R, 2, k), a.length - count);
    }
  }
  eq(collisions[0], [11, 121, 112, 9, 10]);
  eq(seq(7, 1).map(k => flat(10, k, 8 - k)), [11, 44, 86, 101, 86, 44, 11]);
  eq([g[100], flat(10, 3, 4), flat(3, 3, 4)], [15, 86, 9]);
  eq(seq(3, 1).map(k => flat(10, k, 7 - k)), [11, 44, 86]);
  eq(flat(2, 3, 3), 5);
  // Landau–Ramanujan constant: truncated Euler product, tail in log < 1/100000.
  let K = Math.SQRT1_2;
  const composite = new Uint8Array(100001);
  for (let i = 2; i <= 100000; i++) {
    if (!composite[i]) {
      if (i % 4 === 3) K /= Math.sqrt(1 - 1 / (i * i));
      for (let j = i * i; j <= 100000; j += i) composite[j] = 1;
    }
  }
  for (const end of [K, K * Math.exp(1 / 100000)]) eq(end.toFixed(4), "0.7642");
});

// Gaussian elimination. All reduced products and differences are < 2p^2 < 2^53.
const primes = [1000003, 1000033];
function power(x: number, e: number, p: number) {
  let z = 1;
  for (; e > 0; e >>= 1, x = (x * x) % p) if (e & 1) z = (z * x) % p;
  return z;
}
function rank(matrix: number[][], p: number) {
  const a = matrix.map(row => row.map(x => x % p));
  let r = 0;
  for (let j = 0; j < a[0].length && r < a.length; j++) {
    let i = r;
    while (i < a.length && !a[i][j]) i++;
    if (i === a.length) continue;
    [a[i], a[r]] = [a[r], a[i]];
    const inv = power(a[r][j], p - 2, p);
    for (i = r + 1; i < a.length; i++) {
      if (a[i][j]) {
        const q = (a[i][j] * inv) % p;
        for (let k = j; k < a[i].length; k++) a[i][k] = (a[i][k] - q * a[r][k]) % p;
      }
    }
    r++;
  }
  return r;
}
function certified(m: number[][]) {
  const [a, b] = primes.map(p => rank(m, p));
  eq(a, b);
  return a;
}
type Matrix = number[][];
function project(N: number, b: number[], c: number[], W: Matrix) {
  return W.map(w => b.map(i => c.map(j => sum(w.filter((_, k) => i + j + k * k <= N)))));
}
const vand = (R: number, a: number) => seq(a).map(t => seq(R + 1).map(k => k ** t));
function psi([x, y, z]: Matrix[]) {
  const zero = Array(x[0].length).fill(0);
  const neg = (row: number[]) => row.map(v => -v);
  return [
    ...x.map((r, i) => [...neg(y[i]), ...r, ...zero]),
    ...x.map((r, i) => [...neg(z[i]), ...zero, ...r]),
    ...y.map((r, i) => [...zero, ...neg(z[i]), ...r]),
  ];
}

check("§§3,5: powers-of-four certificate over Z, including the interior variant", () => {
  for (const p of primes) for (let j = 2; j * j <= p; j++) assert(p % j !== 0);
  for (const R of seq(16, 1)) {
    for (const interior of R === 1 ? [0] : [0, 1]) {
      const N = R * R;
      const lvl = L(R, 3).filter(l => interior <= l && l <= N - interior);
      const G = gaps(R).sort((a, b) => {
        const de = exponent(a) - exponent(b);
        return de !== 0 ? de : a - b;
      });
      const axis = seq(R + 1 - interior);
      const W = [
        axis.map(k => bit(k === 0) - bit(k === 1)),
        axis.map(k => bit(k > 0 && !(k & (k - 1)))),
        axis.map(k => (k && !(k & (k - 1)) ? exponent(k * k) : 0)),
      ];
      const [A, B, C] = project(N, lvl, lvl, W);
      const cols = G.map(x => lvl.indexOf(N - x));
      assert(cols.every(j => j >= 0));
      const P = lvl.map((_, i) => [...cols.map(j => C[i][j]), ...cols.map(j => -B[i][j])]);
      const pi = G.flatMap((_, i) => [i, i + G.length]);
      const Wrows = G.flatMap(x =>
        [exponent(x), exponent(x) + 1].map(k => {
          const i = lvl.indexOf(x - 4 ** k);
          assert(i >= 0);
          if (R === 4 && interior && x === 15 && k === 0) eq(i, lvl.length - 1);
          return lvl.map((_, j) => BigInt(bit(j === i) - bit(j === i + 1)));
        }),
      );
      const multiplyP = (row: bigint[]) => {
        const out = pi.map(() => 0n);
        row.forEach((v, i) => {
          if (v) P[i].forEach((x, j) => (out[j] += v * BigInt(x)));
        });
        return out;
      };
      const WP = Wrows.map(multiplyP);
      const Q = WP.map(row => pi.map(j => row[j]));
      let det = 1n;
      for (let j = 0; j < Q.length; j += 2) {
        const a = Q[j];
        const b = Q[j + 1];
        const e = exponent(G[j / 2]);
        assert([...a.slice(0, j), ...b.slice(0, j)].every(v => v === 0n));
        eq([a[j], a[j + 1], b[j], b[j + 1]], [BigInt(e), -1n, BigInt(e + 1), -1n]);
        det *= a[j] * b[j + 1] - b[j] * a[j + 1];
      }
      eq(det, 1n);
      const inversions = sum(pi.map((x, i) => pi.slice(i + 1).filter(y => y < x).length));
      const detWP = det * (-1n) ** BigInt(inversions);
      eq(detWP, (-1n) ** BigInt((G.length * (G.length - 1)) / 2));
      if (R === 4) eq([G.length, detWP], [2, -1n]);
      // Solve Q X = W_rows by block back substitution, then permute rows: L = Pi X.
      const X = Wrows.map(row => row.slice());
      for (let j = Q.length - 2; j >= 0; j -= 2) {
        for (const i of [j, j + 1]) {
          for (let k = j + 2; k < Q.length; k++) {
            if (Q[i][k]) X[i] = X[i].map((v, t) => v - Q[i][k] * X[k][t]);
          }
        }
        const [a, b] = [X[j], X[j + 1]];
        X[j] = a.map((v, t) => Q[j + 1][j + 1] * v - Q[j][j + 1] * b[t]);
        X[j + 1] = b.map((v, t) => Q[j][j] * v - Q[j + 1][j] * a[t]);
      }
      const left = seq(pi.length).map(i => X[pi.indexOf(i)]);
      eq(left.map(multiplyP), seq(pi.length).map(i => seq(pi.length).map(j => BigInt(i === j))));
      const lower = lvl.length - G.length + Q.length;
      eq(lower, N + 1 - 2 * interior);
      if (interior) eq(lower + 7, N + 6);
      if (R <= 10) eq(certified(psi([A, B, C])), 2 * lower);
    }
  }
});

check("§3: invertible slices through 14 and obstruction search through 200", () => {
  for (const R of seq(14, 1)) {
    const a = L(R, 3);
    const alpha = seq(R + 1, 1);
    eq(certified(project(R * R, a, a, [alpha])[0]), a.length, `R=${R}`);
  }
  const found: number[][] = [];
  for (const R of seq(200, 1)) {
    const N = R * R;
    for (let x = 0; x < N; x++) {
      if (g[x] + g[N - x - 1] > g[N]) {
        const a = L(R, 3);
        const diff = a.filter(l => l > x).length - a.filter(l => l < N - x).length;
        eq(diff, g[x] + g[N - x - 1] - g[N]);
        found.push([R, x, g[x], g[N - x - 1], g[N], diff]);
        break;
      }
    }
  }
  eq(found.slice(0, 5).map(row => row[0]), [71, 123, 142, 153, 185]);
  eq([g[448], g[4592], g[5041]], [74, 764, 837]);
  for (const k of [1, 4]) eq(g[k * 448] + g[k * 4593 - 1] - g[k * 5041], 1);
  console.log("  R, x, g(x), g(N-x-1), g(N), deficit:", found);
});

// §4. Use one entry per orbit of the symmetric tensor, i.e. monomial
// coefficients divided by the multinomial factor throughout.
function orbits(d: number, R: number, visit: (x: number[]) => void, x: number[] = []) {
  if (x.length === d) {
    visit(x);
    return;
  }
  for (let k = x.length ? x[x.length - 1] : 0; k <= R; k++) orbits(d, R, visit, [...x, k]);
}
const norm = (x: number[]) => sum(x.map(sq));
function br2(d: number) {
  if (d === 1) return 1;
  const k = Math.min(3, Math.floor(d / 2));
  return flat(2, k, d - k);
}
check("§4: Table 2 (tab:r2-border), matrix and thresholds", () => {
  eq(L(2, 1), [0, 1, 4]);
  eq(L(2, 2), [0, 1, 2, 4]);
  eq(L(2, 3), seq(5));
  eq(thresholds(2, 1, 2), [4, 2, 0]);
  eq(thresholds(2, 2, 2), [4, 2, 2, 0]);
  eq(thresholds(2, 2, 3), [4, 3, 2, 0]);
  const [a, b, c] = L(2, 1).map(i => L(2, 1).map(j => bit(i + j <= 4)));
  eq([a, b, c], [[1, 1, 1], [1, 1, 0], [1, 0, 0]]);
  eq(sum(seq(3).map(i => a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3]))), -1);
  // Table 2: d = 1, 2, 3, 4, 5, >= 6
  eq(seq(8, 1).map(br2), [1, 3, 3, 3, 4, 5, 5, 5]);
  for (const d of seq(12, 1)) {
    orbits(d, 2, x => {
      const ones = x.filter(i => i === 1).length;
      const tips = x.filter(i => i === 2).length;
      eq(bit(norm(x) <= 4), bit(tips === 0 && ones <= 4) + bit(tips === 1 && !ones));
      if (d <= 5) eq(bit(norm(x) <= 4), bit(!tips) - bit(ones === 5) + bit(tips === 1 && !ones));
    });
  }
});

// Costs of the recursive coefficient extractions. Only square M occurs here.
function sphere(d: number, M: number): number {
  if (M % 8 === 1) return 2 * (1 + (M - 1) / 4) + (d === 6 ? (M - 1) / 4 : 0);
  assert(M > 0 && M % 4 === 0);
  const q = M / 4;
  const extra = q % 2 ? [0, (q + 1) / 2, q + 1, 3 * q] : [0, 0, q, 2 * q];
  return sphere(d, q) + extra[d - 3];
}
function upper(d: number, R: number) {
  const q = Math.floor((R * R) / 4);
  if (d === 3 && R === 3) return 2 + 2;
  if (R % 2) return q + 2 * (q + 1);
  return q + sphere(d, q) + (d === 6 ? q + (q % 2) : d === 5 && q % 2 ? (q + 1) / 2 : 0);
}
check("§4: mod-4 ball and mod-8 sphere identities, dyadic towers and sharpness", () => {
  for (const d of [3, 4, 5, 6]) {
    eq(sphere(d, 4), d - 1);
    for (const R of seq(16, 1)) {
      orbits(d, R, x => {
        const N = R * R;
        const n = norm(x);
        const q = Math.floor(N / 4);
        const j = sum(x.map(i => i % 2));
        const Q = sum(x.map(i => Math.floor((i * i) / 4)));
        const minus = x.filter(i => i % 4 === 2).length;
        const v = sum(x.map(i => Math.floor((i * i) / 8)));
        eq(n, 4 * Q + j);
        eq(Q, 2 * v + minus);
        const correction = R % 2
          ? bit(j <= 1 && Q === q)
          : bit(!j && Q === q) - bit(j >= 5 && 2 * v + minus === q - 1);
        eq(bit(Q < q) + correction, bit(n <= N));
        // Sphere recursion with M chosen separately from the ball radius.
        for (const M of [N, 4 * Math.floor(N / 4), 8 * Math.floor(N / 8) + 1]) {
          const rhs = M % 2
            ? bit(j === 1 && Q === (M - 1) / 4) + bit(j === 5 && minus === 1 && v === (M - 9) / 8)
            : bit(!j && Q === M / 4) + bit(j === 4 && 2 * v + minus === M / 4 - 1);
          eq(rhs, bit(n === M));
        }
      });
    }
    for (const R of seq(128, 1)) {
      const N = R * R;
      const U = upper(d, R);
      const sharp = R % 2 ? (3 * N + 5) / 4 : R % 4 ? (11 * N + 36) / 16 : (3 * N) / 4 + 1;
      assert(U <= sharp);
      if (R >= 3) assert(sharp <= (3 * N + 5) / 4 && sharp < N + 1);
      if (R % 4 === 2 && d <= 5) eq(U, d === 5 ? N / 2 + 2 : (3 * N + 12) / 8);
      if (R % 4 === 0 && d <= 5) assert(U <= N / 2 + 1);
      if (R >= 4 && !(R & (R - 1))) eq(U, [N / 4 + 2, N / 4 + 3, (N + 8) / 3, (2 * N + 7) / 3][d - 3]);
      if (d === 6 && R % 4 === 0) {
        let r = R;
        while (r % 2 === 0) r /= 2;
        eq(12 * U, 8 * N + 13 * r * r + 15);
      }
    }
  }
  for (const k of seq(7, 1)) {
    const R = 2 ** k;
    eq(3 * g[R * R], 2 * (4 ** (k - 1) - 1));
    eq(upper(6, R), R * R + 1 - 2 * g[R * R]);
  }
});

check("§4: Table 3 (tab:d6-border), rem:d6-small and §6", () => {
  const D = seq(16, 1).map(R => {
    const lo = flat(R, 3, 3);
    const hi = upper(6, R);
    assert(lo <= hi);
    return [R, R * R + 1, flat(R, 3, 4), hi, lo] as const;
  });
  // Exact rows of Table 3: [R, N+1, rank_{3:3}, UB_{S,R}]
  const table3: [number, number, number, number][] = [
    [1, 2, 2, 2],
    [2, 5, 5, 5],
    [3, 10, 8, 8],
    [4, 17, 13, 13],
    [5, 26, 20, 20],
    [6, 37, 27, 27],
    [7, 50, 36, 38],
    [8, 65, 45, 45],
    [9, 82, 58, 62],
    [10, 101, 71, 71],
    [16, 257, 173, 173],
  ];
  eq(
    D.filter(([R]) => R <= 10 || R === 16).map(([R, n, , h, l]) => [R, n, l, h]),
    table3,
  );
  eq(
    D.filter(([, , , h, l]) => h === l).map(([R, , , , l]) => [R, l]),
    [[1, 2], [2, 5], [3, 8], [4, 13], [5, 20], [6, 27], [8, 45], [10, 71], [16, 173]],
  );
  eq([sphere(6, 9), sphere(6, 25), flat(7, 3, 3), upper(6, 7)], [8, 20, 36, 38]);
});

// \Lambda^p -> \Lambda^(p+1). For sorted I,J the block is zero unless J differs
// by one inserted index; the position gives its exterior sign.
function subsets(a: number, p: number, start = 0): number[][] {
  return p === 0 ? [[]] : seq(a - p - start + 1, start).flatMap(i => subsets(a, p - 1, i + 1).map(s => [i, ...s]));
}
function wedge(slices: Matrix[], p: number) {
  const I = subsets(slices.length, p);
  const J = subsets(slices.length, p + 1);
  return J.flatMap(j =>
    slices[0].map((row, r) =>
      I.flatMap(i => {
        const k = j.findIndex(t => !i.includes(t));
        if (!i.every(t => j.includes(t))) return row.map(() => 0);
        return slices[j[k]][r].map(x => (k % 2 ? -x : x));
      }),
    ),
  );
}
function koszul(R: number, k: number, a: number) {
  if (a > R + 1) return 0;
  const p = (a - 1) / 2;
  const b = L(R, k);
  const W = vand(R, a);
  const slices = project(R * R, b, b, W);
  const M = wedge(slices, p);
  if (a === 3) eq(M, psi(slices));
  const r = certified(M);
  if (k === 2 && [7, 8].includes(R)) {
    eq(seq(R + 1).map(idx => W.map(row => row[idx])), seq(R + 1).map(idx => [1, idx, idx * idx]));
    eq([b.length, r], R === 7 ? [24, 60] : [30, 48]);
  }
  return Math.ceil(r / subsets(a - 1, p).length);
}
const five = seq(10, 1).map(R => Math.max(flat(R, 2, 3), koszul(R, 2, 3)));
check("§4: thm:nonmonotone and Table 4 (tab:d54-border)", () => {
  eq([five[6], five[7], upper(5, 8)], [30, 24, 24]);
  // Exact rows of Table 4: [R, N+1, 2:3, Koszul(0=---), UB5, 2:2, UB4]
  const table4: [number, number, number, number, number, number, number][] = [
    [1, 2, 2, 0, 2, 2, 2],
    [2, 5, 4, 4, 4, 3, 3],
    [3, 10, 7, 8, 8, 6, 8],
    [4, 17, 8, 8, 8, 7, 7],
    [5, 26, 14, 17, 20, 10, 20],
    [6, 37, 18, 20, 20, 13, 15],
    [7, 50, 24, 30, 38, 16, 38],
    [8, 65, 23, 24, 24, 19, 19],
    [9, 82, 37, 49, 62, 28, 62],
    [10, 101, 41, 49, 52, 27, 39],
  ];
  const computed4 = seq(10, 1).map(R => {
    const f = flat(R, 2, 3);
    const k = koszul(R, 2, 3);
    const l = five[R - 1];
    const h = upper(5, R);
    const a = flat(R, 2, 2);
    const b = upper(4, R);
    assert(l <= h && a <= b);
    return [R, R * R + 1, f, k, h, a, b];
  });
  eq(computed4, table4);
});

function diskSum(R: number) {
  return sum(
    seq(R + 1).map(k => {
      const n = R * R - k * k;
      const a = L(R, 1).filter(x => x <= n);
      const r = unique(a.map(x => a.filter(y => x + y <= n).length)).length;
      eq(r, 2 * Math.floor(Math.sqrt(n)) + 1 - Math.floor(Math.sqrt(2 * n)));
      return r;
    }),
  );
}
check("§4: Table 5 (tab:d3-border), cubic AH exception, slice sums and Koszul ceilings", () => {
  eq(thresholds(3, 1, 2), [9, 8, 5, 0]);
  eq(L(5, 2).filter(x => 21 <= x && x <= 24), []);
  eq(flat(5, 1, 2), 5);
  eq(diskSum(100), 4688);
  eq((Math.PI * (2 - Math.SQRT2) / 4).toFixed(4), "0.4601");
  const AH = (n: number) => (n === 5 ? 8 : Math.ceil(subsets(n + 2, 3).length / n));
  // Exact rows of Table 5: [R, 1:2, Koszul3(0=---), Koszul5(0=---), UB_{S,R}, SliceCP, AH_reduced]
  const table5: [number, number, number, number, number, number, number][] = [
    [1, 2, 0, 0, 2, 3, 2],
    [2, 3, 3, 0, 3, 5, 4],
    [3, 4, 4, 0, 4, 7, 5],
    [4, 5, 6, 6, 6, 12, 8],
    [5, 5, 6, 6, 20, 18, 8],
    [6, 7, 9, 9, 15, 22, 12],
    [7, 7, 9, 9, 38, 28, 15],
    [8, 9, 12, 12, 18, 36, 19],
    [9, 10, 13, 15, 62, 45, 22],
    [10, 10, 14, 16, 39, 56, 26],
  ];
  const computed5 = seq(10, 1).map(R => {
    const f = flat(R, 1, 2);
    const k = koszul(R, 1, 3);
    const j = koszul(R, 1, 5);
    const u = upper(3, R);
    const lb = Math.max(f, k, j);
    const ah = AH(R + 1);
    assert(lb <= Math.min(u, ah, 2 * f));
    return [R, f, k, j, u, diskSum(R), R === 5 ? AH(f) : ah];
  });
  eq(computed5, table5);
  eq(AH(6), 10);
  for (const R of seq(16, 1)) {
    for (const d of [3, 4, 5, 6]) {
      const m = L(R, 2).length;
      const cap = [2 * (R + 1), m + R + 1, 2 * m, flat(R, 3, 3) + m][d - 3];
      for (let b = 1; b < d - 1; b++) {
        for (let c = 1; c < d - b; c++) {
          const x = flat(R, b, d - b);
          const y = flat(R, c, d - c);
          assert(x + y <= cap);
          for (const a of seq(10, 2)) {
            for (const p of seq(a)) {
              assert(Math.ceil(Math.min((a * x) / (a - p), (a * y) / (p + 1))) <= x + y);
            }
          }
        }
      }
    }
  }
});

check("§4: full-width 1:3:2 and double 1:1:2:2 certificates", () => {
  const bounds = seq(4, 2).map(R => {
    const b = L(R, 2);
    const c = L(R, 3);
    const W = vand(R, 3);
    const single = wedge(project(R * R, b, c, seq(R + 1).map(i => seq(R + 1).map(j => bit(i === j)))), 1);
    const double = wedge(
      W.map(w =>
        wedge(
          W.map(v =>
            b.map(i => b.map(j => sum(w.map((x, k) => x * sum(v.filter((_, l) => i + j + k * k + l * l <= R * R)))))),
          ),
          1,
        ),
      ),
      1,
    );
    return [Math.ceil(certified(single) / R), Math.ceil(certified(double) / 4)];
  });
  eq(bounds, [[5, 5], [8, 8], [13, 13], [20, 19]]);
});

// §5. Rational arithmetic and exact moment interpolation. A moment indexed
// by a weight w is the tensor entry for *every* tuple of that weight.
type Q = [bigint, bigint];
function frac(n: number | bigint, d: number | bigint = 1): Q {
  let a = BigInt(n);
  let b = BigInt(d);
  assert(b !== 0n);
  if (b < 0n) {
    a = -a;
    b = -b;
  }
  let x = a < 0n ? -a : a;
  let y = b;
  while (y) [x, y] = [y, x % y];
  return [a / x, b / x];
}
const plus = ([a, b]: Q, [c, d]: Q) => frac(a * d + b * c, b * d);
const times = ([a, b]: Q, [c, d]: Q) => frac(a * c, b * d);
const minus = (x: Q, y: Q) => plus(x, times(frac(-1), y));
const inverse = ([a, b]: Q) => frac(b, a);
const pow = ([a, b]: Q, k: number) => frac(a ** BigInt(k), b ** BigInt(k));
const total = (x: Q[]) => x.reduce(plus, frac(0));
function interpolate(t: Q[], degrees: number[], target: (k: number) => Q) {
  const n = t.length;
  eq(degrees.length, n);
  const A = degrees.map(k => [...t.map(v => pow(v, k)), target(k)]);
  for (let i = 0; i < n; i++) {
    const scale = inverse(A[i][i]);
    A[i] = A[i].map(v => times(v, scale));
    for (let j = 0; j < n; j++) {
      if (j !== i) {
        const c = A[j][i];
        A[j] = A[j].map((v, k) => minus(v, times(c, A[i][k])));
      }
    }
  }
  const mu = (k: number) => total(t.map((v, i) => times(A[i][n], pow(v, k))));
  for (const k of degrees) eq(mu(k), target(k));
  return mu;
}
const balanced = (d: number) => [...seq(d - 1, 1), (-d * (d - 1)) / 2];
const cp2 = (d: number) => (d <= 3 ? [1, 3, 4][d - 1] : 2 * d - 3);
check("§§2,4,5: Vandermonde extraction, lem:leftover and thm:r2-exact", () => {
  for (const exps of [seq(10), L(3, 3), L(4, 3)]) {
    for (const j of exps) {
      interpolate(seq(exps.length, 1).map(x => frac(x)), exps, k => frac(bit(k === j)));
    }
  }
  for (const d of seq(11, 2)) {
    // Verify the universal leftover identity, including the unsolved last moment.
    const nodes = balanced(d).map(r => frac(1, r));
    const leftover = interpolate(nodes, seq(d), k => frac(bit(k === 1), d));
    eq(leftover(d), frac(0));
    const m = Math.max(1, d - 3);
    let mu = (k: number) => frac(1 - bit(d === 5 && k === 5));
    if (d >= 6) {
      const v = balanced(m);
      const D = norm(v);
      eq(D, ((m - 1) * m * (2 * m - 1)) / 6 + sq((m * (m - 1)) / 2));
      assert(D - 2 > m * (m - 1));
      const u = v.map((x, i) => frac(bit(i === 0) * D - 2 * x, D));
      eq(total(u), frac(1));
      eq(total(u.map(x => times(x, x))), frac(1));
      if (m === 3) {
        eq(D, 14);
        eq(u, [frac(6, 7), frac(-2, 7), frac(3, 7)]);
      }
      mu = interpolate(u.map(inverse), seq(m, 2), k => frac(bit(k <= 4)));
    }
    const ell = [minus(frac(1), mu(0)), times(frac(d), minus(frac(1), mu(1))), frac(d)];
    orbits(d, 2, x => {
      const positive = x.filter(i => i > 0);
      let value = x.includes(2) ? frac(0) : mu(positive.length);
      // x_0^(d-1) ell: one copy of ell, symmetrized over d positions.
      if (positive.length === 0) value = plus(value, ell[0]);
      if (positive.length === 1) value = plus(value, times(ell[positive[0]], leftover(1)));
      eq(value, frac(bit(norm(x) <= 4)));
    });
    eq(d + m, cp2(d));
    eq(d + Math.max(0, d - 4) + 1, cp2(d));
    if (d >= 3) assert(cp2(d) > br2(d));
  }
});

// Enumerate boundary matches on the shrunken boxes independently of g and delta.
function gain(R: number, box: number[]) {
  return sum(box.map(u => R - u)) + levels(box, R * R).length - 1;
}
function blocks(R: number) {
  const N = R * R;
  const u = R - 1;
  const v = Math.floor(Math.sqrt(N / 2));
  const w = Math.floor(Math.sqrt(N / 3));
  const z = Math.floor(R / 2);
  const a = levels([u, u], N);
  const b = levels([u, v, w], N);
  const c = levels([u, v, w, z], N);
  const delta = bit(!b.includes(N));
  eq(delta, bit(!(R & (R - 1))));
  eq(c, seq(N + 1));
  eq(b, levels([u, u, w], N));
  const match = (x: number[], y: number[]) => {
    const Y = new Set(y);
    return x.filter(i => Y.has(N - i));
  };
  const four = match(a, a).filter(i => i > 0 && i < N);
  const five = match(a, b).filter(i => i < N);
  if (R === 3) {
    eq(four, [1, 4, 5, 8]);
    eq(five, [0, 1, 4, 5, 8]);
  }
  const K = gain(R, [u, v, w]);
  const E4 = 4 + four.length;
  const E5 = 5 + u - w + five.length;
  const E6 = 6 + 2 * (2 * u - v - w) + match(b, b).length;
  const E8 = 8 + 2 * (3 * u - v - w - z) + match(c, c).length;
  eq(K, N - g[N] - delta + 2 * R + 1 - v - w);
  eq(E6, 6 + 2 * (2 * u - v - w) + N + 1 - 2 * g[N] - 2 * delta);
  assert(E8 >= N + 9);
  return { K, E4, E5, E6, E8, delta };
}
function frobenius(R: number) {
  const base = sq(R - 1);
  const coins = seq(R - 1).map(i => base - i * i);
  const S = new Set([0]);
  const holes: number[] = [];
  // A run of min(coins) consecutive representable integers proves termination.
  let run = 1;
  for (let n = 1; run < Math.min(...coins); n++) {
    if (coins.some(c => S.has(n - c))) {
      S.add(n);
      run++;
    } else {
      holes.push(n);
      run = 0;
    }
  }
  return holes;
}
check("§5: Table 6 (tab:slopes), refined boxes and monomial rank", () => {
  eq(norm([3, 4]), 25);
  assert(levels([4, 4]).includes(25));
  // Exact rows of Table 6: [R, R^2, g(R^2), delta, K3, K3/3, UB, UB/LB, gamma_{R-1}, F_{R-1}]
  const table6: [number, number, number, number, number, string, number, string, number, number | string][] = [
    [2, 4, 0, 1, 6, "2.000", 2, "1.000", 0, "---"],
    [3, 9, 1, 0, 12, "4.000", 5, "1.250", 3, 5],
    [4, 16, 2, 1, 18, "6.000", 10, "1.667", 8, 12],
    [5, 25, 3, 0, 28, "9.333", 17, "1.821", 15, 25],
    [6, 36, 5, 0, 37, "12.333", 26, "2.108", 27, 47],
    [7, 49, 7, 0, 49, "16.333", 37, "2.265", 34, 61],
    [8, 64, 10, 1, 61, "20.333", 50, "2.459", 45, 68],
    [9, 81, 12, 0, 77, "25.667", 65, "2.532", 59, 89],
    [10, 100, 15, 0, 94, "31.333", 82, "2.617", 72, 108],
    [11, 121, 19, 0, 112, "37.333", 101, "2.705", 86, 143],
    [12, 144, 23, 0, 132, "44.000", 122, "2.773", 106, 172],
  ];
  const computed6 = seq(11, 2).map(R => {
    const U = sq(R - 1) + 1;
    const { K, delta } = blocks(R);
    const holes = frobenius(R);
    const F: number | string = R === 2 ? "---" : holes[holes.length - 1];
    return [R, R * R, g[R * R], delta, K, (K / 3).toFixed(3), U, ((3 * U) / K).toFixed(3), holes.length, F];
  });
  eq(computed6, table6);
  // Starred refined 3-axis boxes in Table 6
  const refined6 = gain(6, [5, 4, 2]);
  const refined10 = gain(10, [9, 6, 4]);
  eq([refined6, (refined6 / 3).toFixed(3)], [38, "12.667"]);
  eq([refined10, (refined10 / 3).toFixed(3)], [96, "32.000"]);
  const { K, E4 } = blocks(10);
  const q = Math.floor((100 - 4) / 3);
  eq([q, E4, refined10, K], [32, 19, 96, 94]);
  eq([q * refined10 + E4, q * K + E4], [3091, 3027]);
  eq([sum([16, 8, 4, 1]), 16 + 4 * 8 + 9 * 4 + 16, 17 * 9 * 5], [29, 100, 765]);
  for (const d of seq(72, 29)) {
    const e = [d - 29, 16, 8, 4, 1].filter(Boolean).sort((x, y) => x - y);
    const monomial = e.slice(1).reduce((x, y) => x * (y + 1), 1);
    const curve = 82 * d - 1;
    eq(monomial, 765 * (d - 28));
    if (d === 32) eq([monomial, curve], [3060, 2623]);
    if (d >= 32) assert(monomial > curve);
  }
  eq((5 / 18).toFixed(4), "0.2778");
  eq(((2 - 1 / Math.SQRT2 - 1 / Math.sqrt(3)) / 3).toFixed(4), "0.2385");
  eq(18 / 5, 3.6);
});

// Over C, reduction modulo 1-t+t^M computes all moments exactly. Its roots
// are nonzero and simple: the only possible common root with its derivative
// is M/(M-1), which fails M*t^(M-1)=1 by the integer comparison below.
function moments(M: number, N: number, last: number, first = 0) {
  const m = BigInt(M);
  assert(m >= 2n && m ** m > (m - 1n) ** (m - 1n));
  const mu = seq(M + first).map(k => bit(k <= N));
  for (let k = M + first; k <= last; k++) mu.push(mu[k - M + 1] - mu[k - M]);
  for (let j = first - 1; j >= 0; j--) mu[j] = mu[j + 1] - mu[M + j];
  return mu;
}
const weights = (R: number, d: number) => levels(Array(d).fill(R - 1));
function complexCost(R: number, d: number) {
  const N = R * R;
  const holes = frobenius(R);
  const F = holes[holes.length - 1];
  const last = d * sq(R - 1);
  const M = last - N - F;
  assert(M >= Math.max(N + 1, F + 2));
  const mu = moments(M, N, last);
  eq(mu[last - F], -1);
  for (const w of weights(R, d)) eq(mu[w], bit(w <= N));
  return M + d;
}
check("§5: thm:curve-ub and complex Frobenius-gap witnesses", () => {
  eq(frobenius(3), [1, 2, 5]);
  for (const R of seq(11, 2)) {
    for (const d of seq(11, 2)) {
      const W = weights(R, d);
      const holes = frobenius(R);
      const last = d * sq(R - 1);
      for (const h of holes) assert(!W.includes(last - h));
      assert(d + W.length - 2 <= (sq(R - 1) + 1) * d - 1);
      if (R === 3 && d >= 3) {
        eq(W, seq(last + 1).filter(w => ![1, 2, 5].includes(last - w)));
        eq(d + W.length - 2, 5 * d - 4);
      }
      if (R <= 4 && W.length <= 24) {
        const mu = interpolate(seq(W.length - 2, 1).map(i => frac(i)), W.slice(2), k => frac(bit(k <= R * R)));
        orbits(d, R, x => {
          const n = norm(x);
          const tips = x.includes(R);
          let val = tips ? frac(0) : mu(n);
          if (n <= 1) val = plus(val, minus(frac(1), mu(n)));
          if (tips && n === R * R) val = plus(val, frac(1));
          eq(val, frac(bit(n <= R * R)));
        });
      }
      if (holes.length > 0) {
        const F = holes[holes.length - 1];
        if (last - R * R - F >= Math.max(R * R + 1, F + 2)) eq(complexCost(R, d), last + d - R * R - F);
      }
    }
  }
  eq(complexCost(3, 6), 16);
  eq(complexCost(4, 5) - 5, 17);
  assert(1 + 2 + (-2) ** 17 < 0);
});

check("§5: radius-three decompositions for d=1,...,5 and polynomial expansion", () => {
  const cubic = moments(3, 2, 4);
  eq(cubic, [1, 1, 1, 0, 0]);
  const rational = interpolate([frac(0), frac(3), frac(3, 2)], [0, 1, 2], () => frac(1));
  eq(rational(3), frac(0));
  const shifted = moments(9, 9, 20, 2);
  eq(shifted.slice(2), [...Array(8).fill(1), ...Array(8).fill(0), -1, 0, 0]);
  assert(!weights(3, 5).includes(18));
  for (const d of seq(12, 1)) {
    orbits(d, 3, x => {
      const a = x.filter(k => k === 1).length;
      const b = x.filter(k => k === 2).length;
      const c = x.filter(k => k === 3).length;
      const tip = bit(c === 1 && a + b === 0);
      const want = bit(norm(x) <= 9);
      eq(tip + bit(!c && ((b === 0 && a <= 9) || (b === 1 && a <= 5) || (b === 2 && a <= 1))), want);
      if (d === 1) eq(want, 1);
      if (d === 2) eq(bit(!c) + bit(!a && !b) * ((1 - (-1) ** c) / 2), want);
      if (d === 3) eq(bit(!c) - bit(b === 3) + tip, want);
      if (d === 4) {
        // Root-of-unity filter: (1+omega^h+omega^(2h))/3 = [3|h].
        const binary = bit(a + b === 4);
        eq(tip + bit(!c) * cubic[b] - binary * bit((b + 1) % 3 === 0), want);
        const correction = binary * (bit(a === 4) + bit(b === 4) - (1 + (-1) ** b) / 2);
        eq(plus(frac(tip + correction), !c && b !== 4 ? rational(b) : frac(0)), frac(want));
      }
      if (d === 5 && !c) {
        const n = norm(x);
        eq(shifted[n] + (n < 2 ? 1 - shifted[n] : 0), want);
      }
    });
  }
});

const { K, E4, E5, E6 } = blocks(3);
function radius3(d: number) {
  const q = Math.floor((d - 4) / 3);
  const lo = d <= 3 ? [1, flat(3, 1, 1), 3 + 2][d - 1] : q * K + [E4, E5, E6][d - 3 * q - 4];
  const hi = d <= 5 ? [1, 1 + 2, 2 + 3, 3 + 3 + 4, 9 + 5][d - 1] : complexCost(3, d);
  const rational = d <= 4 ? [1, 3, 5, 3 + 4 + 4][d - 1] : d + weights(3, d).length - 2;
  const bl = d <= 6 ? [1, flat(3, 1, 1), flat(3, 1, 2), flat(3, 2, 2), five[2], flat(3, 3, 3)][d - 1] : 10;
  const bh = d < 3 || d >= 7 ? bl : upper(d, 3);
  assert(bl <= bh && lo <= hi && hi <= rational);
  if (d >= 6) eq([lo, hi, rational], [4 * d - (d % 3 === 2 ? 9 : 8), 5 * d - 14, 5 * d - 4]);
  return { lo, hi, rational, bl, bh };
}
check("§§5,6: Table 7 (tab:r3) and open windows", () => {
  eq([K, E4, E5, E6], [12, 8, 11, 16]);
  eq(
    seq(7, -3).flatMap(x => seq(7, -3).filter(y => x * x + y * y === 9).map(y => [x, y])),
    [[-3, 0], [0, -3], [0, 3], [3, 0]],
  );
  eq([norm([1, 2, 2]), norm([2, 2, 1]), norm([2, 2, 2])], [9, 9, 12]);
  // Exact rows of Table 7 for d = 1..9: [d, bl, bh, cpLo (full supp. at d=2), waringC, waringQ]
  const table7: [number, number, number, number, number, number][] = [
    [1, 1, 1, 1, 1, 1],
    [2, 3, 3, 3, 3, 3],
    [3, 4, 4, 5, 5, 5],
    [4, 6, 8, 8, 10, 11],
    [5, 8, 8, 11, 14, 21],
    [6, 8, 8, 16, 16, 26],
    [7, 10, 10, 20, 21, 31],
    [8, 10, 10, 23, 26, 36],
    [9, 10, 10, 28, 31, 41],
  ];
  eq(
    seq(9, 1).map(d => {
      const { bl, bh, lo, hi, rational } = radius3(d);
      return [d, bl, bh, lo, hi, rational];
    }),
    table7,
  );
  // Check d = 10..12 as well (verifies asymptotic row d >= 6 formulas)
  for (const d of [10, 11, 12]) {
    const { bl, bh, lo, hi, rational } = radius3(d);
    eq([bl, bh, lo, hi, rational], [10, 10, 4 * d - (d % 3 === 2 ? 9 : 8), 5 * d - 14, 5 * d - 4]);
  }
  eq(radius3(6), { lo: 16, hi: 16, rational: 26, bl: 8, bh: 8 });
  eq([radius3(7).lo, radius3(7).hi], [20, 21]);
});

check("§5: thm:d7-gap and thm:lowdim-gaps", () => {
  eq([2, 3].map(R => blocks(R).K + blocks(R).E4), [11, 20]);
  const pairs = seq(9, 2).map(R => [blocks(R).E6, upper(6, R)]);
  eq(pairs, [[9, 5], [16, 8], [21, 13], [32, 20], [39, 27], [50, 38], [59, 45], [74, 62], [89, 71]]);
  for (const [e, b] of pairs) assert(e > b);
  for (const R of seq(199, 2)) {
    const N = R * R;
    const delta = bit(!(R & (R - 1)));
    const t = 1 + 2 * R - Math.floor(Math.sqrt(N / 2)) - Math.floor(Math.sqrt(N / 3)) - delta;
    const e = N + 1 + 2 * (t - g[N]);
    if (R <= 64) eq(e, blocks(R).E6);
    eq(Math.sign(e - N - 1), R <= 6 ? 1 : R === 7 ? 0 : -1);
    if (R >= 10) {
      const bound = 3 + (2 - 1 / Math.SQRT2 - 1 / Math.sqrt(3)) * R;
      assert(g[N] >= Math.floor((N + 1) / 8) && (N - 7) / 8 > bound && bound > t);
    }
  }
  for (const R of seq(63, 2)) {
    const { E6: e6, delta } = blocks(R);
    if (delta) {
      eq(e6 - upper(6, R), 4 + 2 * (2 * R - 2 - Math.floor(Math.sqrt((R * R) / 2)) - Math.floor(Math.sqrt((R * R) / 3))));
      assert(e6 >= upper(6, R) + 4);
    }
    const a = seq(R - 1, 1);
    const b = levels([R - 1, R - 1], R * R).slice(1);
    const t = a.map(j => b.filter(i => i + j * j <= R * R));
    assert(t.every(row => row.length));
    if (R <= 10) eq(rank(a.map(j => b.map(i => bit(i + j * j <= R * R))), 2), new Set(t.map(row => row[row.length - 1])).size);
  }
  for (const d of seq(10, 3)) {
    eq(flat(1, 1, d - 1), 2);
    for (let mask = 0; mask < 2 ** d; mask++) {
      const x = seq(d).map(i => (mask >> i) & 1);
      eq(bit(!x.slice(1).some(Boolean)) + sum(seq(d - 1, 1).map(i => bit(mask === 2 ** i))), bit(norm(x) <= 1));
    }
  }
});

check("§1: Table 1 (tab:overview) headline regime bounds", () => {
  // d >= 8: border rank R^2+1, exact rank >= R^2+9 for R >= 2
  for (const R of seq(12, 2)) {
    eq(flat(R, 4, 4), R * R + 1);
    assert(blocks(R).E8 >= R * R + 9);
  }
  // d = 6, R = 2^k: exact border rank (2/3)*4^k + 7/3 = N+1-2g, E6 >= bR + 4
  for (const k of seq(6, 1)) {
    const R = 2 ** k;
    const exactBr = (2 * 4 ** k + 7) / 3;
    eq(flat(R, 3, 3), exactBr);
    eq(upper(6, R), exactBr);
    assert(blocks(R).E6 >= exactBr + 4);
  }
  // d = 6, R = 3: 16 vs 8; d = 5: 30 > 24 and [11, 14] at R = 3; d = 3, R = 3: 5 vs 4
  eq([radius3(6).lo, radius3(6).hi, radius3(6).bl, radius3(6).bh], [16, 16, 8, 8]);
  assert(five[6] === 30 && upper(5, 8) === 24 && five[6] > upper(5, 8));
  eq([radius3(5).lo, radius3(5).hi], [11, 14]);
  eq([radius3(3).lo, radius3(3).hi, radius3(3).bl, radius3(3).bh], [5, 5, 4, 4]);
  // d in {3, 4}, R = 2^k (k >= 2): border rank <= R^2/4 + 3
  for (const k of seq(5, 2)) {
    const R = 2 ** k;
    assert(upper(3, R) <= (R * R) / 4 + 3 && upper(4, R) <= (R * R) / 4 + 3);
  }
  // R = 2: border [1,3,3,3,4,5,...], exact [1,3,4, 2d-3...]
  eq(seq(7, 1).map(br2), [1, 3, 3, 3, 4, 5, 5]);
  eq(seq(7, 1).map(cp2), [1, 3, 4, 5, 7, 9, 11]);
});

check("§§5,6: interior identity and boundary-only counterexamples", () => {
  for (const n of seq(9, 2)) {
    const vectors = subsets(n, 2).map(pair => seq(n).map(i => bit(pair.includes(i))));
    eq(vectors.length, (n * (n - 1)) / 2);
    const minor = vectors.map(v =>
      vectors.map(w => {
        const s = norm([...v, ...w]);
        assert(s === 4 && s < sq(3));
        return bit(v.every((x, i) => x === w[i]));
      }),
    );
    eq(rank(minor, 2), vectors.length);
  }
  for (const [R, boundary, ball] of [[4, 2, 4], [10, 4, 7]]) {
    const a = seq(R + 1);
    const sphereMat = a.map(x => a.map(y => bit(x * x + y * y === R * R)));
    eq([certified(sphereMat), flat(R, 1, 1)], [boundary, ball]);
    assert(boundary < ball);
  }
  // Three tips give three simple terms; tip substitution gives the matching lower bound.
  const tips: number[][] = [];
  orbits(3, 4, x => {
    if (norm(x) === 16) tips.push(x);
  });
  eq(tips, [[0, 0, 4]]);
  const residual = seq(3, 1).map(j => levels([3, 3], 16 - j * j).slice(1));
  const lower = 3 + new Set(residual.map(row => row[row.length - 1])).size;
  eq(lower, 6);
  assert(3 < lower);
});

console.log(`Passed ${groups} finite check groups.`);
