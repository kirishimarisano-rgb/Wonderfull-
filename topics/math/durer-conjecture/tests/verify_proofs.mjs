// Checks that tie the written proofs to the code. Each one would have caught an error that was
// corrected on 2026-12-31 (see docs/ERRATA_2026-12-31.md).
import fs from 'node:fs';
import assert from 'node:assert/strict';
import { convexHull3D, buildPolyhedronFromFaces, validatePolyhedron, vec3 } from '../src/convex_hull_3d.mjs';
import { unfoldTree, checkUnfolding } from '../src/unfold.mjs';
import { collectAllValidTrees } from '../src/exact_solver.mjs';
import { mulberry32 } from '../src/families.mjs';

const unit = (v) => { const l = Math.hypot(...v); return v.map((x) => x / l); };
const ang = (a, b) => Math.acos(Math.max(-1, Math.min(1, vec3.dot(unit(a), unit(b)))));

console.log('1. Theorem 1, regime 3: the chain encloses the curve z = y^2 + cy + c^2...');
// Largest amount by which the lines Q01-Q12 and Q12-V2 rise above the curve (must be <= 0).
function chainAboveCurve(c, q12z) {
  const y1 = -1.25 * c, z1 = 0.75 * c * c, y2 = 0.5 - 0.25 * c;
  let worst = -Infinity;
  for (let i = 0; i <= 400; i++) {
    const a = y1 + ((y2 - y1) * i) / 400, lineA = z1 + ((q12z - z1) * i) / 400;
    const b = y2 + i / 40, lineB = q12z + (2 + c) * (b - y2);
    worst = Math.max(worst, lineA - (a * a + c * a + c * c), lineB - (b * b + c * b + c * c));
  }
  return worst;
}
for (let k = 1; k <= 40; k++) assert.ok(chainAboveCurve(k / 20, 0.75 * (k / 20) ** 2) <= 1e-12);
assert.ok(chainAboveCurve(0.5, 0.5 * 0.5 + 0.25 * 0.25) > 0.1, 'the old Q12 must be rejected');
console.log('   Corrected chain encloses the curve; the old Q12 cuts through it.');

console.log('2. Theorem 1, regime 3 of the archived proof: the printed table...');
{
  const tex = fs.readFileSync('paper/archive/theorem1_original_proof.tex', 'utf8');
  const rows = [...tex.matchAll(/\$\[([\d.]+),([\d.]+)\]\$ & \$([\d.]+)\$ & \$([\d.]+)\$ & \$([\d.]+)\$ & \$([\d.]+)\$/g)]
    .map((m) => m.slice(1).map(Number)).sort((x, y) => x[0] - y[0]);
  assert.equal(rows.length, 20);
  assert.equal(rows[0][0], 0);
  assert.equal(rows[19][1], 2);
  rows.forEach(([a, b, m, h, Bm, ub], k) => {
    if (k > 0) assert.equal(a, rows[k - 1][1], 'intervals must be contiguous');
    assert.ok(Math.abs(m - (a + b) / 2) < 1e-9 && Math.abs(h - (b - a) / 2) < 1e-9);
    const chain = [[1, -2 * m, 3 * m * m], [1, -1.25 * m, 0.75 * m * m], [1, 0.5 - 0.25 * m, 0.75 * m * m], [0, 1, 2 + m], [0, 0, 1]];
    let B = 0;
    for (let i = 0; i < 4; i++) B += ang(chain[i], chain[i + 1]);
    assert.ok(B <= Bm + 1e-9 && Bm - B < 1.001e-3, `B(${m}) = ${B}, printed ${Bm}`);
    assert.ok(Bm + 7.07 * h <= ub + 1e-9 && ub < Math.PI, `upper bound wrong on [${a}, ${b}]`);
  });
}
console.log('   All 20 printed rows match a fresh computation, cover [0, 2], and stay below pi.');

console.log('2b. Theorem 1, current proof: the printed polynomials, in exact arithmetic...');
{
  // Polynomials are arrays of BigInt over one common denominator: { d, c: [c0, c1, ...] }.
  const gcd = (a, b) => { a = a < 0n ? -a : a; while (b) [a, b] = [b, a % b]; return a; };
  const norm = (p) => {
    let g = p.d; for (const x of p.c) g = gcd(g, x < 0n ? -x : x);
    const c = p.c.map((x) => x / g); while (c.length > 1 && c[c.length - 1] === 0n) c.pop();
    return { d: p.d / g, c };
  };
  const P = (d, ...c) => norm({ d: BigInt(d), c: c.map(BigInt) });
  const add = (p, q, s = 1n) => norm({ d: p.d * q.d, c: Array.from({ length: Math.max(p.c.length, q.c.length) }, (_, i) => (p.c[i] ?? 0n) * q.d + s * (q.c[i] ?? 0n) * p.d) });
  const sub = (p, q) => add(p, q, -1n);
  const mul = (p, q) => {
    const c = Array(p.c.length + q.c.length - 1).fill(0n);
    p.c.forEach((x, i) => q.c.forEach((y, j) => { c[i + j] += x * y; }));
    return norm({ d: p.d * q.d, c });
  };
  const same = (p, q) => sub(p, q).c.every((x) => x === 0n);
  // squared norm of the cross product, and inner product, of vectors with polynomial entries
  const dotP = (u, v) => u.map((x, i) => mul(x, v[i])).reduce((p, q) => add(p, q));
  const cross2 = (u, v) => [[1, 2], [2, 0], [0, 1]].map(([i, j]) => sub(mul(u[i], v[j]), mul(u[j], v[i])))
    .map((x) => mul(x, x)).reduce((p, q) => add(p, q));
  const one = P(1, 1), zero = P(1, 0);
  const W = [one, P(1, 0, -2), P(1, 0, 0, 3)], T1 = [one, P(4, 0, -5), P(4, 0, 0, 3)];
  const T2 = [one, P(4, 2, -1), P(4, 0, 0, 3)], V = [zero, one, P(1, 2, 1)];
  const d = [P(4, 4, 0, 10, 0, 9), P(16, 16, -10, 5, 0, 9), P(4, 2, -1, 6, 3)];
  const r = [mul(P(4, 0, 3), P(2, 2, 1, 6)), mul(P(2, 1, 2), P(32, 32, 0, 0, 0, 9)), P(10, 25, 8)];
  const pairs = [[W, T1], [T1, T2], [T2, V]];
  const sq = (p) => mul(p, p);
  const gap = [
    mul(P(16, 0, 0, 0, 9), add(mul(P(1, 3), sq(P(24, -11, 24))), P(192, 71))),
    mul(sq(P(2, 1, 2)), sq(P(32, 0, 0, 0, 0, 9))), P(100, 25, 0, 164, 0, -100)];
  pairs.forEach(([u, v], j) => {
    assert.ok(same(dotP(u, v), d[j]), `d_${j + 1}`);
    assert.ok(same(sub(sq(r[j]), cross2(u, v)), gap[j]), `rho_${j + 1}^2 - kappa_${j + 1}^2`);
  });
  const k = P(5, 3, -4), two = P(1, 2, 1);
  const I = sub(sub(mul(d[0], d[1]), mul(r[0], r[1])), mul(k, add(mul(d[0], r[1]), mul(d[1], r[0]))));
  const J = sub(sub(mul(two, d[2]), r[2]), mul(sub(P(20, 1), k), add(d[2], mul(two, r[2]))));
  // read the expanded polynomials from the paper
  const tex = fs.readFileSync('paper/durer_cyclic_unfolding.tex', 'utf8').replace(/\\bigl|\\bigr|\\left|\\right|\\qquad|\\\\|&|\s/g, '');
  const printed = (den) => {
    const m = tex.match(new RegExp(`=\\\\tfrac\\{1\\}\\{${den}\\}\\(([^()]*)\\)`));
    assert.ok(m, `polynomial with denominator ${den} not found`);
    return m[1].match(/[+-]?\d+(?:c(?:\^\{?\d+\}?)?)?/g).reduce((p, term) => {
      const [, co, hasC, e] = term.match(/^([+-]?\d+)(c(?:\^\{?(\d+)\}?)?)?$/);
      const deg = hasC ? Number(e ?? 1) : 0;
      return add(p, P(den, ...Array(deg).fill(0), co));
    }, zero);
  };
  assert.ok(same(printed(2560), I), 'I(c) as printed');
  assert.ok(same(printed(400), J), 'J(c) as printed');
  assert.ok(!same(printed(400), add(J, P(400, 1))), 'a changed coefficient must be noticed');
  // Bernstein coefficients on [0, 1]: b_i = sum_j C(i, j) / C(m, j) * a_j
  const C = (n, j) => { let x = 1n; for (let i = 0n; i < BigInt(j); i++) x = x * (BigInt(n) - i) / (i + 1n); return x; };
  const bernsteinPositive = (p, m) => {
    const L = Array.from({ length: m + 1 }, (_, j) => C(m, j)).reduce((x, y) => x / gcd(x, y) * y, 1n);
    return Array.from({ length: m + 1 }, (_, i) => p.c.reduce((s, a, j) => s + (j <= i ? a * C(i, j) * (L / C(m, j)) : 0n), 0n)).every((x) => x > 0n);
  };
  assert.ok(bernsteinPositive(I, 11) && bernsteinPositive(J, 4), 'Bernstein coefficients must be positive');
  assert.ok(!bernsteinPositive(sub(J, P(1, 1)), 4), 'J - 1 is not positive and must be rejected');
}
console.log('   d_j, rho_j, I(c) and J(c) match the paper; all Bernstein coefficients are positive.');

function tetra(P) {
  const cen = [0, 1, 2].map((k) => P.reduce((s, p) => s + p[k], 0) / 4);
  const faces = [[0, 1, 2], [0, 2, 3], [0, 1, 3], [1, 2, 3]].map(([a, b, c]) => {
    const n = vec3.cross(vec3.sub(P[b], P[a]), vec3.sub(P[c], P[a]));
    return vec3.dot(n, vec3.sub(cen, P[a])) > 0 ? [a, c, b] : [a, b, c];
  });
  return buildPolyhedronFromFaces(P, faces);
}

console.log('3. Tetrahedra: not every edge unfolding is a net, but cutting at one vertex always works...');
{
  const poly = tetra([[0, 0, 0], [6, 5, 1], [3, 2, 0], [5, 4, 0]]);
  assert.ok(validatePolyhedron(poly).ok);
  assert.equal(collectAllValidTrees(poly).trees.length, 14, '14 of the 16 unfoldings are overlap-free');
}
{
  const rng = mulberry32(20261231);
  let tested = 0, someOverlap = 0;
  while (tested < 20000) {
    const h = 10 ** (-3 * rng());
    const P = Array.from({ length: 4 }, () => [rng(), rng(), h * rng()]);
    const poly = tetra(P);
    if (!validatePolyhedron(poly).ok) continue;
    tested++;
    const id = P.map((p) => poly.vertices.findIndex((v) => v.every((x, i) => x === p[i])));
    const valid = (cutPairs) => {
      const cut = new Set(cutPairs.map(([a, b]) => `${Math.min(id[a], id[b])},${Math.max(id[a], id[b])}`));
      const tree = [];
      poly.edges.forEach((e, i) => { if (!cut.has(`${Math.min(e.u, e.v)},${Math.max(e.u, e.v)}`)) tree.push(i); });
      return checkUnfolding(unfoldTree(poly, tree, 0), 1e-9).valid;
    };
    for (let v = 0; v < 4; v++) assert.ok(valid([0, 1, 2, 3].filter((w) => w !== v).map((w) => [v, w])), 'star cut overlapped');
    const cycle = [[0, 1], [1, 2], [2, 3], [3, 0]];
    const ok = cycle.map((_, k) => valid(cycle.filter((_, j) => j !== k)));
    if (ok.includes(false)) someOverlap++;
    assert.ok(ok.includes(true), 'Bistar-Bridge conjecture fails for a tetrahedron');
  }
  console.log(`   ${tested} random tetrahedra: star cuts always valid, ${someOverlap} have an overlapping path cut, one of the 4 cycle cuts always works.`);
}

console.log('4. Pyramids: petal unfolding...');
{
  const s = JSON.parse(fs.readFileSync('results/proof_attack_summary.json', 'utf8')).test1_pyramids;
  assert.equal(s.petalValid, s.total);
  assert.equal(s.hasCounterexample, false);
  console.log(`   ${s.petalValid}/${s.total} recorded instances overlap-free, as the proof requires.`);
}

console.log('5. Spanning Star Lemma: cutting all edges at a vertex adjacent to every other vertex...');
{
  const starCuts = (poly) => {
    const out = [];
    for (let v = 0; v < poly.V; v++) {
      const cut = new Set();
      poly.edges.forEach((e, i) => { if (e.u === v || e.v === v) cut.add(i); });
      if (cut.size !== poly.V - 1) continue;
      const tree = poly.edges.map((_, i) => i).filter((i) => !cut.has(i));
      out.push(checkUnfolding(unfoldTree(poly, tree, 0), 1e-9).valid);
    }
    return out;
  };
  const rng = mulberry32(77);
  let bipyramids = 0, cyclic = 0, cuts = 0;
  while (bipyramids < 3000) {
    const h = 10 ** (-2.5 * rng());
    const poly = convexHull3D(Array.from({ length: 5 }, () => [rng(), rng(), h * rng()]));
    if (poly.V !== 5 || poly.F !== 6 || !validatePolyhedron(poly).ok) continue;
    bipyramids++;
    const r = starCuts(poly);
    assert.equal(r.length, 3, 'a triangular bipyramid has 3 vertices adjacent to all others');
    assert.ok(!r.includes(false), 'star cut of a bipyramid overlapped');
    cuts += r.length;
  }
  while (cyclic < 1500) {
    const n = 5 + Math.floor(rng() * 12);
    let x = 0;
    const raw = Array.from({ length: n }, () => (x += 0.05 + rng()));
    const mid = raw[0] + (x - raw[0]) * rng();
    const t = raw.map((u) => (3 * (u - mid)) / (x - raw[0]));
    const A = Array.from({ length: 3 }, () => [2 * rng() - 1, 2 * rng() - 1, 2 * rng() - 1]);
    const poly = convexHull3D(t.map((u) => A.map((r) => r[0] * u + r[1] * u * u + r[2] * u * u * u)));
    if (poly.V !== n || poly.F !== 2 * n - 4 || !validatePolyhedron(poly).ok) continue;
    cyclic++;
    const r = starCuts(poly);
    assert.ok(r.length >= 2, 'v1 and vn must be adjacent to all other vertices');
    assert.ok(!r.includes(false), 'star cut of an affine cyclic polytope overlapped');
    cuts += r.length;
  }
  console.log(`   ${bipyramids} bipyramids and ${cyclic} affine cyclic polytopes: all ${cuts} star cuts overlap-free.`);
}
console.log('ALL PROOF CHECKS PASSED.');
