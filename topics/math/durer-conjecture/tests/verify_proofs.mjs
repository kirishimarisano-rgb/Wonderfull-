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

console.log('2. Theorem 1, regime 3: the table printed in the paper...');
{
  const tex = fs.readFileSync('paper/durer_cyclic_unfolding.tex', 'utf8');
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
