import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { buildPolyhedronFromFaces, validatePolyhedron, vec3 } from './convex_hull_3d.mjs';
import { unfoldTree, checkUnfolding, renderNetSVG } from './unfold.mjs';
import { mulberry32 } from './families.mjs';

const RESULTS_DIR = path.resolve('results');
fs.mkdirSync(RESULTS_DIR, { recursive: true });
const TETRA_POINTS = [[0, 0, 0], [6, 5, 1], [3, 2, 0], [5, 4, 0]];
const rng = mulberry32(2026113033);

function buildGaleCurve(pts) {
  const n = pts.length;
  const rawFaces = [];
  for (let i = 1; i <= n - 2; i++) rawFaces.push([0, i, i + 1]);
  for (let i = 0; i <= n - 3; i++) rawFaces.push([i, i + 1, n - 1]);
  const c = [0, 0, 0];
  for (const p of pts) { c[0] += p[0]; c[1] += p[1]; c[2] += p[2]; }
  c[0] /= n; c[1] /= n; c[2] /= n;

  const oriented = rawFaces.map(([a, b, d]) => {
    const nrm = vec3.cross(vec3.sub(pts[b], pts[a]), vec3.sub(pts[d], pts[a]));
    return vec3.dot(nrm, vec3.sub(c, pts[a])) > 0 ? [a, d, b] : [a, b, d];
  });
  const poly = buildPolyhedronFromFaces(pts, oriented);

  const map = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < poly.V; j++) {
      if (poly.vertices[j][0] === pts[i][0] && poly.vertices[j][1] === pts[i][1] && poly.vertices[j][2] === pts[i][2]) {
        map[i] = j;
        break;
      }
    }
  }

  const cut = new Set();
  for (let i = 0; i < n - 1; i++) {
    const a = map[i], b = map[i + 1];
    cut.add(`${Math.min(a, b)},${Math.max(a, b)}`);
  }
  const tree = [];
  for (let e = 0; e < poly.E; e++) {
    const ed = poly.edges[e];
    if (!cut.has(`${Math.min(ed.u, ed.v)},${Math.max(ed.u, ed.v)}`)) tree.push(e);
  }

  // Compute Theta_L and Theta_U
  const vMin = map[0], vMax = map[n - 1];
  let thetaL = 0, thetaU = 0;
  for (let f = 0; f < poly.F; f++) {
    const fv = poly.faces[f];
    const angAt = (v) => {
      const idx = fv.indexOf(v);
      const p = poly.vertices[v], a = poly.vertices[fv[(idx + 1) % 3]], b = poly.vertices[fv[(idx + 2) % 3]];
      return Math.acos(Math.max(-1, Math.min(1, vec3.dot(vec3.normalize(vec3.sub(a, p)), vec3.normalize(vec3.sub(b, p))))));
    };
    if (f < n - 2) thetaL += angAt(vMin);
    else thetaU += angAt(vMax);
  }

  return { poly, tree, map, thetaL, thetaU };
}

// ============================================================================
// MODULE 1: Massive Verification of Theorem 2 (ECT Monotone-Octant Families)
// ============================================================================
console.log('=== MODULE 1: Theorem 2 (1,500 ECT Monotone-Octant Polytopes) ===');

const ectFamilies = [
  {
    name: 'exponential',
    gen: (n, r) => {
      const a = 0.2 + r() * 0.5, b = a + 0.3 + r() * 0.6, c = b + 0.3 + r() * 0.8;
      const sx = 0.1 + r() * 20, sy = 0.1 + r() * 20, sz = 0.1 + r() * 20;
      const ts = Array.from({ length: n }, () => (r() * 2 - 1) * 1.5).sort((x, y) => x - y);
      for (let i = 1; i < n; i++) if (ts[i] <= ts[i - 1] + 0.02) ts[i] = ts[i - 1] + 0.02;
      return ts.map((t) => [sx * Math.exp(a * t), sy * Math.exp(b * t), sz * Math.exp(c * t)]);
    },
  },
  {
    name: 'power',
    gen: (n, r) => {
      const p = 1.2 + r() * 1.5, q = p + 0.5 + r() * 2.0;
      const sx = 0.1 + r() * 20, sy = 0.1 + r() * 20, sz = 0.1 + r() * 20;
      const xs = Array.from({ length: n }, () => 0.1 + r() * 2.5).sort((x, y) => x - y);
      for (let i = 1; i < n; i++) if (xs[i] <= xs[i - 1] + 0.02) xs[i] = xs[i - 1] + 0.02;
      return xs.map((x) => [sx * x, sy * Math.pow(x, p), sz * Math.pow(x, q)]);
    },
  },
  {
    name: 'hyperbolic',
    gen: (n, r) => {
      const sx = 0.1 + r() * 20, sy = 0.1 + r() * 20, sz = 0.1 + r() * 20;
      const xs = Array.from({ length: n }, () => 0.1 + r() * 2.5).sort((x, y) => x - y);
      for (let i = 1; i < n; i++) if (xs[i] <= xs[i - 1] + 0.02) xs[i] = xs[i - 1] + 0.02;
      return xs.map((x) => [sx * x, sy * Math.cosh(x), sz * Math.sinh(x)]);
    },
  },
  {
    name: 'log_quadratic',
    gen: (n, r) => {
      const sx = 0.1 + r() * 20, sy = 0.1 + r() * 20, sz = 0.1 + r() * 20;
      const xs = Array.from({ length: n }, () => 0.2 + r() * 3.0).sort((x, y) => x - y);
      for (let i = 1; i < n; i++) if (xs[i] <= xs[i - 1] + 0.02) xs[i] = xs[i - 1] + 0.02;
      return xs.map((x) => [sx * x, sy * Math.log(x), sz * x * x]);
    },
  },
  {
    name: 'quarter_helix',
    gen: (n, r) => {
      const R = 0.5 + r() * 10, c = 0.2 + r() * 10;
      const ths = Array.from({ length: n }, () => 0.02 + r() * (Math.PI / 2 - 0.04)).sort((x, y) => x - y);
      for (let i = 1; i < n; i++) if (ths[i] <= ths[i - 1] + 0.01) ths[i] = ths[i - 1] + 0.01;
      return ths.map((th) => [R * Math.cos(th), R * Math.sin(th), c * th]);
    },
  },
];

const ectStats = {};
for (const fam of ectFamilies) {
  let maxThetaL = 0, maxThetaU = 0, passed = 0;
  for (let i = 0; i < 300; i++) {
    const n = 4 + (i % 25);
    const pts = fam.gen(n, rng);
    const { poly, tree, thetaL, thetaU } = buildGaleCurve(pts);
    assert.ok(thetaL < Math.PI, `${fam.name} i=${i} Theta_L=${thetaL} >= pi`);
    assert.ok(thetaU < Math.PI, `${fam.name} i=${i} Theta_U=${thetaU} >= pi`);
    const res = checkUnfolding(unfoldTree(poly, tree, 0), 1e-9);
    assert.ok(res.valid, `${fam.name} i=${i} overlapped!`);
    if (thetaL > maxThetaL) maxThetaL = thetaL;
    if (thetaU > maxThetaU) maxThetaU = thetaU;
    passed++;
  }
  ectStats[fam.name] = {
    passed,
    maxThetaLDeg: +((maxThetaL * 180) / Math.PI).toFixed(2),
    maxThetaUDeg: +((maxThetaU * 180) / Math.PI).toFixed(2),
  };
}
console.table(ectStats);

// Save SVGs for exponential and quarter_helix
{
  const ptsExp = Array.from({ length: 14 }, (_, i) => -1 + 0.2 * i).map((t) => [Math.exp(0.5 * t), 4 * Math.exp(1.2 * t), 0.4 * Math.exp(2.2 * t)]);
  const { poly, tree } = buildGaleCurve(ptsExp);
  fs.writeFileSync(path.join(RESULTS_DIR, 'ect_exponential_unfolding.svg'), renderNetSVG(unfoldTree(poly, tree, 0), tree, poly, { title: 'ECT Exponential Moment Curve (n=14)' }));

  const ptsHel = Array.from({ length: 14 }, (_, i) => 0.05 + (i / 13) * (Math.PI / 2 - 0.1)).map((th) => [5 * Math.cos(th), 5 * Math.sin(th), 3 * th]);
  const h = buildGaleCurve(ptsHel);
  fs.writeFileSync(path.join(RESULTS_DIR, 'ect_helix_unfolding.svg'), renderNetSVG(unfoldTree(h.poly, h.tree, 0), h.tree, h.poly, { title: 'ECT Quarter-Turn Helix (n=14)' }));
}

// ============================================================================
// MODULE 2: Exact-Integer Affine Counterexample to T_curve, smallest non-tetrahedral size n = 5
// (the search starts at n = 5; the minimal size is n = 4, see MODULE 3)
// ============================================================================
console.log('\n=== MODULE 2: Exact-Integer Affine Counterexample to T_curve with n >= 5 ===');
let minNFound = null;
let rescuedCount = 0, totalOverlapTested = 0;

for (const n of [5, 6, 7, 8, 9, 10, 11]) {
  let foundAtN = null;
  for (let trial = 0; trial < 1200; trial++) {
    const ts = Array.from({ length: n }, () => Math.tan((rng() - 0.5) * 2.8)).sort((a, b) => a - b);
    for (let i = 1; i < n; i++) if (ts[i] <= ts[i - 1] + 0.01) ts[i] = ts[i - 1] + 0.01;
    const s1 = Math.pow(10, rng() * 3 - 1.5), s2 = Math.pow(10, rng() * 3 - 1.5), s3 = Math.pow(10, rng() * 3 - 1.5);
    const A = [
      (rng() * 2 - 1) * s1, (rng() * 2 - 1) * s1, (rng() * 2 - 1) * s1,
      (rng() * 2 - 1) * s2, (rng() * 2 - 1) * s2, (rng() * 2 - 1) * s2,
      (rng() * 2 - 1) * s3, (rng() * 2 - 1) * s3, (rng() * 2 - 1) * s3,
    ];
    const pts = ts.map((t) => {
      const x = t, y = t * t, z = t * t * t;
      return [A[0] * x + A[1] * y + A[2] * z, A[3] * x + A[4] * y + A[5] * z, A[6] * x + A[7] * y + A[8] * z];
    });
    let g;
    try { g = buildGaleCurve(pts); } catch { continue; }
    if (!validatePolyhedron(g.poly).ok) continue;
    const res = checkUnfolding(unfoldTree(g.poly, g.tree, 0), 1e-9);
    if (!res.valid && res.maxPenetration > 0.05) {
      totalOverlapTested++;
      // Test Bistar-Bridge Rescue: hinge across (v_k, v_{k+1}) instead of (v_1, v_n)
      let rescuedTree = null;
      const spA = g.map[0], spB = g.map[n - 1];
      for (let k = 0; k < n - 1; k++) {
        const u = g.map[k], v = g.map[k + 1];
        const cutB = new Set([`${Math.min(spA, spB)},${Math.max(spA, spB)}`]);
        for (let j = 0; j < n - 1; j++) {
          if (j === k) continue;
          const a = g.map[j], b = g.map[j + 1];
          cutB.add(`${Math.min(a, b)},${Math.max(a, b)}`);
        }
        const candT = [];
        for (let e = 0; e < g.poly.E; e++) {
          const ed = g.poly.edges[e];
          if (!cutB.has(`${Math.min(ed.u, ed.v)},${Math.max(ed.u, ed.v)}`)) candT.push(e);
        }
        if (candT.length === g.poly.F - 1 && checkUnfolding(unfoldTree(g.poly, candT, 0), 1e-9).valid) {
          rescuedTree = candT;
          break;
        }
      }
      if (rescuedTree) rescuedCount++;
      if (!foundAtN && rescuedTree) {
        foundAtN = { n, pts, g, res, rescuedTree };
        break;
      }
    }
  }
  if (foundAtN && !minNFound) {
    minNFound = foundAtN;
    console.log(`   Found overlap at n=${n}! maxPen=${foundAtN.res.maxPenetration.toFixed(4)}`);
    break;
  }
}

assert.ok(minNFound, 'Expected to find an affine cyclic counterexample!');

// Integerize minimal-n counterexample
let intDiscovery = null;
for (const S of [10, 100, 1000]) {
  const intPts = minNFound.pts.map((p) => p.map((x) => Math.round(x * S)));
  let gInt;
  try { gInt = buildGaleCurve(intPts); } catch { continue; }
  if (!validatePolyhedron(gInt.poly).ok) continue;
  const placedBad = unfoldTree(gInt.poly, gInt.tree, 0);
  const res12 = checkUnfolding(placedBad, 1e-12);
  const res6 = checkUnfolding(placedBad, 1e-6);
  if (!res12.valid && !res6.valid && res6.maxPenetration > 0.01) {
    // Find Bistar-Bridge rescue on exact integer polyhedron
    let rescuedInt = null;
    const n = intPts.length;
    const spA = gInt.map[0], spB = gInt.map[n - 1];
    for (let k = 0; k < n - 1; k++) {
      const cutB = new Set([`${Math.min(spA, spB)},${Math.max(spA, spB)}`]);
      for (let j = 0; j < n - 1; j++) {
        if (j === k) continue;
        const a = gInt.map[j], b = gInt.map[j + 1];
        cutB.add(`${Math.min(a, b)},${Math.max(a, b)}`);
      }
      const candT = [];
      for (let e = 0; e < gInt.poly.E; e++) {
        const ed = gInt.poly.edges[e];
        if (!cutB.has(`${Math.min(ed.u, ed.v)},${Math.max(ed.u, ed.v)}`)) candT.push(e);
      }
      if (candT.length === gInt.poly.F - 1 && checkUnfolding(unfoldTree(gInt.poly, candT, 0), 1e-6).valid) {
        rescuedInt = candT;
        break;
      }
    }
    if (rescuedInt) {
      intDiscovery = {
        type: 'AFFINE_CYCLIC_TCURVE_COUNTEREXAMPLE',
        scale: S,
        n,
        V: gInt.poly.V,
        E: gInt.poly.E,
        F: gInt.poly.F,
        vertices: gInt.poly.vertices,
        faces: gInt.poly.faces,
        edges: gInt.poly.edges.map((e) => [e.u, e.v, e.f1, e.f2]),
        tCurveDualTree: gInt.tree,
        bistarBridgeRescuedTree: rescuedInt,
        maxPenetration: res6.maxPenetration,
        overlapPairs: res6.overlapPairs,
      };
      fs.writeFileSync(
        path.join(RESULTS_DIR, 'affine_tcurve_counterexample.svg'),
        renderNetSVG(placedBad, gInt.tree, gInt.poly, { overlapPairs: res6.overlapPairs, title: `Affine Cyclic T_curve Counterexample (n=${n})` })
      );
      fs.writeFileSync(
        path.join(RESULTS_DIR, 'affine_tcurve_rescued.svg'),
        renderNetSVG(unfoldTree(gInt.poly, rescuedInt, 0), rescuedInt, gInt.poly, { title: `Bistar-Bridge Rescued Unfolding (n=${n})` })
      );
      console.log(`   Integerized at S=${S}: V=${gInt.poly.V}, F=${gInt.poly.F}, maxPen=${res6.maxPenetration.toFixed(4)}`);
      break;
    }
  }
}

assert.ok(intDiscovery, 'Failed to integerize affine counterexample!');
fs.writeFileSync(
  path.join(RESULTS_DIR, 'ect_and_affine_discoveries.json'),
  JSON.stringify({ timestamp: new Date().toISOString(), ectStats, intDiscovery }, null, 2)
);
console.log('Saved results/ect_and_affine_discoveries.json and SVG visualizations.');

// ============================================================================
// MODULE 3: The minimal size is n = 4 (every tetrahedron is an affine cyclic polytope)
// ============================================================================
console.log('\n=== MODULE 3: Minimal Affine Counterexample to T_curve, n = 4 ===');
{
  // Rows of 6A, with A gamma(0) = v1, ..., A gamma(3) = v4 and det A = 1/6 > 0.
  const A6 = [[91, -69, 14], [80, -63, 13], [18, -15, 3]];
  const pts = [0, 1, 2, 3].map((t) => A6.map((r) => (r[0] * t + r[1] * t * t + r[2] * t * t * t) / 6));
  assert.deepEqual(pts, TETRA_POINTS);
  const g = buildGaleCurve(pts);
  assert.ok(validatePolyhedron(g.poly).ok);
  const placedBad = unfoldTree(g.poly, g.tree, 0);
  const res = checkUnfolding(placedBad, 1e-6);
  assert.ok(!res.valid && res.maxPenetration > 0.5, 'n=4 example must overlap');
  const key = (a, b) => `${Math.min(a, b)},${Math.max(a, b)}`;
  const rescues = [];
  for (let k = 0; k < 3; k++) {
    const cut = new Set([key(g.map[0], g.map[3])]);
    for (let j = 0; j < 3; j++) if (j !== k) cut.add(key(g.map[j], g.map[j + 1]));
    const tree = g.poly.edges.map((_, e) => e).filter((e) => !cut.has(key(g.poly.edges[e].u, g.poly.edges[e].v)));
    if (checkUnfolding(unfoldTree(g.poly, tree, 0), 1e-9).valid) rescues.push(tree);
  }
  assert.ok(rescues.length > 0, 'n=4 example must be rescued by a Bistar-Bridge cut');
  fs.writeFileSync(
    path.join(RESULTS_DIR, 'affine_tcurve_counterexample_n4.json'),
    JSON.stringify({
      type: 'AFFINE_CYCLIC_TCURVE_COUNTEREXAMPLE',
      scale: 1,
      n: 4,
      V: g.poly.V,
      E: g.poly.E,
      F: g.poly.F,
      parameters: [0, 1, 2, 3],
      affineMatrixTimes6: A6,
      vertices: g.poly.vertices,
      faces: g.poly.faces,
      edges: g.poly.edges.map((e) => [e.u, e.v, e.f1, e.f2]),
      tCurveDualTree: g.tree,
      bistarBridgeRescuedTree: rescues[0],
      maxPenetration: res.maxPenetration,
      overlapPairs: res.overlapPairs,
    }, null, 2)
  );
  fs.writeFileSync(
    path.join(RESULTS_DIR, 'affine_tcurve_counterexample_n4.svg'),
    renderNetSVG(placedBad, g.tree, g.poly, { overlapPairs: res.overlapPairs, title: 'Tetrahedron T_curve Counterexample (n=4)' })
  );
  console.log(`   Tetrahedron ${JSON.stringify(TETRA_POINTS)}: maxPen=${res.maxPenetration.toFixed(4)}, rescued by ${rescues.length}/3 Bistar-Bridge cuts`);
}
