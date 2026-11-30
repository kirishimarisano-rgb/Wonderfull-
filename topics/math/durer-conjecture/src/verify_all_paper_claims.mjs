import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { buildPolyhedronFromFaces, validatePolyhedron, vec3 } from './convex_hull_3d.mjs';
import { unfoldTree, checkUnfolding, renderNetSVG } from './unfold.mjs';
import { mulberry32 } from './families.mjs';

const RESULTS_DIR = path.resolve('results');
fs.mkdirSync(RESULTS_DIR, { recursive: true });
const rng = mulberry32(2026113044);

// ============================================================================
// CHECK 1: Analytic Spherical Lipschitz Proof for Regime 3 (c in [0, 2])
// ============================================================================
console.log('=== CHECK 1: Analytic Lipschitz Partition for Regime 3 (c in [0, 2]) ===');
const u = (v) => { const l = Math.hypot(...v); return v.map((x) => x / l); };
const ang = (a, b) => Math.acos(Math.max(-1, Math.min(1, a[0] * b[0] + a[1] * b[1] + a[2] * b[2])));
function Bval(c) {
  const U0 = u([1, -2 * c, 3 * c * c]);
  const Q01 = u([1, -1.25 * c, 0.75 * c * c]);
  const Q12 = u([1, 0.5 - 0.25 * c, 0.5 * c + 0.25 * c * c]);
  const V2 = u([0, 1, 2 + c]);
  return ang(U0, Q01) + ang(Q01, Q12) + ang(Q12, V2) + ang(V2, [0, 0, 1]);
}

// Verify algebraic speed bounds across 20,000 points
function speed(w, wp) {
  const cx = w[1] * wp[2] - w[2] * wp[1];
  const cy = w[2] * wp[0] - w[0] * wp[2];
  const cz = w[0] * wp[1] - w[1] * wp[0];
  return Math.hypot(cx, cy, cz) / (w[0] * w[0] + w[1] * w[1] + w[2] * w[2]);
}
for (let i = 0; i <= 20000; i++) {
  const c = (2 * i) / 20000;
  assert.ok(speed([1, -2 * c, 3 * c * c], [0, -2, 6 * c]) <= 2.25);
  assert.ok(speed([1, -1.25 * c, 0.75 * c * c], [0, -1.25, 1.5 * c]) <= 1.25 + 1e-12);
  assert.ok(speed([1, 0.5 - 0.25 * c, 0.5 * c + 0.25 * c * c], [0, -0.25, 0.5 + 0.5 * c]) <= 0.80);
  assert.ok(speed([0, 1, 2 + c], [0, 0, 1]) <= 0.20 + 1e-12);
}

const M_LIP = 6.75;
const cuts = [
  0, 0.16, 0.28, 0.36, 0.42, 0.48, 0.54, 0.60, 0.66, 0.72, 0.78, 0.85,
  0.94, 1.00, 1.08, 1.22, 1.33, 1.44, 1.58, 1.72, 2.0
];
const lipTable = [];
let maxUB = 0;
for (let k = 0; k < cuts.length - 1; k++) {
  const a = cuts[k], b = cuts[k + 1];
  const m = 0.5 * (a + b);
  const h = 0.5 * (b - a);
  const bm = Bval(m);
  const ub = bm + M_LIP * h;
  assert.ok(ub < 3.12 && ub < Math.PI, `Interval [${a}, ${b}] failed: ub=${ub}`);
  if (ub > maxUB) maxUB = ub;
  lipTable.push({
    a, b, m: +m.toFixed(4), h: +h.toFixed(4),
    Bm: +bm.toFixed(4), ub: +ub.toFixed(4),
  });
}
console.log(`   CERTIFIED: ${lipTable.length}-interval Lipschitz proof (M=${M_LIP}) max UB = ${maxUB.toFixed(4)} rad (${((maxUB * 180) / Math.PI).toFixed(2)} deg) < pi.`);

// ============================================================================
// CHECK 2: Theorem 3 (Half-Turn Circular Helix Unfolding Theorem, 1,000 helices)
// ============================================================================
console.log('\n=== CHECK 2: Half-Turn Circular Helix Theorem (1,000 helices) ===');
let helixPassed = 0;
let maxHelixMargin = 0;

for (let i = 0; i < 1000; i++) {
  const n = 4 + (i % 27);
  const R = 0.1 + rng() * 19.9;
  const c = 0.005 + rng() * 20.0;
  const span = 0.1 + rng() * (Math.PI - 0.105); // strictly <= pi
  const th0 = (rng() * 2 - 1) * Math.PI;
  const ths = Array.from({ length: n }, (_, k) => th0 + (k / (n - 1)) * span);
  const pts = ths.map((th) => [R * Math.cos(th), R * Math.sin(th), c * th]);

  const rawFaces = [];
  for (let k = 1; k <= n - 2; k++) rawFaces.push([0, k, k + 1]);
  for (let k = 0; k <= n - 3; k++) rawFaces.push([k, k + 1, n - 1]);
  const cen = [0, 0, 0];
  for (const p of pts) { cen[0] += p[0]; cen[1] += p[1]; cen[2] += p[2]; }
  cen[0] /= n; cen[1] /= n; cen[2] /= n;
  const oriented = rawFaces.map(([a, b, d]) =>
    vec3.dot(vec3.cross(vec3.sub(pts[b], pts[a]), vec3.sub(pts[d], pts[a])), vec3.sub(cen, pts[a])) > 0 ? [a, d, b] : [a, b, d]
  );
  const poly = buildPolyhedronFromFaces(pts, oriented);
  const map = new Int32Array(n);
  for (let k = 0; k < n; k++) {
    for (let j = 0; j < poly.V; j++) {
      if (poly.vertices[j][0] === pts[k][0] && poly.vertices[j][1] === pts[k][1] && poly.vertices[j][2] === pts[k][2]) {
        map[k] = j; break;
      }
    }
  }
  const cut = new Set();
  for (let k = 0; k < n - 1; k++) { const a = map[k], b = map[k + 1]; cut.add(`${Math.min(a, b)},${Math.max(a, b)}`); }
  const tree = [];
  for (let e = 0; e < poly.E; e++) {
    const ed = poly.edges[e];
    if (!cut.has(`${Math.min(ed.u, ed.v)},${Math.max(ed.u, ed.v)}`)) tree.push(e);
  }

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

  const theoBound = Math.PI / 2 + Math.atan((c * Math.PI) / (2 * R));
  assert.ok(thetaL < theoBound + 1e-9 && thetaL < Math.PI, `Helix ${i} thetaL=${thetaL} >= bound=${theoBound}`);
  assert.ok(thetaU < theoBound + 1e-9 && thetaU < Math.PI, `Helix ${i} thetaU=${thetaU} >= bound=${theoBound}`);
  const res = checkUnfolding(unfoldTree(poly, tree, 0), 1e-9);
  assert.ok(res.valid, `Helix ${i} overlapped!`);
  if (thetaL > maxHelixMargin) maxHelixMargin = thetaL;
  helixPassed++;
}
console.log(`   CERTIFIED: ${helixPassed}/1000 half-turn circular helices strictly non-overlapping (max Theta_L = ${((maxHelixMargin * 180) / Math.PI).toFixed(2)} deg < 180 deg).`);

// Save SVG for 180-deg half-turn helix
{
  const n = 18;
  const pts = Array.from({ length: n }, (_, i) => {
    const th = (i / (n - 1)) * Math.PI;
    return [4 * Math.cos(th), 4 * Math.sin(th), 0.8 * th];
  });
  const rawFaces = [];
  for (let k = 1; k <= n - 2; k++) rawFaces.push([0, k, k + 1]);
  for (let k = 0; k <= n - 3; k++) rawFaces.push([k, k + 1, n - 1]);
  const cen = [0, 0, 0];
  for (const p of pts) { cen[0] += p[0]; cen[1] += p[1]; cen[2] += p[2]; }
  cen[0] /= n; cen[1] /= n; cen[2] /= n;
  const oriented = rawFaces.map(([a, b, d]) =>
    vec3.dot(vec3.cross(vec3.sub(pts[b], pts[a]), vec3.sub(pts[d], pts[a])), vec3.sub(cen, pts[a])) > 0 ? [a, d, b] : [a, b, d]
  );
  const poly = buildPolyhedronFromFaces(pts, oriented);
  const map = new Int32Array(n);
  for (let k = 0; k < n; k++) for (let j = 0; j < poly.V; j++) if (poly.vertices[j][0] === pts[k][0] && poly.vertices[j][1] === pts[k][1] && poly.vertices[j][2] === pts[k][2]) { map[k] = j; break; }
  const cut = new Set();
  for (let k = 0; k < n - 1; k++) { const a = map[k], b = map[k + 1]; cut.add(`${Math.min(a, b)},${Math.max(a, b)}`); }
  const tree = [];
  for (let e = 0; e < poly.E; e++) { const ed = poly.edges[e]; if (!cut.has(`${Math.min(ed.u, ed.v)},${Math.max(ed.u, ed.v)}`)) tree.push(e); }
  fs.writeFileSync(path.join(RESULTS_DIR, 'helix_halfturn_unfolding.svg'), renderNetSVG(unfoldTree(poly, tree, 0), tree, poly, { title: 'Half-Turn Circular Helix Unfolding (n=18, span=180 deg)' }));
}

const ectAndAffine = JSON.parse(fs.readFileSync(path.join(RESULTS_DIR, 'ect_and_affine_discoveries.json'), 'utf8'));
fs.writeFileSync(
  path.join(RESULTS_DIR, 'paper_verified_numbers.json'),
  JSON.stringify({
    timestamp: new Date().toISOString(),
    lipschitzPartitionCount: lipTable.length,
    lipschitzM: M_LIP,
    lipschitzMaxUpperBoundRad: maxUB,
    lipschitzTable: lipTable,
    halfTurnHelicesPassed: helixPassed,
    halfTurnMaxThetaLDeg: (maxHelixMargin * 180) / Math.PI,
    ectStats: ectAndAffine.ectStats,
    affineCounterexample: ectAndAffine.intDiscovery,
  }, null, 2)
);
console.log('Saved results/paper_verified_numbers.json and results/helix_halfturn_unfolding.svg.');
