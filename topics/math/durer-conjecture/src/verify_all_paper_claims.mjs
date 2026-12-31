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
  const Q12 = u([1, 0.5 - 0.25 * c, 0.75 * c * c]);
  const V2 = u([0, 1, 2 + c]);
  return ang(U0, Q01) + ang(Q01, Q12) + ang(Q12, V2) + ang(V2, [0, 0, 1]);
}

// Prove the speed bounds ||d/dc w/|w||| = |w x w'| / |w|^2 <= p/q on c in [0, 2] in exact integer
// arithmetic. With c = 2e every (rescaled) vertex W(e) has integer polynomial coordinates, and the
// bound is q^2 |W x W_e|^2 <= 4 p^2 |W|^4 on e in [0, 1]. A polynomial whose Bernstein coefficients
// on an interval are all >= 0 is >= 0 there, so nonnegative coefficients are a complete proof.
const pAdd = (a, b) => Array.from({ length: Math.max(a.length, b.length) }, (_, i) => (a[i] ?? 0n) + (b[i] ?? 0n));
const pMul = (a, b) => {
  const r = Array(a.length + b.length - 1).fill(0n);
  a.forEach((x, i) => b.forEach((y, j) => { r[i + j] += x * y; }));
  return r;
};
const pScale = (a, k) => a.map((x) => x * k);
const pSub = (a, b) => pAdd(a, pScale(b, -1n));
const pDiff = (a) => (a.length === 1 ? [0n] : a.slice(1).map((x, i) => x * BigInt(i + 1)));
const binom = (n, k) => { let r = 1n; for (let i = 1; i <= k; i++) r = (r * BigInt(n - i + 1)) / BigInt(i); return r; };
// Is P >= 0 on [k/N, (k+1)/N]? Substitute e = (k + t)/N, clear denominators, test Bernstein coefficients.
function bernsteinNonneg(P, k, N) {
  const n = P.length - 1;
  let Q = [0n], pow = [1n];
  for (let i = 0; i <= n; i++) {
    Q = pAdd(Q, pScale(pow, P[i] * BigInt(N) ** BigInt(n - i)));
    pow = pMul(pow, [BigInt(k), 1n]);
  }
  const lcm = Array.from({ length: n + 1 }, (_, i) => binom(n, i)).reduce((x, y) => x * y, 1n);
  for (let j = 0; j <= n; j++) {
    let coef = 0n; // lcm * sum_{i<=j} C(j,i)/C(n,i) q_i
    for (let i = 0; i <= j; i++) coef += (binom(j, i) * lcm * Q[i]) / binom(n, i);
    if (coef < 0n) return false;
  }
  return true;
}
function speedBoundProved(W, p, q, N = 32) {
  const D = W.map(pDiff);
  const cr = [
    pSub(pMul(W[1], D[2]), pMul(W[2], D[1])),
    pSub(pMul(W[2], D[0]), pMul(W[0], D[2])),
    pSub(pMul(W[0], D[1]), pMul(W[1], D[0])),
  ];
  const sq = (v) => v.map((x) => pMul(x, x)).reduce(pAdd);
  const n2 = sq(W);
  const P = pSub(pScale(pMul(n2, n2), 4n * p * p), pScale(sq(cr), q * q));
  return Array.from({ length: N }, (_, k) => k).every((k) => bernsteinNonneg(P, k, N));
}
const SPEED = {
  U0: { W: [[1n], [0n, -4n], [0n, 0n, 12n]], p: 213n, q: 100n },
  Q01: { W: [[2n], [0n, -5n], [0n, 0n, 6n]], p: 125n, q: 100n },
  Q12: { W: [[2n], [1n, -1n], [0n, 0n, 6n]], p: 102n, q: 100n },
  V2: { W: [[0n], [1n], [2n, 2n]], p: 20n, q: 100n },
};
for (const [name, { W, p, q }] of Object.entries(SPEED)) {
  assert.ok(speedBoundProved(W, p, q), `Speed bound for ${name} not proved`);
}
assert.ok(!speedBoundProved(SPEED.Q12.W, 80n, 100n), 'the old bound 0.80 must fail for the corrected Q12');

// U0 is an endpoint of one side of the chain; Q01, Q12, V2 of two; the pole C is fixed.
const M_LIP = 2.13 + 2 * 1.25 + 2 * 1.02 + 2 * 0.2; // = 7.07
const cuts = [
  0, 0.18, 0.30, 0.38, 0.44, 0.49, 0.53, 0.57, 0.61, 0.65, 0.69, 0.73, 0.78, 0.84, 0.91,
  1.01, 1.15, 1.34, 1.61, 1.80, 2.0
];
const ceil3 = (x) => Math.ceil(x * 1000 - 1e-9) / 1000;
const lipTable = [];
let maxUB = 0;
for (let k = 0; k < cuts.length - 1; k++) {
  const a = cuts[k], b = cuts[k + 1];
  const m = 0.5 * (a + b);
  const h = 0.5 * (b - a);
  const bm = ceil3(Bval(m)); // rounded up, exactly as printed in the paper
  const ub = bm + M_LIP * h;
  assert.ok(ub < 3.1301 && ub < Math.PI, `Interval [${a}, ${b}] failed: ub=${ub}`);
  if (ub > maxUB) maxUB = ub;
  lipTable.push({
    a, b, m: +m.toFixed(4), h: +h.toFixed(4),
    Bm: bm, ub: ceil3(ub),
  });
}
console.log(`   CERTIFIED: ${lipTable.length}-interval Lipschitz proof (M=${M_LIP.toFixed(2)}, speed bounds exact) max UB = ${maxUB.toFixed(4)} rad (${((maxUB * 180) / Math.PI).toFixed(2)} deg) < pi.`);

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
    lipschitzM: +M_LIP.toFixed(2),
    lipschitzMaxUpperBoundRad: maxUB,
    lipschitzTable: lipTable,
    halfTurnHelicesPassed: helixPassed,
    halfTurnMaxThetaLDeg: (maxHelixMargin * 180) / Math.PI,
    ectStats: ectAndAffine.ectStats,
    affineCounterexample: ectAndAffine.intDiscovery,
  }, null, 2)
);
console.log('Saved results/paper_verified_numbers.json and results/helix_halfturn_unfolding.svg.');
