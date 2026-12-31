import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import { buildPolyhedronFromFaces, validatePolyhedron, vec3 } from './convex_hull_3d.mjs';
import { unfoldTree, checkUnfolding } from './unfold.mjs';
import { mulberry32 } from './families.mjs';

const RESULTS_DIR = path.resolve('results');
fs.mkdirSync(RESULTS_DIR, { recursive: true });

// ============================================================================
// PART A: Outward-Rounded Interval Arithmetic Certificate for Regime 3 (c in [0, 2])
// ============================================================================
const EPS_ULP = 1e-13;
const dn = (x) => (x === 0 ? 0 : x > 0 ? x * (1 - EPS_ULP) : x * (1 + EPS_ULP));
const up = (x) => (x === 0 ? 0 : x > 0 ? x * (1 + EPS_ULP) : x * (1 - EPS_ULP));

const iv = (lo, hi) => [lo, hi];
const ivAdd = ([a, b], [c, d]) => [dn(a + c), up(b + d)];
const ivSub = ([a, b], [c, d]) => [dn(a - d), up(b - c)];
const ivMul = ([a, b], [c, d]) => {
  const p = [a * c, a * d, b * c, b * d];
  return [dn(Math.min(...p)), up(Math.max(...p))];
};
const ivSq = ([a, b]) => {
  if (a <= 0 && b >= 0) return [0, up(Math.max(a * a, b * b))];
  const p1 = a * a, p2 = b * b;
  return [dn(Math.min(p1, p2)), up(Math.max(p1, p2))];
};
const ivSqrt = ([a, b]) => [dn(Math.sqrt(Math.max(0, a))), up(Math.sqrt(Math.max(0, b)))];
const ivDiv = ([a, b], [c, d]) => {
  if (c <= 0 && d >= 0) throw new Error('Interval division by zero');
  return ivMul([a, b], [dn(1 / d), up(1 / c)]);
};

function ivUnitVec(vx, vy, vz) {
  const n2 = ivAdd(ivAdd(ivSq(vx), ivSq(vy)), ivSq(vz));
  const n = ivSqrt(n2);
  return [ivDiv(vx, n), ivDiv(vy, n), ivDiv(vz, n)];
}

function ivAcosUpper(u, v) {
  const d = ivAdd(ivAdd(ivMul(u[0], v[0]), ivMul(u[1], v[1])), ivMul(u[2], v[2]));
  const loCos = Math.max(-1, Math.min(1, d[0]));
  return up(Math.acos(loCos));
}

// The upper bound B(c) is only valid if the chain U0-Q01-Q12-V2 really is made of tangent lines of
// z(y) = y^2 + cy + c^2 at y = -2c, -c/2, 1 (then z(y) - tangent(y) = (y - a)^2 >= 0, so the chain
// encloses the curve). Every identity below is a polynomial of degree <= 2 in c, and dyadic c make
// the double arithmetic exact, so equality at 17 values of c proves it for all c.
function assertTangentChain() {
  for (let k = 0; k <= 16; k++) {
    const c = k / 8;
    const z = (y) => y * y + c * y + c * c;
    const tangent = (a, y) => z(a) + (2 * a + c) * (y - a);
    const [a0, a1, a2] = [-2 * c, -c / 2, 1];
    const U0 = [-2 * c, 3 * c * c], Q01 = [-1.25 * c, 0.75 * c * c], Q12 = [0.5 - 0.25 * c, 0.75 * c * c];
    assert.equal(U0[1], z(a0), 'U0 is not on the curve');
    assert.equal(tangent(a0, Q01[0]), Q01[1], 'Q01 is not on the tangent at a0');
    assert.equal(tangent(a1, Q01[0]), Q01[1], 'Q01 is not on the tangent at a1');
    assert.equal(tangent(a1, Q12[0]), Q12[1], 'Q12 is not on the tangent at a1');
    assert.equal(tangent(a2, Q12[0]), Q12[1], 'Q12 is not on the tangent at a2');
    assert.equal(2 * a2 + c, 2 + c, 'V2 is not the direction of the tangent at a2');
  }
}
assertTangentChain();

console.log('=== PART A: Outward-Rounded Interval Arithmetic Certificate (c in [0, 2]) ===');
const N_IV = 1000;
let maxUpperB = 0;
let worstInterval = null;

for (let k = 0; k < N_IV; k++) {
  const c = iv((2 * k) / N_IV, (2 * (k + 1)) / N_IV);
  const c2 = ivSq(c);

  // U0 = (1, -2c, 3c^2)
  const U0 = ivUnitVec([1, 1], ivMul([-2, -2], c), ivMul([3, 3], c2));
  // Q01 = (1, -1.25c, 0.75c^2)
  const Q01 = ivUnitVec([1, 1], ivMul([-1.25, -1.25], c), ivMul([0.75, 0.75], c2));
  // Q12 = (1, 0.5 - 0.25c, 0.75c^2): the tangent at a1 = -c/2 is horizontal (vertex of the
  // parabola), so Q12 sits at the same height 0.75c^2 as Q01. See assertTangentChain below.
  const Q12 = ivUnitVec([1, 1], ivSub([0.5, 0.5], ivMul([0.25, 0.25], c)), ivMul([0.75, 0.75], c2));
  // V2 = (0, 1, 2 + c)
  const V2 = ivUnitVec([0, 0], [1, 1], ivAdd([2, 2], c));
  const C = [[0, 0], [0, 0], [1, 1]];

  const upperB = up(ivAcosUpper(U0, Q01) + ivAcosUpper(Q01, Q12) + ivAcosUpper(Q12, V2) + ivAcosUpper(V2, C));
  assert.ok(upperB < Math.PI, `Interval ${k} [${c[0]}, ${c[1]}] failed: upperB=${upperB}`);
  if (upperB > maxUpperB) {
    maxUpperB = upperB;
    worstInterval = c;
  }
}
console.log(`   CERTIFIED: All ${N_IV}/${N_IV} subintervals in [0, 2] strictly < pi.`);
console.log(`   Rigorous upper bound max B(c) = ${maxUpperB.toFixed(6)} rad (${((maxUpperB * 180) / Math.PI).toFixed(4)} deg) at c in [${worstInterval[0]}, ${worstInterval[1]}]`);

// ============================================================================
// PART B: Symbolic Bound for Regime 2 (c >= 2) & Numerical Estimate of sup Theta
// ============================================================================
console.log('\n=== PART B: Regime 2 (c >= 2) & Numerical Estimate of sup Theta ===');
const c2Val = 2.0;
const tanPhiMin = (3 * c2Val * c2Val) / Math.sqrt(16 + 9 * c2Val * c2Val);
const phiMin = Math.atan(tanPhiMin);
const regime2Bound = Math.PI - 2 * phiMin + Math.PI * Math.cos(phiMin);
assert.ok(regime2Bound < Math.PI, `Regime 2 bound failed at c=2: ${regime2Bound}`);
console.log(`   Regime 2 (c >= 2) symbolic bound at c=2: ${regime2Bound.toFixed(6)} rad (${((regime2Bound * 180) / Math.PI).toFixed(4)} deg) < 180 deg`);

function arcLenBeta(t1, beta = 1.0) {
  const N = 12000;
  let sum = 0;
  const u = (s) => {
    const x = 1, y = beta * (s + t1), z = s * s + s * t1 + t1 * t1;
    const l = Math.hypot(x, y, z);
    return [x / l, y / l, z / l];
  };
  let prev = u(t1);
  for (let i = 1; i <= N; i++) {
    const phi = (i / N) * (Math.PI / 2 - 1e-7);
    const s = t1 + Math.tan(phi);
    const cur = u(s);
    const dot = Math.max(-1, Math.min(1, prev[0] * cur[0] + prev[1] * cur[1] + prev[2] * cur[2]));
    sum += Math.acos(dot);
    prev = cur;
  }
  return sum;
}

let thetaMax = 0, t1Star = 0;
for (let t = -1.0; t <= 0.0; t += 0.02) {
  const L = arcLenBeta(t, 1.0);
  if (L > thetaMax) { thetaMax = L; t1Star = t; }
}
console.log(`   Numerical estimate (grid search, not a proof) sup Theta = ${thetaMax.toFixed(6)} rad (${((thetaMax * 180) / Math.PI).toFixed(4)} deg) at t1* ≈ ${t1Star.toFixed(3)}`);

// ============================================================================
// PART C: Metric Phase Transition on Generalized Moment Curve (t, beta*t^2, t^3)
// ============================================================================
console.log('\n=== PART C: Metric Phase Transition (t, beta*t^2, t^3) ===');
let loB = 1.0, hiB = 3.0;
for (let it = 0; it < 20; it++) {
  const mid = 0.5 * (loB + hiB);
  let maxL = 0;
  for (let t = -1.2; t <= 0.0; t += 0.08) {
    const L = arcLenBeta(t, mid);
    if (L > maxL) maxL = L;
  }
  if (maxL < Math.PI) loB = mid;
  else hiB = mid;
}
const betaStar = 0.5 * (loB + hiB);
console.log(`   Numerical threshold beta* ≈ ${betaStar.toFixed(4)} (for beta > beta*, sup Theta_L > 180 deg!)`);

// Helper to build exact Gale cyclic polytope
function buildGaleCyclic(ts, beta = 1.0) {
  const n = ts.length;
  const pts = ts.map((t) => [t, beta * t * t, t * t * t]);
  const rawFaces = [];
  // Fan L: (0, i, i+1) for i = 1..n-2
  for (let i = 1; i <= n - 2; i++) rawFaces.push([0, i, i + 1]);
  // Fan U: (i, i+1, n-1) for i = 0..n-3
  for (let i = 0; i <= n - 3; i++) rawFaces.push([i, i + 1, n - 1]);

  // Orient faces consistently outward using centroid
  const centroid = [0, 0, 0];
  for (const p of pts) { centroid[0] += p[0]; centroid[1] += p[1]; centroid[2] += p[2]; }
  centroid[0] /= n; centroid[1] /= n; centroid[2] /= n;

  const oriented = rawFaces.map(([a, b, c]) => {
    const nrm = vec3.cross(vec3.sub(pts[b], pts[a]), vec3.sub(pts[c], pts[a]));
    if (vec3.dot(nrm, vec3.sub(centroid, pts[a])) > 0) return [a, c, b];
    return [a, b, c];
  });

  const poly = buildPolyhedronFromFaces(pts, oriented);
  // Map original vertex indices (0..n-1) to compacted poly.vertices indices
  const origToComp = new Int32Array(n);
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < poly.V; j++) {
      if (poly.vertices[j][0] === pts[i][0] && poly.vertices[j][1] === pts[i][1] && poly.vertices[j][2] === pts[i][2]) {
        origToComp[i] = j;
        break;
      }
    }
  }
  const cutSet = new Set();
  for (let i = 0; i < n - 1; i++) {
    const a = origToComp[i], b = origToComp[i + 1];
    cutSet.add(`${Math.min(a, b)},${Math.max(a, b)}`);
  }
  const dualTree = [];
  for (let eIdx = 0; eIdx < poly.E; eIdx++) {
    const e = poly.edges[eIdx];
    const k = `${Math.min(e.u, e.v)},${Math.max(e.u, e.v)}`;
    if (!cutSet.has(k)) dualTree.push(eIdx);
  }
  return { poly, dualTree };
}

// ============================================================================
// PART D: Direct Geometric Verification on 2,000 Extreme 3D Cyclic Polytopes
// ============================================================================
console.log('\n=== PART D: Direct Verification on 2,000 Extreme 3D Cyclic Polytopes ===');
const rng = mulberry32(2026113055);
let verifiedCount = 0;
let maxObservedTheta = 0;

for (let i = 0; i < 2000; i++) {
  const n = 4 + (i % 37);
  let ts;
  if (i % 5 === 0) {
    // Clustered around extremal t1* = -0.51
    ts = [-0.51, ...Array.from({ length: n - 1 }, () => -0.5 + rng() * 6.0)].sort((a, b) => a - b);
  } else if (i % 5 === 1) {
    // Wide span [-50, 50]
    ts = Array.from({ length: n }, () => (rng() * 2 - 1) * 50).sort((a, b) => a - b);
  } else if (i % 5 === 2) {
    // Tiny span [-0.05, 0.05]
    ts = Array.from({ length: n }, () => (rng() * 2 - 1) * 0.05).sort((a, b) => a - b);
  } else if (i % 5 === 3) {
    // Uniform
    ts = Array.from({ length: n }, (_, k) => -3 + (6 * k) / (n - 1));
  } else {
    // Random sorted
    ts = Array.from({ length: n }, () => (rng() * 2 - 1) * 10).sort((a, b) => a - b);
  }
  // Ensure strictly increasing
  for (let k = 1; k < n; k++) if (ts[k] <= ts[k - 1] + 1e-6) ts[k] = ts[k - 1] + 1e-4;

  const { poly, dualTree } = buildGaleCyclic(ts, 1.0);
  assert.equal(dualTree.length, poly.F - 1);
  if (i < 200) {
    const val = validatePolyhedron(poly);
    assert.ok(val.ok, `Polytope ${i} failed validatePolyhedron: ${val.reason}`);
  }

  const placed = unfoldTree(poly, dualTree, 0);
  const res = checkUnfolding(placed, 1e-9);
  assert.ok(res.valid, `Cyclic polytope ${i} (n=${n}) overlapped!`);
  verifiedCount++;
}
console.log(`   VERIFIED: ${verifiedCount}/2000 extreme 3D cyclic polytopes strictly non-overlapping!`);

// Save SVG visualizations
function renderTwoFanSVG(ts, title) {
  const { poly, dualTree } = buildGaleCyclic(ts, 1.0);
  const placed = unfoldTree(poly, dualTree, 0);
  const n = ts.length;
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
  for (const pf of placed) {
    for (const [x, y] of pf) {
      if (x < minX) minX = x; if (y < minY) minY = y;
      if (x > maxX) maxX = x; if (y > maxY) maxY = y;
    }
  }
  const w = maxX - minX || 1, h = maxY - minY || 1;
  const pad = Math.max(w, h) * 0.08;
  const vx = minX - pad, vy = minY - pad, vw = w + 2 * pad, vh = h + 2 * pad;
  const sw = Math.max(vw, vh) * 0.0025;
  const lines = [
    `<svg xmlns="http://www.w3.org/2000/svg" viewBox="${vx.toFixed(4)} ${vy.toFixed(4)} ${vw.toFixed(4)} ${vh.toFixed(4)}" width="1000" height="700" style="background:#0f172a">`,
    `<title>${title}</title>`,
  ];
  for (let f = 0; f < placed.length; f++) {
    const pts = placed[f].map(([x, y]) => `${x.toFixed(5)},${y.toFixed(5)}`).join(' ');
    const isFanL = f < n - 2;
    const fill = isFanL ? 'rgba(56, 189, 248, 0.28)' : 'rgba(251, 191, 36, 0.28)';
    const stroke = isFanL ? '#38bdf8' : '#fbbf24';
    lines.push(`<polygon points="${pts}" fill="${fill}" stroke="${stroke}" stroke-width="${sw.toFixed(5)}" stroke-linejoin="round"/>`);
  }
  lines.push(`</svg>`);
  return lines.join('\n');
}

fs.writeFileSync(
  path.join(RESULTS_DIR, 'cyclic_unfolding_extremal.svg'),
  renderTwoFanSVG([-0.51, -0.3, -0.1, 0.1, 0.3, 0.6, 0.9, 1.2, 1.6, 2.0, 2.5, 3.0, 3.6, 4.2, 5.0, 6.0], 'Extremal 3D Cyclic Polytope (n=16, t1=-0.51)')
);
fs.writeFileSync(
  path.join(RESULTS_DIR, 'cyclic_unfolding_symmetric.svg'),
  renderTwoFanSVG(Array.from({ length: 20 }, (_, i) => -2.5 + (5 * i) / 19), 'Symmetric 3D Cyclic Polytope (n=20)')
);

const cert = {
  timestamp: new Date().toISOString(),
  regime3_intervalCount: N_IV,
  regime3_maxUpperBoundRad: maxUpperB,
  regime3_maxUpperBoundDeg: (maxUpperB * 180) / Math.PI,
  regime2_boundAtC2Deg: (regime2Bound * 180) / Math.PI,
  numericalSup_thetaRad: thetaMax,
  numericalSup_thetaDeg: (thetaMax * 180) / Math.PI,
  numericalSup_t1Star: t1Star,
  numericalThreshold_betaStar: betaStar,
  directVerificationCount: verifiedCount,
};
fs.writeFileSync(path.join(RESULTS_DIR, 'cyclic_theorem_certificate.json'), JSON.stringify(cert, null, 2));
console.log('Saved results/cyclic_theorem_certificate.json and SVG visualizations.');
