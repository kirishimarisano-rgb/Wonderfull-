import fs from 'node:fs';
import path from 'node:path';
import { convexHull3D, validatePolyhedron, vec3 } from './convex_hull_3d.mjs';
import { unfoldTree, computeAABB, renderNetSVG } from './unfold.mjs';
import {
  mulberry32,
  twistedStackedAntiprism,
  flatCappedSpindle,
  needlePolyhedron,
} from './families.mjs';
import {
  randomSpanningTree,
  multiDirSteepestEdge,
  treeLocalSearch,
} from './heuristics.mjs';

const RESULTS_DIR = path.resolve('results');
fs.mkdirSync(RESULTS_DIR, { recursive: true });
const rng = mulberry32(2026113022);

function treeKey(t) {
  return [...t].sort((a, b) => a - b).join(',');
}

function polygonSignedGap(polyA, polyB) {
  let maxGap = -Infinity;
  const polys = [polyA, polyB];
  for (let p = 0; p < 2; p++) {
    const pts = polys[p];
    const m = pts.length;
    for (let i = 0; i < m; i++) {
      const a = pts[i], b = pts[(i + 1) % m];
      const ex = b[0] - a[0], ey = b[1] - a[1];
      const len = Math.hypot(ex, ey);
      if (len === 0) continue;
      const nx = -ey / len, ny = ex / len;
      let minA = Infinity, maxA = -Infinity;
      for (let k = 0; k < polyA.length; k++) {
        const proj = polyA[k][0] * nx + polyA[k][1] * ny;
        if (proj < minA) minA = proj;
        if (proj > maxA) maxA = proj;
      }
      let minB = Infinity, maxB = -Infinity;
      for (let k = 0; k < polyB.length; k++) {
        const proj = polyB[k][0] * nx + polyB[k][1] * ny;
        if (proj < minB) minB = proj;
        if (proj > maxB) maxB = proj;
      }
      const g = Math.max(minA - maxB, minB - maxA);
      if (g > maxGap) maxGap = g;
    }
  }
  return maxGap;
}

function polygonsTouch2D(polyA, polyB, tol = 1e-6) {
  for (let i = 0; i < polyA.length; i++) {
    for (let j = 0; j < polyB.length; j++) {
      if (Math.hypot(polyA[i][0] - polyB[j][0], polyA[i][1] - polyB[j][1]) < tol) return true;
    }
  }
  return false;
}

function evalNetWithClearance(poly, treeEdges, eps = 1e-9) {
  const placed = unfoldTree(poly, treeEdges, 0);
  const F = placed.length;
  const aabbs = placed.map(computeAABB);
  let valid = true;
  let totalPenetration = 0;
  let maxPenetration = 0;
  let minNonTouchGap = Infinity;
  const overlapPairs = [];

  for (let i = 0; i < F; i++) {
    for (let j = i + 1; j < F; j++) {
      const a = aabbs[i], b = aabbs[j];
      const aabbGap = Math.max(a[0] - b[2], b[0] - a[2], a[1] - b[3], b[1] - a[3]);
      if (aabbGap > eps) {
        if (aabbGap < minNonTouchGap && !polygonsTouch2D(placed[i], placed[j])) {
          minNonTouchGap = aabbGap;
        }
        continue;
      }
      const gap = polygonSignedGap(placed[i], placed[j]);
      if (gap < -eps) {
        valid = false;
        const pen = -gap;
        totalPenetration += pen;
        if (pen > maxPenetration) maxPenetration = pen;
        overlapPairs.push([i, j, pen]);
      } else if (!polygonsTouch2D(placed[i], placed[j])) {
        if (gap < minNonTouchGap) minNonTouchGap = gap;
      }
    }
  }
  return { valid, placed, totalPenetration, maxPenetration, minNonTouchGap, overlapPairs };
}

function getOneFlipNeighbors(poly, treeEdges) {
  const { F, E, edges, dualAdj } = poly;
  const inTree = new Uint8Array(E);
  for (const e of treeEdges) inTree[e] = 1;
  const neighbors = [];
  for (let addE = 0; addE < E; addE++) {
    if (inTree[addE]) continue;
    const { f1, f2 } = edges[addE];
    const parentFace = new Int32Array(F).fill(-1);
    const parentEdge = new Int32Array(F).fill(-1);
    parentFace[f1] = f1;
    const q = [f1];
    let head = 0, found = false;
    while (head < q.length && !found) {
      const u = q[head++];
      for (const { to, edgeIdx } of dualAdj[u]) {
        if (inTree[edgeIdx] && parentFace[to] === -1) {
          parentFace[to] = u;
          parentEdge[to] = edgeIdx;
          if (to === f2) { found = true; break; }
          q.push(to);
        }
      }
    }
    let cur = f2;
    while (cur !== f1) {
      const remE = parentEdge[cur];
      const nextT = treeEdges.filter((e) => e !== remE);
      nextT.push(addE);
      nextT.sort((a, b) => a - b);
      neighbors.push(nextT);
      cur = parentFace[cur];
    }
  }
  return neighbors;
}

// ============================================================================
// New Geometric Gadget Generators
// ============================================================================
function tetrapodHull(ringN = 4, ringRadius = 0.25, lobeDist = 4.0, twist = 0.4, seed = 1) {
  const r = mulberry32(seed);
  const dirs = [
    vec3.normalize([1, 1, 1]),
    vec3.normalize([1, -1, -1]),
    vec3.normalize([-1, 1, -1]),
    vec3.normalize([-1, -1, 1]),
  ];
  const pts = [];
  for (let k = 0; k < 4; k++) {
    const d = dirs[k];
    const up = Math.abs(d[2]) < 0.9 ? [0, 0, 1] : [1, 0, 0];
    const u = vec3.normalize(vec3.cross(d, up));
    const v = vec3.cross(d, u);
    const center = vec3.scale(d, lobeDist);
    for (let i = 0; i < ringN; i++) {
      const a = (2 * Math.PI * i) / ringN + k * twist + (r() - 0.5) * 0.05;
      const rad = ringRadius * (0.9 + 0.2 * r());
      const p = vec3.add(center, vec3.add(vec3.scale(u, rad * Math.cos(a)), vec3.scale(v, rad * Math.sin(a))));
      pts.push(p);
    }
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

function hexapodHull(ringN = 3, ringRadius = 0.25, lobeDist = 4.0, twist = 0.4, seed = 1) {
  const r = mulberry32(seed);
  const dirs = [[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]];
  const pts = [];
  for (let k = 0; k < 6; k++) {
    const d = dirs[k];
    const up = Math.abs(d[2]) < 0.9 ? [0, 0, 1] : [1, 0, 0];
    const u = vec3.normalize(vec3.cross(d, up));
    const v = vec3.cross(d, u);
    const center = vec3.scale(d, lobeDist);
    for (let i = 0; i < ringN; i++) {
      const a = (2 * Math.PI * i) / ringN + k * twist + (r() - 0.5) * 0.05;
      const rad = ringRadius * (0.9 + 0.2 * r());
      pts.push(vec3.add(center, vec3.add(vec3.scale(u, rad * Math.cos(a)), vec3.scale(v, rad * Math.sin(a)))));
    }
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

function taperedHelicalFrustum(k = 5, layers = 4, { height = 6.0, topRadius = 0.3, botRadius = 1.2, twistPerLayer = 0.9, bulge = 0.15 } = {}) {
  const pts = [];
  for (let l = 0; l < layers; l++) {
    const t = layers === 1 ? 0.5 : l / (layers - 1);
    const z = (t - 0.5) * height;
    const r = botRadius * (1 - t) + topRadius * t + bulge * Math.sin(Math.PI * t);
    const phase = l * twistPerLayer;
    for (let i = 0; i < k; i++) {
      const a = (2 * Math.PI * i) / k + phase;
      pts.push([r * Math.cos(a), r * Math.sin(a), z]);
    }
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

// ============================================================================
// TRACK 1: All-Roots Discrete Star Unfolding Counterexample (validRoots === 0)
// ============================================================================
console.log('=== TRACK 1: All-Roots Discrete Star Counterexample Hunt ===');
function discreteStarTree(poly, rootV) {
  const { V, E, primalAdj } = poly;
  const dist = new Float64Array(V).fill(Infinity);
  const parentEdge = new Int32Array(V).fill(-1);
  const visited = new Uint8Array(V);
  dist[rootV] = 0;
  for (let iter = 0; iter < V; iter++) {
    let u = -1;
    for (let v = 0; v < V; v++) if (!visited[v] && (u === -1 || dist[v] < dist[u])) u = v;
    if (u === -1 || dist[u] === Infinity) break;
    visited[u] = 1;
    for (const { to, edgeIdx } of primalAdj[u]) {
      const nd = dist[u] + poly.edges[edgeIdx].length;
      if (nd < dist[to]) { dist[to] = nd; parentEdge[to] = edgeIdx; }
    }
  }
  const inCut = new Uint8Array(E);
  for (let v = 0; v < V; v++) if (parentEdge[v] >= 0) inCut[parentEdge[v]] = 1;
  const dualTree = [];
  for (let e = 0; e < E; e++) if (!inCut[e]) dualTree.push(e);
  return dualTree.length === poly.F - 1 ? dualTree : null;
}

function scoreDiscreteStar(poly) {
  let validRoots = 0, validGapSum = 0, minMaxPen = Infinity;
  for (let v = 0; v < poly.V; v++) {
    const t = discreteStarTree(poly, v);
    if (!t) continue;
    const ev = evalNetWithClearance(poly, t);
    if (ev.valid) {
      validRoots++;
      validGapSum += Math.min(1.0, ev.minNonTouchGap);
    } else if (ev.maxPenetration < minMaxPen) {
      minMaxPen = ev.maxPenetration;
    }
  }
  return { validRoots, phi: validRoots + 0.25 * (validGapSum / Math.max(1, validRoots)), minMaxPen };
}

const pool1 = [];
for (let i = 0; i < 20; i++) {
  try { pool1.push(tetrapodHull(3 + (i % 2), 0.2 + (i % 4) * 0.1, 3.0 + (i % 5), 0.3 + i * 0.1, 100 + i)); } catch {}
  try { pool1.push(hexapodHull(3, 0.2 + (i % 3) * 0.1, 3.5 + (i % 4), 0.4 + i * 0.1, 200 + i)); } catch {}
  try { pool1.push(taperedHelicalFrustum(4 + (i % 3), 4 + (i % 2), { height: 5 + i * 0.4, twistPerLayer: 0.65 + (i % 5) * 0.15 })); } catch {}
  try { pool1.push(needlePolyhedron(16 + (i % 8), 20 + i * 1.5, 300 + i)); } catch {}
}

const scored1 = [];
for (const poly of pool1) {
  if (!validatePolyhedron(poly).ok) continue;
  const s = scoreDiscreteStar(poly);
  scored1.push({ poly, s });
  if (s.validRoots === 0 && s.minMaxPen >= 1e-3) break;
}
scored1.sort((a, b) => a.s.phi - b.s.phi);
let starCounter = scored1.find((x) => x.s.validRoots === 0 && x.s.minMaxPen >= 1e-3) || null;
let minRootsFound = scored1[0]?.s.validRoots ?? Infinity;

if (!starCounter) {
  for (let idx = 0; idx < Math.min(6, scored1.length); idx++) {
    let currPoly = scored1[idx].poly;
    let currScore = scored1[idx].s;
    for (let step = 0; step < 200; step++) {
      if (currScore.validRoots === 0 && currScore.minMaxPen >= 1e-3) break;
      const sigma = 0.15 * Math.pow(0.05, step / 200);
      const nextPts = currPoly.vertices.map((p) => [...p]);
      const vIdx = Math.floor(rng() * nextPts.length);
      nextPts[vIdx][0] += (rng() * 2 - 1) * sigma;
      nextPts[vIdx][1] += (rng() * 2 - 1) * sigma;
      nextPts[vIdx][2] += (rng() * 2 - 1) * sigma;
      let candPoly;
      try { candPoly = convexHull3D(nextPts, { mergeCoplanar: true }); } catch { continue; }
      if (!validatePolyhedron(candPoly).ok) continue;
      const nextScore = scoreDiscreteStar(candPoly);
      if (nextScore.phi < currScore.phi || (nextScore.validRoots === 0 && nextScore.minMaxPen > currScore.minMaxPen)) {
        currPoly = candPoly;
        currScore = nextScore;
        if (currScore.validRoots < minRootsFound) minRootsFound = currScore.validRoots;
      }
    }
    if (currScore.validRoots === 0 && currScore.minMaxPen >= 1e-3) {
      starCounter = { poly: currPoly, s: currScore };
      break;
    }
  }
}
console.log(`Track 1 result: minRootsFound=${minRootsFound}, starCounter=${!!starCounter}`);

// ============================================================================
// TRACK 2: Disconnected R_1(P) (Closed Island of Size c in [1, 60])
// ============================================================================
console.log('\n=== TRACK 2: Disconnected R_1(P) Island Hunt ===');
function findClosedIsland(poly, startTree, maxComponentSize = 60, eps = 1e-9) {
  const visited = new Map();
  visited.set(treeKey(startTree), startTree);
  const q = [startTree];
  let head = 0;
  let boundaryMinPen = Infinity;

  while (head < q.length) {
    const curr = q[head++];
    const nbrs = getOneFlipNeighbors(poly, curr);
    for (const nt of nbrs) {
      const k = treeKey(nt);
      if (visited.has(k)) continue;
      const ev = evalNetWithClearance(poly, nt, eps);
      if (ev.valid) {
        visited.set(k, nt);
        q.push(nt);
        if (visited.size > maxComponentSize) return { closed: false };
      } else if (ev.maxPenetration < boundaryMinPen) {
        boundaryMinPen = ev.maxPenetration;
      }
    }
  }
  return { closed: true, size: visited.size, trees: [...visited.values()], boundaryMinPen };
}

function greedyLongPathTree(poly, r) {
  const { F, dualAdj } = poly;
  const vis = new Uint8Array(F);
  let curr = Math.floor(r() * F);
  vis[curr] = 1;
  const tree = [];
  const stack = [curr];
  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    const nbrs = dualAdj[u].filter((x) => !vis[x.to]);
    if (nbrs.length === 0) { stack.pop(); continue; }
    // Prefer neighbor with fewest unvisited neighbors (Warnsdorff-like)
    nbrs.sort((a, b) => {
      const da = dualAdj[a.to].filter((x) => !vis[x.to]).length;
      const db = dualAdj[b.to].filter((x) => !vis[x.to]).length;
      return da - db;
    });
    const pick = nbrs[0];
    vis[pick.to] = 1;
    tree.push(pick.edgeIdx);
    stack.push(pick.to);
  }
  return tree.sort((a, b) => a - b);
}

let islandDiscovery = null;
let minDegTrack2 = Infinity;

const pool2 = [
  ...Array.from({ length: 15 }, (_, i) => taperedHelicalFrustum(4 + (i % 3), 3 + (i % 2), { height: 4 + i * 0.5, twistPerLayer: 0.7 + i * 0.08 })),
  ...Array.from({ length: 15 }, (_, i) => twistedStackedAntiprism(4 + (i % 3), 3, { height: 4 + i * 0.5, twistPerLayer: 0.6 + i * 0.08 })),
  ...Array.from({ length: 15 }, (_, i) => needlePolyhedron(9 + (i % 6), 14 + i * 2, 1200 + i)),
];

for (const poly of pool2) {
  if (!validatePolyhedron(poly).ok) continue;
  const cands = [greedyLongPathTree(poly, rng)];
  for (let i = 0; i < 10; i++) cands.push(randomSpanningTree(poly, rng));
  const ls = treeLocalSearch(poly, { maxSteps: 600, restarts: 2, rng });
  if (ls?.valid) cands.push(ls.treeEdges);

  for (const t of cands) {
    if (!t || t.length !== poly.F - 1) continue;
    const ev = evalNetWithClearance(poly, t);
    if (!ev.valid) continue;
    const nbrs = getOneFlipNeighbors(poly, t);
    let deg = 0;
    for (const nt of nbrs) if (evalNetWithClearance(poly, nt).valid) deg++;
    if (deg < minDegTrack2) minDegTrack2 = deg;
    if (deg <= 6) {
      const isl = findClosedIsland(poly, t, 60);
      if (isl.closed) {
        const outside = multiDirSteepestEdge(poly, 60)?.treeEdges;
        const inSet = new Set(isl.trees.map(treeKey));
        if (outside && !inSet.has(treeKey(outside))) {
          islandDiscovery = { poly, isl, outside };
          break;
        }
      }
    }
  }
  if (islandDiscovery) break;
}
console.log(`Track 2 result: minDegTrack2=${minDegTrack2}, islandDiscovery=${!!islandDiscovery}`);

// ============================================================================
// TRACK 3: Integerization & Export
// ============================================================================
const discoveries = { timestamp: new Date().toISOString(), items: [] };

if (starCounter) {
  for (const S of [100, 1000, 10000]) {
    const intPts = starCounter.poly.vertices.map((p) => p.map((x) => Math.round(x * S)));
    let intPoly;
    try { intPoly = convexHull3D(intPts, { mergeCoplanar: true }); } catch { continue; }
    if (!validatePolyhedron(intPoly).ok) continue;
    const sc = scoreDiscreteStar(intPoly);
    if (sc.validRoots === 0 && sc.minMaxPen >= 1e-4) {
      const validNet = multiDirSteepestEdge(intPoly, 60)?.treeEdges || treeLocalSearch(intPoly, { maxSteps: 1000, restarts: 3, rng })?.treeEdges;
      discoveries.items.push({
        type: 'ALL_ROOTS_DISCRETE_STAR_COUNTEREXAMPLE',
        scale: S,
        V: intPoly.V,
        E: intPoly.E,
        F: intPoly.F,
        vertices: intPoly.vertices,
        faces: intPoly.faces,
        edges: intPoly.edges.map((e) => [e.u, e.v, e.f1, e.f2]),
        minMaxPenetration: sc.minMaxPen,
        validWitnessTree: validNet,
      });
      const ev0 = evalNetWithClearance(intPoly, discreteStarTree(intPoly, 0));
      fs.writeFileSync(
        path.join(RESULTS_DIR, 'discovery_discrete_star_all_fail.svg'),
        renderNetSVG(ev0.placed, discreteStarTree(intPoly, 0), intPoly, { overlapPairs: ev0.overlapPairs, title: `Discrete Star All-Roots Counterexample (V=${intPoly.V})` })
      );
      console.log(`Integerized ALL_ROOTS_DISCRETE_STAR_COUNTEREXAMPLE at S=${S}: V=${intPoly.V}, F=${intPoly.F}`);
      break;
    }
  }
}

if (islandDiscovery) {
  const S = 1000;
  const intPts = islandDiscovery.poly.vertices.map((p) => p.map((x) => Math.round(x * S)));
  const intPoly = convexHull3D(intPts, { mergeCoplanar: true });
  if (validatePolyhedron(intPoly).ok) {
    discoveries.items.push({
      type: 'DISCONNECTED_R1_ISLAND',
      scale: S,
      V: intPoly.V,
      E: intPoly.E,
      F: intPoly.F,
      vertices: intPoly.vertices,
      faces: intPoly.faces,
      edges: intPoly.edges.map((e) => [e.u, e.v, e.f1, e.f2]),
      islandSize: islandDiscovery.isl.size,
      islandTrees: islandDiscovery.isl.trees,
      outsideWitnessTree: islandDiscovery.outside,
    });
    console.log(`Integerized DISCONNECTED_R1_ISLAND at S=${S}: V=${intPoly.V}, size=${islandDiscovery.isl.size}`);
  }
}

fs.writeFileSync(path.join(RESULTS_DIR, 'discoveries.json'), JSON.stringify(discoveries, null, 2));
console.log(`\nSaved ${discoveries.items.length} discoveries to results/discoveries.json`);
