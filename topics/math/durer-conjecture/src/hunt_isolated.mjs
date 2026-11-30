import fs from 'node:fs';
import path from 'node:path';
import { convexHull3D, buildPolyhedronFromFaces, validatePolyhedron, vec3 } from './convex_hull_3d.mjs';
import { unfoldTree, computeAABB, renderNetSVG } from './unfold.mjs';
import {
  mulberry32,
  twistedStackedAntiprism,
  flatCappedSpindle,
  needlePolyhedron,
  randomEllipsoidHull,
} from './families.mjs';
import {
  randomSpanningTree,
  evaluateTree,
  multiDirSteepestEdge,
  flatSpanningTree,
  treeLocalSearch,
} from './heuristics.mjs';

const RESULTS_DIR = path.resolve('results');
fs.mkdirSync(RESULTS_DIR, { recursive: true });
const rng = mulberry32(2026113088);

function treeKey(t) {
  return [...t].sort((a, b) => a - b).join(',');
}

// Positive = separated (gap), Negative = overlapping (-penetration)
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

function flatLensPolyhedron(n = 8, thickness = 0.08, seed = 1) {
  const r = mulberry32(seed);
  const pts = [];
  for (let i = 0; i < n; i++) {
    const a = (2 * Math.PI * i) / n + (r() - 0.5) * 0.15;
    const rad = 0.9 + r() * 0.25;
    pts.push([rad * Math.cos(a), rad * Math.sin(a), (i % 2 === 0 ? 1 : -1) * thickness * (0.5 + r())]);
  }
  pts.push([(r() - 0.5) * 0.2, (r() - 0.5) * 0.2, thickness * 2.2]);
  pts.push([(r() - 0.5) * 0.2, (r() - 0.5) * 0.2, -thickness * 2.2]);
  return convexHull3D(pts, { mergeCoplanar: true });
}

function randomDfsDualTree(poly, r) {
  const { F, dualAdj } = poly;
  const vis = new Uint8Array(F);
  const start = Math.floor(r() * F);
  vis[start] = 1;
  const tree = [];
  const stack = [start];
  while (stack.length > 0) {
    const u = stack[stack.length - 1];
    const nbrs = dualAdj[u].filter((x) => !vis[x.to]);
    if (nbrs.length === 0) { stack.pop(); continue; }
    const pick = nbrs[Math.floor(r() * nbrs.length)];
    vis[pick.to] = 1;
    tree.push(pick.edgeIdx);
    stack.push(pick.to);
  }
  return tree.sort((a, b) => a - b);
}

function scoreR1(poly, treeEdges, eps = 1e-9) {
  const nbrs = getOneFlipNeighbors(poly, treeEdges);
  let deg = 0;
  let validGapSum = 0;
  let minForbiddenPen = Infinity;
  for (const nt of nbrs) {
    const ev = evalNetWithClearance(poly, nt, eps);
    if (ev.valid) {
      deg++;
      validGapSum += Math.min(1.0, ev.minNonTouchGap);
    } else if (ev.maxPenetration < minForbiddenPen) {
      minForbiddenPen = ev.maxPenetration;
    }
  }
  const phi = deg + 0.25 * (validGapSum / Math.max(1, deg));
  return { deg, phi, minForbiddenPen, totalNeighbors: nbrs.length };
}

function findLowestDegreeValidTree(poly, r) {
  const cands = new Map();
  const add = (t) => {
    if (!t || t.length !== poly.F - 1) return;
    const ev = evalNetWithClearance(poly, t);
    if (ev.valid && ev.minNonTouchGap >= 1e-3) cands.set(treeKey(t), t);
  };
  add(multiDirSteepestEdge(poly, 16)?.treeEdges);
  add(flatSpanningTree(poly));
  for (let i = 0; i < 15; i++) add(randomDfsDualTree(poly, r));
  for (let i = 0; i < 15; i++) add(randomSpanningTree(poly, r));
  if (cands.size === 0) add(treeLocalSearch(poly, { maxSteps: 800, restarts: 2, rng: r })?.treeEdges);

  let best = null;
  for (const t of cands.values()) {
    const s = scoreR1(poly, t);
    if (!best || s.phi < best.s.phi) best = { tree: t, s };
  }
  return best;
}

// ============================================================================
// TRACK A: Co-Evolutionary Isolation Hunter
// ============================================================================
console.log('=== TRACK A: Co-Evolutionary Isolation Hunter ===');
const seedsA = [
  ...Array.from({ length: 6 }, (_, i) => needlePolyhedron(8 + (i % 5) * 2, 12 + i * 4, 100 + i)),
  ...Array.from({ length: 6 }, (_, i) => flatLensPolyhedron(6 + (i % 4), 0.06 + i * 0.02, 200 + i)),
  ...Array.from({ length: 4 }, (_, i) => twistedStackedAntiprism(4 + (i % 2), 3, { height: 4 + i * 2, twistPerLayer: 0.55 + i * 0.1 })),
  ...Array.from({ length: 4 }, (_, i) => flatCappedSpindle(5 + (i % 3), { capRadius: 0.15, height: 6 + i * 2, capTilt: 0.4, twist: 0.6 })),
];

let bestIso = null;
let lowestDegOverall = Infinity;

for (let sIdx = 0; sIdx < seedsA.length; sIdx++) {
  let poly = seedsA[sIdx];
  if (!validatePolyhedron(poly).ok) continue;
  const init = findLowestDegreeValidTree(poly, rng);
  if (!init) continue;

  let currPoly = poly;
  let currTree = init.tree;
  let currScore = init.s;

  if (currScore.deg < lowestDegOverall) lowestDegOverall = currScore.deg;

  for (let step = 0; step < 300; step++) {
    if (currScore.deg === 0 && currScore.minForbiddenPen >= 1e-3) break;
    const sigma = 0.12 * Math.pow(0.04, step / 300);
    const nextPts = currPoly.vertices.map((p) => [...p]);
    const numMut = rng() < 0.6 ? 1 : 2;
    for (let m = 0; m < numMut; m++) {
      const vIdx = Math.floor(rng() * nextPts.length);
      nextPts[vIdx][0] += (rng() * 2 - 1) * sigma;
      nextPts[vIdx][1] += (rng() * 2 - 1) * sigma;
      nextPts[vIdx][2] += (rng() * 2 - 1) * sigma * 2.0;
    }

    let candPoly;
    try { candPoly = buildPolyhedronFromFaces(nextPts, currPoly.faces); } catch { continue; }
    if (!validatePolyhedron(candPoly).ok) continue;

    const evT = evalNetWithClearance(candPoly, currTree);
    if (!evT.valid || evT.minNonTouchGap < 1e-3) continue;

    const nextScore = scoreR1(candPoly, currTree);
    if (nextScore.phi < currScore.phi || (nextScore.deg === 0 && nextScore.minForbiddenPen > currScore.minForbiddenPen)) {
      currPoly = candPoly;
      currScore = nextScore;
      if (currScore.deg < lowestDegOverall) lowestDegOverall = currScore.deg;
    }
  }

  if (currScore.deg === 0 && currScore.minForbiddenPen >= 1e-3) {
    if (!bestIso || currPoly.V < bestIso.poly.V) {
      bestIso = { poly: currPoly, tree: currTree, score: currScore };
      console.log(`   [Track A] FOUND deg=0 isolated net at seed ${sIdx}: V=${currPoly.V}, F=${currPoly.F}, minForbiddenPen=${currScore.minForbiddenPen.toFixed(5)}`);
    }
    if (currPoly.V <= 8) break;
  }
}
console.log(`Track A summary: lowest deg_{R1} achieved = ${lowestDegOverall}`);

// ============================================================================
// TRACK B: Co-Evolutionary All-Roots Discrete Star Counterexample Hunter
// ============================================================================
console.log('\n=== TRACK B: Co-Evolutionary All-Roots Discrete Star Hunter ===');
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

function scoreDiscreteStarAllRoots(poly) {
  let validRoots = 0;
  let validGapSum = 0;
  let minMaxPen = Infinity;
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

let starCounter = null;
let lowestValidRoots = Infinity;
const seedsB = [
  ...Array.from({ length: 6 }, (_, i) => needlePolyhedron(10 + (i % 4) * 2, 14 + i * 3, 900 + i)),
  ...Array.from({ length: 4 }, (_, i) => flatCappedSpindle(5 + (i % 3), { capRadius: 0.12, height: 7 + i * 2, capTilt: 0.45, twist: 0.65 })),
];

for (let sIdx = 0; sIdx < seedsB.length; sIdx++) {
  let currPoly = seedsB[sIdx];
  if (!validatePolyhedron(currPoly).ok) continue;
  let currScore = scoreDiscreteStarAllRoots(currPoly);
  if (currScore.validRoots < lowestValidRoots) lowestValidRoots = currScore.validRoots;

  for (let step = 0; step < 250; step++) {
    if (currScore.validRoots === 0 && currScore.minMaxPen >= 1e-3) break;
    const sigma = 0.12 * Math.pow(0.05, step / 250);
    const nextPts = currPoly.vertices.map((p) => [...p]);
    const vIdx = Math.floor(rng() * nextPts.length);
    nextPts[vIdx][0] += (rng() * 2 - 1) * sigma;
    nextPts[vIdx][1] += (rng() * 2 - 1) * sigma;
    nextPts[vIdx][2] += (rng() * 2 - 1) * sigma * 2.0;

    let candPoly;
    try { candPoly = buildPolyhedronFromFaces(nextPts, currPoly.faces); } catch { continue; }
    if (!validatePolyhedron(candPoly).ok) continue;
    const nextScore = scoreDiscreteStarAllRoots(candPoly);
    if (nextScore.phi < currScore.phi || (nextScore.validRoots === 0 && nextScore.minMaxPen > currScore.minMaxPen)) {
      currPoly = candPoly;
      currScore = nextScore;
      if (currScore.validRoots < lowestValidRoots) lowestValidRoots = currScore.validRoots;
    }
  }
  if (currScore.validRoots === 0 && currScore.minMaxPen >= 1e-3) {
    starCounter = { poly: currPoly, score: currScore };
    console.log(`   [Track B] FOUND All-Roots Discrete Star Counterexample: V=${currPoly.V}, F=${currPoly.F}, minMaxPen=${currScore.minMaxPen.toFixed(5)}`);
    break;
  }
}
console.log(`Track B summary: lowest validRoots achieved = ${lowestValidRoots}`);

// ============================================================================
// TRACK C: Integerization & Export
// ============================================================================
const discoveries = { timestamp: new Date().toISOString(), items: [] };

if (bestIso) {
  for (const S of [100, 1000, 10000]) {
    const intPts = bestIso.poly.vertices.map((p) => p.map((x) => Math.round(x * S)));
    let intPoly;
    try { intPoly = convexHull3D(intPts, { mergeCoplanar: true }); } catch { continue; }
    if (!validatePolyhedron(intPoly).ok || intPoly.V !== bestIso.poly.V || intPoly.F !== bestIso.poly.F) continue;

    // Map old tree edges by vertex pairs
    const edgeByUV = new Map();
    intPoly.edges.forEach((e, idx) => edgeByUV.set(`${Math.min(e.u, e.v)},${Math.max(e.u, e.v)}`, idx));
    const mappedTree = bestIso.tree.map((oldE) => {
      const e = bestIso.poly.edges[oldE];
      return edgeByUV.get(`${Math.min(e.u, e.v)},${Math.max(e.u, e.v)}`);
    }).filter((x) => x !== undefined).sort((a, b) => a - b);

    if (mappedTree.length !== intPoly.F - 1) continue;
    const ev1 = evalNetWithClearance(intPoly, mappedTree, 1e-6);
    const s12 = scoreR1(intPoly, mappedTree, 1e-12);
    const s6 = scoreR1(intPoly, mappedTree, 1e-6);
    if (ev1.valid && ev1.minNonTouchGap >= 1e-4 && s12.deg === 0 && s6.deg === 0) {
      const second = multiDirSteepestEdge(intPoly, 60)?.treeEdges || treeLocalSearch(intPoly, { maxSteps: 1000, restarts: 3, rng })?.treeEdges;
      discoveries.items.push({
        type: 'ISOLATED_VALID_NET',
        scale: S,
        V: intPoly.V,
        E: intPoly.E,
        F: intPoly.F,
        vertices: intPoly.vertices,
        faces: intPoly.faces,
        edges: intPoly.edges.map((e) => [e.u, e.v, e.f1, e.f2]),
        isolatedTree: mappedTree,
        secondValidTree: second,
        minNonTouchGap: ev1.minNonTouchGap,
        total1FlipNeighbors: s6.totalNeighbors,
        minForbiddenPenetration: s6.minForbiddenPen,
      });
      fs.writeFileSync(
        path.join(RESULTS_DIR, 'discovery_isolated_net.svg'),
        renderNetSVG(ev1.placed, mappedTree, intPoly, { title: `Isolated Valid Net (V=${intPoly.V}, deg=0)` })
      );
      if (second) {
        const ev2 = evalNetWithClearance(intPoly, second);
        fs.writeFileSync(
          path.join(RESULTS_DIR, 'discovery_second_net.svg'),
          renderNetSVG(ev2.placed, second, intPoly, { title: `Second Valid Net on Same Polyhedron (V=${intPoly.V})` })
        );
      }
      console.log(`Integerized ISOLATED_VALID_NET at scale S=${S}: V=${intPoly.V}, F=${intPoly.F}`);
      break;
    }
  }
}

if (starCounter) {
  for (const S of [100, 1000, 10000]) {
    const intPts = starCounter.poly.vertices.map((p) => p.map((x) => Math.round(x * S)));
    let intPoly;
    try { intPoly = convexHull3D(intPts, { mergeCoplanar: true }); } catch { continue; }
    if (!validatePolyhedron(intPoly).ok) continue;
    const sc = scoreDiscreteStarAllRoots(intPoly);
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
      console.log(`Integerized ALL_ROOTS_DISCRETE_STAR_COUNTEREXAMPLE at scale S=${S}: V=${intPoly.V}, F=${intPoly.F}`);
      break;
    }
  }
}

fs.writeFileSync(path.join(RESULTS_DIR, 'discoveries.json'), JSON.stringify(discoveries, null, 2));
console.log(`\nSaved ${discoveries.items.length} integerized discoveries to results/discoveries.json`);
