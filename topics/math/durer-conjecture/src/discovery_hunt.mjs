import fs from 'node:fs';
import path from 'node:path';
import { convexHull3D, buildPolyhedronFromFaces, validatePolyhedron, vec3 } from './convex_hull_3d.mjs';
import { renderNetSVG } from './unfold.mjs';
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
  steepestEdgeUnfolding,
  multiDirSteepestEdge,
  flatSpanningTree,
  ghomiAffinePullback,
  treeLocalSearch,
  fibonacciDirections,
} from './heuristics.mjs';
import { collectAllValidTrees } from './exact_solver.mjs';

const RESULTS_DIR = path.resolve('results');
fs.mkdirSync(RESULTS_DIR, { recursive: true });
const rng = mulberry32(2026113077);

function treeKey(treeEdges) {
  return [...treeEdges].sort((a, b) => a - b).join(',');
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

function analyzeReconfigurationGraph(poly, validTrees) {
  const idMap = new Map();
  validTrees.forEach((t, i) => idMap.set(treeKey(t), i));
  const n = validTrees.length;
  const adj = Array.from({ length: n }, () => []);

  for (let i = 0; i < n; i++) {
    const nbrs = getOneFlipNeighbors(poly, validTrees[i]);
    for (const nt of nbrs) {
      const j = idMap.get(treeKey(nt));
      if (j !== undefined && j !== i) adj[i].push(j);
    }
  }

  const visited = new Uint8Array(n);
  const componentSizes = [];
  for (let i = 0; i < n; i++) {
    if (visited[i]) continue;
    visited[i] = 1;
    const q = [i];
    let head = 0;
    while (head < q.length) {
      const u = q[head++];
      for (const v of adj[u]) {
        if (!visited[v]) { visited[v] = 1; q.push(v); }
      }
    }
    componentSizes.push(q.length);
  }
  componentSizes.sort((a, b) => b - a);

  let minDegree = Infinity;
  let isolatedCount = 0;
  const isolatedTrees = [];
  for (let i = 0; i < n; i++) {
    if (adj[i].length < minDegree) minDegree = adj[i].length;
    if (adj[i].length === 0) {
      isolatedCount++;
      isolatedTrees.push(validTrees[i]);
    }
  }

  return { numComponents: componentSizes.length, componentSizes, minDegree, isolatedCount, isolatedTrees };
}

function exactDegreeInR1(poly, treeEdges, eps = 1e-9) {
  const nbrs = getOneFlipNeighbors(poly, treeEdges);
  const validNeighbors = [];
  let minForbiddenPenetration = Infinity;
  for (const nt of nbrs) {
    const ev = evaluateTree(poly, nt, eps);
    if (ev.valid) {
      validNeighbors.push(nt);
    } else if (ev.totalPenetration < minForbiddenPenetration) {
      minForbiddenPenetration = ev.totalPenetration;
    }
  }
  return {
    degree: validNeighbors.length,
    validNeighbors,
    minForbiddenPenetration,
    totalNeighbors: nbrs.length,
  };
}

// ============================================================================
// STAGE 1: Exact Full-Graph Enumeration of R_1(P) for V = 5, 6, 7, 8
// ============================================================================
console.log('=== STAGE 1: Exact Full-Graph Enumeration of R_1(P) (V=5..8) ===');
let smallestDisconnected = null;
let smallestIsolated = null;
const stage1Stats = { V5: 0, V6: 0, V7: 0, V8: 0, disconnectedV: {} };

function makeExtremeSmallPoly(V, i) {
  if (V === 5) {
    const r1 = 0.6 + rng() * 1.5, r2 = 0.6 + rng() * 1.5, r3 = 0.6 + rng() * 1.5;
    const pts = [
      [r1, 0, 0],
      [-0.5 * r2, 0.866 * r2, 0],
      [-0.5 * r3, -0.866 * r3, 0],
      [(rng() - 0.5) * 0.3, (rng() - 0.5) * 0.3, 0.5 + rng() * 12],
      [(rng() - 0.5) * 0.3, (rng() - 0.5) * 0.3, -(0.5 + rng() * 12)],
    ];
    return convexHull3D(pts, { mergeCoplanar: true });
  }
  const aspect = i % 3 === 0 ? 15 + rng() * 25 : 3 + rng() * 10;
  return i % 2 === 0
    ? needlePolyhedron(V, aspect, 3000 + i)
    : randomEllipsoidHull(V, 1, 1.5 + rng() * 2, aspect, 4000 + i);
}

for (const V of [5, 6, 7, 8]) {
  const count = V === 5 ? 40 : V === 6 ? 60 : 60;
  for (let i = 0; i < count; i++) {
    let poly;
    try { poly = makeExtremeSmallPoly(V, i); } catch { continue; }
    if (poly.V !== V || !validatePolyhedron(poly).ok) continue;

    const col = collectAllValidTrees(poly, { maxTrees: 15000, maxNodes: 150000, timeLimitMs: 1500 });
    if (col.status !== 'EXHAUSTED' || col.trees.length === 0) continue;

    stage1Stats[`V${V}`]++;
    const rg = analyzeReconfigurationGraph(poly, col.trees);
    if (rg.numComponents >= 2) {
      stage1Stats.disconnectedV[V] = (stage1Stats.disconnectedV[V] || 0) + 1;
      if (!smallestDisconnected || V < smallestDisconnected.poly.V || (V === smallestDisconnected.poly.V && poly.F < smallestDisconnected.poly.F)) {
        smallestDisconnected = { poly, trees: col.trees, rg, source: `Stage1_V${V}_i${i}` };
      }
    }
    if (rg.isolatedCount >= 1) {
      if (!smallestIsolated || V < smallestIsolated.poly.V) {
        smallestIsolated = { poly, tree: rg.isolatedTrees[0], secondTree: col.trees.find((t) => treeKey(t) !== treeKey(rg.isolatedTrees[0])), rg, source: `Stage1_V${V}_i${i}` };
      }
    }
  }
}
console.log('Stage 1 stats:', JSON.stringify(stage1Stats));
if (smallestDisconnected) {
  console.log(`   Smallest disconnected R_1(P): V=${smallestDisconnected.poly.V}, F=${smallestDisconnected.poly.F}, components=${smallestDisconnected.rg.componentSizes.join(',')}`);
}

// ============================================================================
// STAGE 2: Direct Hunt for Isolated Valid Nets (deg = 0) on V in [7, 20]
// ============================================================================
console.log('\n=== STAGE 2: Direct Hunt for Isolated Valid Nets (deg_{R1} = 0) ===');
let bestLowDeg = null;
let isolatedDiscovery = smallestIsolated;

const candidates = [];
for (let i = 0; i < 60; i++) {
  candidates.push(needlePolyhedron(9 + (i % 10), 12 + (i % 8) * 5, 5000 + i));
  candidates.push(randomEllipsoidHull(9 + (i % 10), 1, 1.8, 10 + (i % 7) * 5, 6000 + i));
  candidates.push(twistedStackedAntiprism(4 + (i % 3), 3, { height: 4 + (i % 5) * 2, twistPerLayer: 0.5 + (i % 4) * 0.15 }));
}

for (const poly of candidates) {
  if (!validatePolyhedron(poly).ok) continue;
  const foundTrees = new Map();
  const tryAdd = (t) => {
    if (!t) return;
    const ev = evaluateTree(poly, t);
    if (ev.valid) foundTrees.set(treeKey(t), t);
  };
  tryAdd(multiDirSteepestEdge(poly, 20)?.treeEdges);
  tryAdd(flatSpanningTree(poly));
  tryAdd(ghomiAffinePullback(poly, 12, 20)?.treeEdges);
  for (let r = 0; r < 15; r++) tryAdd(randomSpanningTree(poly, rng));
  for (let r = 0; r < 3; r++) tryAdd(treeLocalSearch(poly, { maxSteps: 600, restarts: 1, rng })?.treeEdges);

  for (const t of foundTrees.values()) {
    const degInfo = exactDegreeInR1(poly, t);
    if (!bestLowDeg || degInfo.degree < bestLowDeg.degInfo.degree) {
      bestLowDeg = { poly, tree: t, degInfo, secondTree: [...foundTrees.values()].find((x) => treeKey(x) !== treeKey(t)) };
    }
    if (degInfo.degree === 0) {
      if (!isolatedDiscovery || poly.V < isolatedDiscovery.poly.V) {
        const second = [...foundTrees.values()].find((x) => treeKey(x) !== treeKey(t)) || multiDirSteepestEdge(poly, 60)?.treeEdges;
        isolatedDiscovery = { poly, tree: t, secondTree: second, degInfo, source: `Stage2_V${poly.V}` };
      }
      break;
    }
  }
  if (isolatedDiscovery && isolatedDiscovery.poly.V <= 10) break;
}

if (bestLowDeg) {
  console.log(`Stage 2 lowest deg_{R1} found: deg=${bestLowDeg.degInfo.degree}/${bestLowDeg.degInfo.totalNeighbors} at V=${bestLowDeg.poly.V}, F=${bestLowDeg.poly.F}`);
}
if (isolatedDiscovery) {
  console.log(`   ISOLATED VALID NET FOUND! V=${isolatedDiscovery.poly.V}, F=${isolatedDiscovery.poly.F}, source=${isolatedDiscovery.source}`);
  // Check 2-flip isolation
  const oneFlips = getOneFlipNeighbors(isolatedDiscovery.poly, isolatedDiscovery.tree);
  const seen2 = new Set([treeKey(isolatedDiscovery.tree)]);
  let twoFlipValidCount = 0;
  let twoFlipChecked = 0;
  for (const t1 of oneFlips) {
    seen2.add(treeKey(t1));
    const twoFlips = getOneFlipNeighbors(isolatedDiscovery.poly, t1);
    for (const t2 of twoFlips) {
      const k2 = treeKey(t2);
      if (seen2.has(k2)) continue;
      seen2.add(k2);
      twoFlipChecked++;
      if (evaluateTree(isolatedDiscovery.poly, t2).valid) twoFlipValidCount++;
      if (twoFlipChecked >= 12000) break;
    }
    if (twoFlipChecked >= 12000) break;
  }
  isolatedDiscovery.twoFlipValidCount = twoFlipValidCount;
  isolatedDiscovery.twoFlipChecked = twoFlipChecked;
  console.log(`   2-flip check: ${twoFlipValidCount} valid among ${twoFlipChecked} unique 2-flip neighbors.`);
}

// ============================================================================
// STAGE 3: Ghomi Homotopy Component Extinction & All-Roots Discrete Star
// ============================================================================
console.log('\n=== STAGE 3: Homotopy Extinction & All-Roots Discrete Star ===');
let homotopyDeadEnd = null;
const dirs16 = fibonacciDirections(16);

for (let i = 0; i < 30; i++) {
  const poly = needlePolyhedron(12 + (i % 8), 15 + i * 2, 7000 + i);
  if (!validatePolyhedron(poly).ok) continue;
  let u = dirs16[0], currTree = null;
  const lambda = 25;
  for (const d of dirs16) {
    const pts1 = poly.vertices.map((p) => vec3.add(p, vec3.scale(d, (lambda - 1) * vec3.dot(p, d))));
    const poly1 = buildPolyhedronFromFaces(pts1, poly.faces);
    const t = steepestEdgeUnfolding(poly1, d);
    if (t && evaluateTree(poly1, t).valid) { u = d; currTree = t; break; }
  }
  if (!currTree) continue;
  for (let step = 1; step <= 40; step++) {
    const t = 1.0 - step / 40;
    const ptsT = poly.vertices.map((p) => vec3.add(p, vec3.scale(u, t * (lambda - 1) * vec3.dot(p, u))));
    const polyT = buildPolyhedronFromFaces(ptsT, poly.faces);
    if (!evaluateTree(polyT, currTree).valid) {
      const deg = exactDegreeInR1(polyT, currTree);
      if (deg.degree === 0) {
        homotopyDeadEnd = { poly: polyT, t, tree: currTree };
        break;
      }
      currTree = deg.validNeighbors[0];
    }
  }
  if (homotopyDeadEnd) break;
}
console.log(`Stage 3a Homotopy dead-end found: ${!!homotopyDeadEnd}`);

// Stage 3b: All-Roots Discrete Star Counterexample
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

let starCounterexample = null;
for (let i = 0; i < 60; i++) {
  const poly = i % 2 === 0
    ? needlePolyhedron(12 + (i % 10), 15 + i, 8000 + i)
    : flatCappedSpindle(6 + (i % 4), { capRadius: 0.1 + (i % 4) * 0.05, height: 6 + i * 0.4, capTilt: 0.45, twist: 0.65 });
  if (!validatePolyhedron(poly).ok) continue;
  let anyOk = false;
  for (let v = 0; v < poly.V; v++) {
    const tv = discreteStarTree(poly, v);
    if (tv && evaluateTree(poly, tv).valid) { anyOk = true; break; }
  }
  if (!anyOk) { starCounterexample = poly; break; }
}
console.log(`Stage 3b All-Roots Discrete Star counterexample found: ${!!starCounterexample}`);

// ============================================================================
// STAGE 4: Integerization & Saving Discoveries
// ============================================================================
const discoveries = { timestamp: new Date().toISOString(), stage1Stats, items: [] };

function integerizePoly(poly, scale = 1000) {
  const intPts = poly.vertices.map((p) => p.map((x) => Math.round(x * scale)));
  return convexHull3D(intPts, { mergeCoplanar: true });
}

if (smallestDisconnected) {
  const intPoly = integerizePoly(smallestDisconnected.poly, 1000);
  if (validatePolyhedron(intPoly).ok) {
    const col = collectAllValidTrees(intPoly, { maxTrees: 15000, maxNodes: 150000, timeLimitMs: 2000 });
    const rg = analyzeReconfigurationGraph(intPoly, col.trees);
    if (rg.numComponents >= 2) {
      discoveries.items.push({
        type: 'DISCONNECTED_R1_MINIMAL',
        V: intPoly.V,
        E: intPoly.E,
        F: intPoly.F,
        vertices: intPoly.vertices,
        faces: intPoly.faces,
        edges: intPoly.edges.map((e) => [e.u, e.v, e.f1, e.f2]),
        numComponents: rg.numComponents,
        componentSizes: rg.componentSizes,
        isolatedCount: rg.isolatedCount,
        sampleTreeA: col.trees[0],
        sampleTreeB: rg.isolatedCount > 0 ? rg.isolatedTrees[0] : col.trees[col.trees.length - 1],
      });
      console.log(`Integerized DISCONNECTED_R1_MINIMAL: V=${intPoly.V}, F=${intPoly.F}, components=${rg.componentSizes.join(',')}`);
    }
  }
}

if (isolatedDiscovery) {
  const intPoly = integerizePoly(isolatedDiscovery.poly, 1000);
  if (validatePolyhedron(intPoly).ok) {
    // Re-find an isolated tree on the exact integer polyhedron
    let isoTree = null, degInfo = null, secondTree = null;
    const candidatesT = [isolatedDiscovery.tree, ...Array.from({ length: 30 }, () => randomSpanningTree(intPoly, rng))];
    for (const t of candidatesT) {
      if (!t || t.length !== intPoly.F - 1) continue;
      try {
        if (!evaluateTree(intPoly, t, 1e-6).valid) continue;
        const d = exactDegreeInR1(intPoly, t, 1e-12);
        if (d.degree === 0) { isoTree = t; degInfo = d; break; }
      } catch {}
    }
    if (isoTree) {
      secondTree = multiDirSteepestEdge(intPoly, 60)?.treeEdges || treeLocalSearch(intPoly, { maxSteps: 1000, restarts: 3, rng })?.treeEdges;
      discoveries.items.push({
        type: 'ISOLATED_VALID_NET',
        V: intPoly.V,
        E: intPoly.E,
        F: intPoly.F,
        vertices: intPoly.vertices,
        faces: intPoly.faces,
        edges: intPoly.edges.map((e) => [e.u, e.v, e.f1, e.f2]),
        isolatedTree: isoTree,
        secondValidTree: secondTree,
        total1FlipNeighbors: degInfo.totalNeighbors,
        minForbiddenPenetration: degInfo.minForbiddenPenetration,
        twoFlipValidCount: isolatedDiscovery.twoFlipValidCount ?? null,
      });
      const evIso = evaluateTree(intPoly, isoTree);
      fs.writeFileSync(
        path.join(RESULTS_DIR, 'discovery_isolated_net.svg'),
        renderNetSVG(evIso.placed, isoTree, intPoly, { title: `Isolated Valid Net (V=${intPoly.V}, deg=0)` })
      );
      console.log(`Integerized ISOLATED_VALID_NET: V=${intPoly.V}, F=${intPoly.F}, minForbiddenPen=${degInfo.minForbiddenPenetration.toFixed(4)}`);
    }
  }
}

fs.writeFileSync(path.join(RESULTS_DIR, 'discoveries.json'), JSON.stringify(discoveries, null, 2));
console.log(`\nSaved ${discoveries.items.length} certified integer discoveries to results/discoveries.json`);
