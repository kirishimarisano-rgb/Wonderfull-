import fs from 'node:fs';
import path from 'node:path';
import { validatePolyhedron } from './convex_hull_3d.mjs';
import { renderNetSVG } from './unfold.mjs';
import {
  mulberry32,
  twistedStackedAntiprism,
  flatCappedSpindle,
  needlePolyhedron,
  barvinokGhomiInspiredDome,
  randomEllipsoidHull,
} from './families.mjs';
import {
  randomSpanningTree,
  evaluateTree,
  multiDirSteepestEdge,
  flatSpanningTree,
  sharpSpanningTree,
  longestEdgeHingeTree,
  shortestEdgeHingeTree,
  bestBfsDualTree,
  curvatureLeafCutTree,
  ghomiAffinePullback,
  treeLocalSearch,
} from './heuristics.mjs';
import { exactSolve } from './exact_solver.mjs';

const RESULTS_DIR = path.resolve('results');
fs.mkdirSync(RESULTS_DIR, { recursive: true });

function computeTreeInvariants(poly, treeEdges) {
  const { F, E, V, edges, dualAdj, primalAdj, vertexCurvature } = poly;
  const inDual = new Uint8Array(E);
  let hingeDeltaSum = 0;
  let cutDeltaSum = 0;
  const dualDeg = new Int32Array(F);
  const primalDeg = new Int32Array(V);

  for (const eIdx of treeEdges) {
    inDual[eIdx] = 1;
    const e = edges[eIdx];
    hingeDeltaSum += e.delta;
    dualDeg[e.f1]++;
    dualDeg[e.f2]++;
  }
  for (let eIdx = 0; eIdx < E; eIdx++) {
    if (!inDual[eIdx]) {
      const e = edges[eIdx];
      cutDeltaSum += e.delta;
      primalDeg[e.u]++;
      primalDeg[e.v]++;
    }
  }

  let dualLeaves = 0;
  for (let f = 0; f < F; f++) if (dualDeg[f] === 1) dualLeaves++;

  let primalLeafCurvature = 0;
  for (let v = 0; v < V; v++) {
    if (primalDeg[v] <= 1) primalLeafCurvature += vertexCurvature[v];
  }

  // Dual tree diameter via two BFS passes
  const treeAdj = Array.from({ length: F }, () => []);
  for (const eIdx of treeEdges) {
    const e = edges[eIdx];
    treeAdj[e.f1].push(e.f2);
    treeAdj[e.f2].push(e.f1);
  }
  const bfsFarthest = (start) => {
    const dist = new Int32Array(F).fill(-1);
    dist[start] = 0;
    const q = [start];
    let head = 0, far = start;
    while (head < q.length) {
      const u = q[head++];
      if (dist[u] > dist[far]) far = u;
      for (const v of treeAdj[u]) {
        if (dist[v] === -1) {
          dist[v] = dist[u] + 1;
          q.push(v);
        }
      }
    }
    return { far, maxDist: dist[far] };
  };
  const p1 = bfsFarthest(0);
  const p2 = bfsFarthest(p1.far);

  return {
    meanHingeDelta: hingeDeltaSum / treeEdges.length,
    meanCutDelta: cutDeltaSum / Math.max(1, E - treeEdges.length),
    dualLeaves,
    dualDiameter: p2.maxDist,
    primalLeafCurvatureShare: primalLeafCurvature / (4 * Math.PI),
  };
}

function testAllHeuristics(poly, rng, randomSamples = 40) {
  const heuristics = {
    steepestEdge60: multiDirSteepestEdge(poly, 60),
    flatSpanning: evaluateTree(poly, flatSpanningTree(poly)),
    sharpSpanning: evaluateTree(poly, sharpSpanningTree(poly)),
    longestEdgeHinge: evaluateTree(poly, longestEdgeHingeTree(poly)),
    shortestEdgeHinge: evaluateTree(poly, shortestEdgeHingeTree(poly)),
    bestBfsDual: bestBfsDualTree(poly),
    curvatureLeafCut: evaluateTree(poly, curvatureLeafCutTree(poly)),
    ghomiAffinePullback: ghomiAffinePullback(poly, 24, 20),
  };

  let randValid = 0;
  for (let i = 0; i < randomSamples; i++) {
    const ev = evaluateTree(poly, randomSpanningTree(poly, rng));
    if (ev.valid) randValid++;
  }

  return {
    heuristics,
    randomOverlapRate: 1 - randValid / randomSamples,
  };
}

console.log('=== EXPERIMENT 1: Heuristic Stress Test (150 Polyhedra) ===');
const rng = mulberry32(20261130);
const families = [];

for (let i = 0; i < 30; i++) {
  families.push({
    family: 'twistedStackedAntiprism',
    name: `twistedAntiprism_${i}`,
    poly: twistedStackedAntiprism(4 + (i % 4), 3 + (i % 3), {
      height: 2.5 + (i % 5) * 1.2,
      twistPerLayer: 0.35 + (i % 6) * 0.15,
      bulge: 0.15 + (i % 4) * 0.08,
    }),
  });
}
for (let i = 0; i < 30; i++) {
  families.push({
    family: 'flatCappedSpindle',
    name: `flatCappedSpindle_${i}`,
    poly: flatCappedSpindle(5 + (i % 4), {
      capRadius: 0.2 + (i % 5) * 0.1,
      bodyRadius: 1.0,
      height: 3.0 + (i % 6) * 1.5,
      capTilt: 0.2 + (i % 5) * 0.12,
      twist: 0.25 + (i % 5) * 0.15,
    }),
  });
}
for (let i = 0; i < 30; i++) {
  families.push({
    family: 'needlePolyhedron',
    name: `needle_${i}`,
    poly: needlePolyhedron(12 + (i % 8), 8 + (i % 6) * 4, 100 + i),
  });
}
for (let i = 0; i < 30; i++) {
  families.push({
    family: 'barvinokGhomiInspiredDome',
    name: `bgDome_${i}`,
    poly: barvinokGhomiInspiredDome(6 + (i % 4), {
      spiralTurns: 0.8 + (i % 5) * 0.35,
      pinch: 0.08 + (i % 4) * 0.05,
      height: 2.0 + (i % 4) * 0.8,
    }),
  });
}
for (let i = 0; i < 30; i++) {
  families.push({
    family: 'randomEllipsoidHull',
    name: `ellipsoid_${i}`,
    poly: randomEllipsoidHull(12 + (i % 6), 1, 2 + (i % 3), 5 + (i % 5) * 3, 500 + i),
  });
}

const hNames = [
  'steepestEdge60',
  'flatSpanning',
  'sharpSpanning',
  'longestEdgeHinge',
  'shortestEdgeHinge',
  'bestBfsDual',
  'curvatureLeafCut',
  'ghomiAffinePullback',
];

const familyStats = {};
let steepestEdgeCounterexample = null;
let hardestCandidate = null;
let maxOverlapRate = -1;

for (const item of families) {
  const v = validatePolyhedron(item.poly);
  if (!v.ok) throw new Error(`Invalid polyhedron ${item.name}: ${v.reason}`);

  if (!familyStats[item.family]) {
    familyStats[item.family] = {
      count: 0,
      avgRandomOverlap: 0,
      maxRandomOverlap: 0,
      heuristicSuccess: Object.fromEntries(hNames.map((h) => [h, 0])),
    };
  }
  const st = familyStats[item.family];
  st.count++;

  const res = testAllHeuristics(item.poly, rng, 40);
  st.avgRandomOverlap += res.randomOverlapRate;
  if (res.randomOverlapRate > st.maxRandomOverlap) st.maxRandomOverlap = res.randomOverlapRate;

  let allDetFailed = true;
  for (const h of hNames) {
    if (res.heuristics[h] && res.heuristics[h].valid) {
      st.heuristicSuccess[h]++;
      allDetFailed = false;
    }
  }

  if (!steepestEdgeCounterexample && res.heuristics.steepestEdge60 && !res.heuristics.steepestEdge60.valid) {
    steepestEdgeCounterexample = { ...item, res };
  }
  if (res.randomOverlapRate > maxOverlapRate || (allDetFailed && (!hardestCandidate || res.randomOverlapRate >= maxOverlapRate))) {
    maxOverlapRate = res.randomOverlapRate;
    hardestCandidate = { ...item, res };
  }
}

for (const fam of Object.keys(familyStats)) {
  familyStats[fam].avgRandomOverlap /= familyStats[fam].count;
}
console.table(
  Object.entries(familyStats).map(([fam, s]) => ({
    Family: fam,
    AvgRandOverlap: (s.avgRandomOverlap * 100).toFixed(1) + '%',
    MaxRandOverlap: (s.maxRandomOverlap * 100).toFixed(1) + '%',
    Steepest60: `${s.heuristicSuccess.steepestEdge60}/${s.count}`,
    FlatMST: `${s.heuristicSuccess.flatSpanning}/${s.count}`,
    CurvLeaf: `${s.heuristicSuccess.curvatureLeafCut}/${s.count}`,
    GhomiPull: `${s.heuristicSuccess.ghomiAffinePullback}/${s.count}`,
  }))
);

if (steepestEdgeCounterexample) {
  const ev = steepestEdgeCounterexample.res.heuristics.steepestEdge60;
  fs.writeFileSync(
    path.join(RESULTS_DIR, 'steepest_edge_counterexample.svg'),
    renderNetSVG(ev.placed, ev.treeEdges, steepestEdgeCounterexample.poly, {
      overlapPairs: ev.overlapPairs,
      title: `Steepest-Edge Counterexample: ${steepestEdgeCounterexample.name}`,
    })
  );
  console.log(`Saved Steepest-Edge counterexample SVG: ${steepestEdgeCounterexample.name} (F=${steepestEdgeCounterexample.poly.F})`);
}

console.log('\n=== EXPERIMENT 2: Adversarial Counterexample Search ===');
// Optimize flatCappedSpindle & needlePolyhedron parameters to maximize random overlap rate
let bestAdv = hardestCandidate;
let bestAdvScore = maxOverlapRate;

for (let trial = 0; trial < 40; trial++) {
  const n = 5 + (trial % 4);
  const capRadius = 0.08 + rng() * 0.25;
  const height = 4.0 + rng() * 14.0;
  const capTilt = 0.15 + rng() * 0.55;
  const twist = 0.2 + rng() * 1.0;
  const poly = flatCappedSpindle(n, { capRadius, bodyRadius: 1.0, height, capTilt, twist });
  if (!validatePolyhedron(poly).ok) continue;

  const res = testAllHeuristics(poly, rng, 100);
  const detFails = hNames.filter((h) => !res.heuristics[h] || !res.heuristics[h].valid).length;
  const score = res.randomOverlapRate + detFails * 0.01;
  if (score > bestAdvScore) {
    bestAdvScore = score;
    bestAdv = { family: 'adversarialSpindle', name: `adv_spindle_${trial}`, poly, res };
  }
}

console.log(`Hardest candidate: ${bestAdv.name} (V=${bestAdv.poly.V}, F=${bestAdv.poly.F}, E=${bestAdv.poly.E})`);
console.log(`Random uniform spanning tree overlap rate: ${(bestAdv.res.randomOverlapRate * 100).toFixed(2)}%`);

// Hunt for surviving valid unfolding via Local Search
const survivor = treeLocalSearch(bestAdv.poly, { maxSteps: 3000, restarts: 6, rng });
console.log(`Local search on ${bestAdv.name}: valid=${survivor.valid}, totalPenetration=${survivor.totalPenetration.toFixed(6)}`);

let exactCert = null;
if (bestAdv.poly.F <= 18 || !survivor.valid) {
  exactCert = exactSolve(bestAdv.poly, { stopAtFirst: survivor.valid, maxNodes: 250000, timeLimitMs: 8000 });
  console.log(`Exact solver on ${bestAdv.name}: status=${exactCert.status}, validCount=${exactCert.validCount}, nodes=${exactCert.nodesVisited}`);
}

// Save SVGs for hardest candidate
const failedHeur = bestAdv.res.heuristics.flatSpanning.valid
  ? bestAdv.res.heuristics.steepestEdge60
  : bestAdv.res.heuristics.flatSpanning;

fs.writeFileSync(
  path.join(RESULTS_DIR, 'hardest_failed_heuristic.svg'),
  renderNetSVG(failedHeur.placed, failedHeur.treeEdges, bestAdv.poly, {
    overlapPairs: failedHeur.overlapPairs,
    title: `Hardest Polyhedron Failed Heuristic: ${bestAdv.name}`,
  })
);

const validToRender = survivor.valid
  ? survivor
  : exactCert && exactCert.firstValidTree
    ? evaluateTree(bestAdv.poly, exactCert.firstValidTree)
    : null;

if (validToRender) {
  fs.writeFileSync(
    path.join(RESULTS_DIR, 'hardest_valid_survivor.svg'),
    renderNetSVG(validToRender.placed, validToRender.treeEdges, bestAdv.poly, {
      overlapPairs: [],
      title: `Hardest Polyhedron Surviving Valid Net: ${bestAdv.name}`,
    })
  );
}

console.log('\n=== EXPERIMENT 3: Structural Autopsy of Survivors vs Overlapping Trees ===');
const overlapInvs = [];
const validInvs = [];

for (let i = 0; i < 120; i++) {
  const t = randomSpanningTree(bestAdv.poly, rng);
  const ev = evaluateTree(bestAdv.poly, t);
  const inv = computeTreeInvariants(bestAdv.poly, t);
  if (ev.valid) validInvs.push(inv);
  else overlapInvs.push(inv);
}
if (validToRender) {
  validInvs.push(computeTreeInvariants(bestAdv.poly, validToRender.treeEdges));
}

const avgInv = (arr, key) => (arr.length ? arr.reduce((s, x) => s + x[key], 0) / arr.length : null);
const autopsy = {
  overlappingCount: overlapInvs.length,
  validCount: validInvs.length,
  overlapping: {
    meanHingeDelta: avgInv(overlapInvs, 'meanHingeDelta'),
    meanCutDelta: avgInv(overlapInvs, 'meanCutDelta'),
    dualLeaves: avgInv(overlapInvs, 'dualLeaves'),
    dualDiameter: avgInv(overlapInvs, 'dualDiameter'),
    primalLeafCurvatureShare: avgInv(overlapInvs, 'primalLeafCurvatureShare'),
  },
  valid: {
    meanHingeDelta: avgInv(validInvs, 'meanHingeDelta'),
    meanCutDelta: avgInv(validInvs, 'meanCutDelta'),
    dualLeaves: avgInv(validInvs, 'dualLeaves'),
    dualDiameter: avgInv(validInvs, 'dualDiameter'),
    primalLeafCurvatureShare: avgInv(validInvs, 'primalLeafCurvatureShare'),
  },
};
console.log('Autopsy comparison:', JSON.stringify(autopsy, null, 2));

const summary = {
  timestamp: new Date().toISOString(),
  experiment1_familyStats: familyStats,
  experiment2_hardestCandidate: {
    name: bestAdv.name,
    V: bestAdv.poly.V,
    E: bestAdv.poly.E,
    F: bestAdv.poly.F,
    randomOverlapRate: bestAdv.res.randomOverlapRate,
    localSearchValid: survivor.valid,
    exactCert,
  },
  experiment3_autopsy: autopsy,
};

fs.writeFileSync(path.join(RESULTS_DIR, 'experiment_summary.json'), JSON.stringify(summary, null, 2));
console.log('\nSaved results/experiment_summary.json and SVG visualizations.');
