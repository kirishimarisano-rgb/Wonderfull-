// Unfolding Heuristics, Uniform Spanning Tree Sampling, and Local Search
import { vec3, buildPolyhedronFromFaces } from './convex_hull_3d.mjs';
import { unfoldTree, checkUnfolding } from './unfold.mjs';

function kruskalDual(poly, edgeWeights, ascending = true) {
  const { F, E, edges } = poly;
  const order = Array.from({ length: E }, (_, i) => i).sort((a, b) =>
    ascending ? edgeWeights[a] - edgeWeights[b] : edgeWeights[b] - edgeWeights[a]
  );
  const parent = Array.from({ length: F }, (_, i) => i);
  const find = (x) => (parent[x] === x ? x : (parent[x] = find(parent[x])));
  const tree = [];
  for (const eIdx of order) {
    const { f1, f2 } = edges[eIdx];
    const r1 = find(f1), r2 = find(f2);
    if (r1 !== r2) {
      parent[r1] = r2;
      tree.push(eIdx);
      if (tree.length === F - 1) break;
    }
  }
  return tree;
}

function kruskalPrimalComplement(poly, primalWeights, ascending = true) {
  const { V, E, edges } = poly;
  const order = Array.from({ length: E }, (_, i) => i).sort((a, b) =>
    ascending ? primalWeights[a] - primalWeights[b] : primalWeights[b] - primalWeights[a]
  );
  const parent = Array.from({ length: V }, (_, i) => i);
  const find = (x) => (parent[x] === x ? x : (parent[x] = find(parent[x])));
  const inPrimalTree = new Uint8Array(E);
  let count = 0;
  for (const eIdx of order) {
    const { u, v } = edges[eIdx];
    const r1 = find(u), r2 = find(v);
    if (r1 !== r2) {
      parent[r1] = r2;
      inPrimalTree[eIdx] = 1;
      count++;
      if (count === V - 1) break;
    }
  }
  const dualTree = [];
  for (let i = 0; i < E; i++) {
    if (!inPrimalTree[i]) dualTree.push(i);
  }
  return dualTree;
}

// 1. Exact Uniform Spanning Tree via Wilson's Algorithm on G*
export function randomSpanningTree(poly, rng = Math.random) {
  const { F, dualAdj } = poly;
  const inTree = new Uint8Array(F);
  inTree[0] = 1;
  const nextNode = new Int32Array(F).fill(-1);
  const nextEdge = new Int32Array(F).fill(-1);

  for (let start = 1; start < F; start++) {
    if (inTree[start]) continue;
    let curr = start;
    while (!inTree[curr]) {
      const nbrs = dualAdj[curr];
      const pick = nbrs[Math.floor(rng() * nbrs.length)];
      nextNode[curr] = pick.to;
      nextEdge[curr] = pick.edgeIdx;
      curr = pick.to;
    }
    curr = start;
    while (!inTree[curr]) {
      inTree[curr] = 1;
      curr = nextNode[curr];
    }
  }

  const tree = [];
  for (let f = 1; f < F; f++) {
    if (nextEdge[f] >= 0) tree.push(nextEdge[f]);
  }
  return tree;
}

export function evaluateTree(poly, treeEdges, eps = 1e-9) {
  const placed = unfoldTree(poly, treeEdges, 0);
  const res = checkUnfolding(placed, eps);
  return { treeEdges, placed, ...res };
}

// 2. Steepest-Edge Unfolding (Schlickenrieder 1997)
export function steepestEdgeUnfolding(poly, dir) {
  const c = vec3.normalize(dir);
  const { V, E, vertices, primalAdj } = poly;
  const heights = vertices.map((v) => vec3.dot(v, c));

  let topV = 0;
  for (let v = 1; v < V; v++) {
    if (heights[v] > heights[topV]) topV = v;
  }

  const inCut = new Uint8Array(E);
  let cutCount = 0;
  for (let v = 0; v < V; v++) {
    if (v === topV) continue;
    let bestE = -1;
    let bestSlope = -Infinity;
    for (const { to, edgeIdx } of primalAdj[v]) {
      const diff = vec3.sub(vertices[to], vertices[v]);
      const len = vec3.norm(diff);
      if (len === 0) continue;
      const slope = vec3.dot(diff, c) / len;
      if (slope > bestSlope) {
        bestSlope = slope;
        bestE = edgeIdx;
      }
    }
    if (bestE >= 0 && !inCut[bestE]) {
      inCut[bestE] = 1;
      cutCount++;
    }
  }

  if (cutCount !== V - 1) return null; // degenerate tie
  const dualTree = [];
  for (let i = 0; i < E; i++) {
    if (!inCut[i]) dualTree.push(i);
  }
  return dualTree.length === poly.F - 1 ? dualTree : null;
}

export function fibonacciDirections(numDirs = 60) {
  const dirs = [];
  const goldenAngle = Math.PI * (3 - Math.sqrt(5));
  for (let i = 0; i < numDirs; i++) {
    const y = 1 - (i / (numDirs - 1)) * 2;
    const r = Math.sqrt(Math.max(0, 1 - y * y));
    const theta = goldenAngle * i;
    dirs.push([Math.cos(theta) * r, y, Math.sin(theta) * r]);
  }
  return dirs;
}

export function multiDirSteepestEdge(poly, numDirs = 60) {
  const dirs = fibonacciDirections(numDirs);
  let best = null;
  for (const d of dirs) {
    const tree = steepestEdgeUnfolding(poly, d);
    if (!tree) continue;
    const ev = evaluateTree(poly, tree);
    if (ev.valid) return ev;
    if (!best || ev.totalPenetration < best.totalPenetration) best = ev;
  }
  return best;
}

// 3. Flat-Spanning Tree (MST minimizing exterior dihedral angle)
export function flatSpanningTree(poly) {
  return kruskalDual(poly, poly.edges.map((e) => e.delta), true);
}

// 4. Sharp-Spanning Tree (MaxST maximizing exterior dihedral angle)
export function sharpSpanningTree(poly) {
  return kruskalDual(poly, poly.edges.map((e) => e.delta), false);
}

// 5. Longest / Shortest Edge Hinge Trees
export function longestEdgeHingeTree(poly) {
  return kruskalDual(poly, poly.edges.map((e) => e.length), false);
}

export function shortestEdgeHingeTree(poly) {
  return kruskalDual(poly, poly.edges.map((e) => e.length), true);
}

// 6. BFS Dual Tree
export function bfsDualTree(poly, rootFace = 0) {
  const { F, dualAdj } = poly;
  const visited = new Uint8Array(F);
  visited[rootFace] = 1;
  const queue = [rootFace];
  const tree = [];
  let head = 0;
  while (head < queue.length) {
    const u = queue[head++];
    for (const { to, edgeIdx } of dualAdj[u]) {
      if (!visited[to]) {
        visited[to] = 1;
        tree.push(edgeIdx);
        queue.push(to);
      }
    }
  }
  return tree;
}

export function bestBfsDualTree(poly) {
  let best = null;
  for (let r = 0; r < poly.F; r++) {
    const ev = evaluateTree(poly, bfsDualTree(poly, r));
    if (ev.valid) return ev;
    if (!best || ev.totalPenetration < best.totalPenetration) best = ev;
  }
  return best;
}

// 7. Curvature-Leaf Cut Tree (novel: high-curvature vertices prefer being leaves of primal cut tree T)
export function curvatureLeafCutTree(poly) {
  const { edges, vertexCurvature } = poly;
  const weights = edges.map((e) => Math.max(vertexCurvature[e.u], vertexCurvature[e.v]));
  return kruskalPrimalComplement(poly, weights, true);
}

// 8. Ghomi Affine Pullback (stretch P along u by lambda, compute steepest-edge / flat-spanning, pull back)
export function ghomiAffinePullback(poly, numDirs = 30, stretch = 20) {
  const dirs = fibonacciDirections(numDirs);
  let best = null;
  for (const u of dirs) {
    // Affine map: p -> p + (stretch - 1) * (p . u) * u
    const stretchedPts = poly.vertices.map((p) => {
      const d = vec3.dot(p, u);
      return vec3.add(p, vec3.scale(u, (stretch - 1) * d));
    });
    const stretchedPoly = buildPolyhedronFromFaces(stretchedPts, poly.faces);

    const candidates = [
      steepestEdgeUnfolding(stretchedPoly, u),
      flatSpanningTree(stretchedPoly),
    ];
    for (const tree of candidates) {
      if (!tree) continue;
      const ev = evaluateTree(poly, tree);
      if (ev.valid) return ev;
      if (!best || ev.totalPenetration < best.totalPenetration) best = ev;
    }
  }
  return best;
}

// 9. Simulated Annealing Cut-and-Link Local Search on Spanning Trees
export function treeLocalSearch(poly, { maxSteps = 2000, restarts = 4, rng = Math.random } = {}) {
  const { F, E, edges, dualAdj } = poly;
  let globalBest = null;

  for (let r = 0; r < restarts; r++) {
    let currTree = r === 0 ? flatSpanningTree(poly) : randomSpanningTree(poly, rng);
    let currEv = evaluateTree(poly, currTree);
    if (currEv.valid) return currEv;
    if (!globalBest || currEv.totalPenetration < globalBest.totalPenetration) {
      globalBest = currEv;
    }

    const inTree = new Uint8Array(E);
    for (const e of currTree) inTree[e] = 1;

    for (let step = 0; step < maxSteps; step++) {
      // Pick a random non-tree edge to add, creating a cycle; remove a random edge on that cycle
      const nonTree = [];
      for (let e = 0; e < E; e++) if (!inTree[e]) nonTree.push(e);
      if (nonTree.length === 0) break;

      const addE = nonTree[Math.floor(rng() * nonTree.length)];
      const { f1, f2 } = edges[addE];

      // BFS in current tree from f1 to f2 to find the cycle edges
      const parentFace = new Int32Array(F).fill(-1);
      const parentEdge = new Int32Array(F).fill(-1);
      parentFace[f1] = f1;
      const q = [f1];
      let head = 0;
      let found = false;
      while (head < q.length && !found) {
        const u = q[head++];
        for (const { to, edgeIdx } of dualAdj[u]) {
          if (inTree[edgeIdx] && parentFace[to] === -1) {
            parentFace[to] = u;
            parentEdge[to] = edgeIdx;
            if (to === f2) {
              found = true;
              break;
            }
            q.push(to);
          }
        }
      }

      const cycleEdges = [];
      let cur = f2;
      while (cur !== f1) {
        cycleEdges.push(parentEdge[cur]);
        cur = parentFace[cur];
      }

      const remE = cycleEdges[Math.floor(rng() * cycleEdges.length)];
      const nextTree = currTree.filter((e) => e !== remE);
      nextTree.push(addE);

      const nextEv = evaluateTree(poly, nextTree);
      if (nextEv.valid) return nextEv;

      const temp = 0.05 * Math.pow(0.001, step / maxSteps);
      const delta = nextEv.totalPenetration - currEv.totalPenetration;
      if (delta <= 0 || rng() < Math.exp(-delta / Math.max(1e-9, temp))) {
        inTree[remE] = 0;
        inTree[addE] = 1;
        currTree = nextTree;
        currEv = nextEv;
        if (currEv.totalPenetration < globalBest.totalPenetration) {
          globalBest = currEv;
        }
      }
    }
  }
  return globalBest;
}
