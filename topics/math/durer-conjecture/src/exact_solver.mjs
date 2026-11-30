// Exact Duplicate-Free Branch-and-Bound Certifier & Kirchhoff Matrix-Tree Counter
import { placeRootFace, unfoldChildFace, computeAABB, polygonsOverlap } from './unfold.mjs';

export function countSpanningTreesKirchhoff(poly) {
  const F = poly.F;
  if (F <= 1) return 1;
  const n = F - 1;
  const L = Array.from({ length: n }, () => new Float64Array(n));
  for (const e of poly.edges) {
    const u = e.f1, v = e.f2;
    if (u < n) L[u][u] += 1;
    if (v < n) L[v][v] += 1;
    if (u < n && v < n) {
      L[u][v] -= 1;
      L[v][u] -= 1;
    }
  }
  // Gaussian elimination for determinant
  let det = 1;
  for (let i = 0; i < n; i++) {
    let pivot = i;
    for (let r = i + 1; r < n; r++) {
      if (Math.abs(L[r][i]) > Math.abs(L[pivot][i])) pivot = r;
    }
    if (Math.abs(L[pivot][i]) < 1e-12) return 0;
    if (pivot !== i) {
      [L[i], L[pivot]] = [L[pivot], L[i]];
      det = -det;
    }
    det *= L[i][i];
    const inv = 1 / L[i][i];
    for (let r = i + 1; r < n; r++) {
      const factor = L[r][i] * inv;
      for (let c = i; c < n; c++) {
        L[r][c] -= factor * L[i][c];
      }
    }
  }
  return Math.round(Math.abs(det));
}

export function exactSolve(
  poly,
  { stopAtFirst = false, maxNodes = 500000, timeLimitMs = 15000, eps = 1e-9 } = {}
) {
  const t0 = performance.now();
  const { F, E, dualAdj } = poly;

  const placed = new Uint8Array(F);
  const placedPolys = new Array(F);
  const aabbs = new Array(F);
  const excluded = new Uint8Array(E);
  const treeEdges = [];

  placed[0] = 1;
  placedPolys[0] = placeRootFace(poly, 0);
  aabbs[0] = computeAABB(placedPolys[0]);
  let placedCount = 1;

  let validCount = 0;
  let firstValidTree = null;
  let nodesVisited = 0;
  let prunedByOverlap = 0;
  let prunedByConnectivity = 0;
  let budgetExceeded = false;

  function allUnplacedReachable() {
    const seen = new Uint8Array(F);
    const q = [];
    for (let f = 0; f < F; f++) {
      if (placed[f]) {
        seen[f] = 1;
        q.push(f);
      }
    }
    let head = 0;
    let reached = q.length;
    while (head < q.length) {
      const u = q[head++];
      for (const { to, edgeIdx } of dualAdj[u]) {
        if (!excluded[edgeIdx] && !seen[to]) {
          seen[to] = 1;
          reached++;
          q.push(to);
        }
      }
    }
    return reached === F;
  }

  function pickFrontierEdge() {
    let bestEdge = -1;
    let bestParent = -1;
    let bestChild = -1;
    let minChildDeg = Infinity;

    for (let u = 0; u < F; u++) {
      if (!placed[u]) continue;
      for (const { to: v, edgeIdx } of dualAdj[u]) {
        if (placed[v] || excluded[edgeIdx]) continue;
        // Count remaining non-excluded degree of v
        let deg = 0;
        for (const nbr of dualAdj[v]) {
          if (!excluded[nbr.edgeIdx]) deg++;
        }
        if (deg < minChildDeg) {
          minChildDeg = deg;
          bestEdge = edgeIdx;
          bestParent = u;
          bestChild = v;
          if (deg <= 1) return { edgeIdx: bestEdge, u: bestParent, v: bestChild };
        }
      }
    }
    return bestEdge >= 0 ? { edgeIdx: bestEdge, u: bestParent, v: bestChild } : null;
  }

  function dfs() {
    if (budgetExceeded) return;
    if (stopAtFirst && validCount > 0) return;

    nodesVisited++;
    if (nodesVisited > maxNodes || (nodesVisited & 1023) === 0 && performance.now() - t0 > timeLimitMs) {
      budgetExceeded = true;
      return;
    }

    if (placedCount === F) {
      validCount++;
      if (!firstValidTree) firstValidTree = [...treeEdges];
      return;
    }

    const frontier = pickFrontierEdge();
    if (!frontier) return;
    const { edgeIdx, u, v } = frontier;

    // Branch 1: Include edgeIdx (unfold v from u)
    const childPoly = unfoldChildFace(poly, u, placedPolys[u], v, edgeIdx);
    const childAABB = computeAABB(childPoly);
    let overlaps = false;
    for (let f = 0; f < F; f++) {
      if (!placed[f]) continue;
      if (polygonsOverlap(childPoly, placedPolys[f], eps, childAABB, aabbs[f]).overlap) {
        overlaps = true;
        break;
      }
    }

    if (!overlaps) {
      placed[v] = 1;
      placedPolys[v] = childPoly;
      aabbs[v] = childAABB;
      placedCount++;
      treeEdges.push(edgeIdx);

      dfs();

      treeEdges.pop();
      placedCount--;
      placed[v] = 0;
    } else {
      prunedByOverlap++;
    }

    if (budgetExceeded || (stopAtFirst && validCount > 0)) return;

    // Branch 2: Exclude edgeIdx
    excluded[edgeIdx] = 1;
    if (allUnplacedReachable()) {
      dfs();
    } else {
      prunedByConnectivity++;
    }
    excluded[edgeIdx] = 0;
  }

  dfs();

  const elapsedMs = performance.now() - t0;
  let status = 'EXHAUSTED';
  if (stopAtFirst && validCount > 0) status = 'FOUND';
  else if (budgetExceeded) status = 'BUDGET_EXCEEDED';

  return {
    status,
    validCount,
    firstValidTree,
    nodesVisited,
    prunedByOverlap,
    prunedByConnectivity,
    elapsedMs,
  };
}

export function collectAllValidTrees(
  poly,
  { maxTrees = 50000, maxNodes = 400000, timeLimitMs = 5000, eps = 1e-9 } = {}
) {
  const t0 = performance.now();
  const { F, E, dualAdj } = poly;

  const placed = new Uint8Array(F);
  const placedPolys = new Array(F);
  const aabbs = new Array(F);
  const excluded = new Uint8Array(E);
  const treeEdges = [];

  placed[0] = 1;
  placedPolys[0] = placeRootFace(poly, 0);
  aabbs[0] = computeAABB(placedPolys[0]);
  let placedCount = 1;

  const trees = [];
  let nodesVisited = 0;
  let budgetExceeded = false;

  function allUnplacedReachable() {
    const seen = new Uint8Array(F);
    const q = [];
    for (let f = 0; f < F; f++) {
      if (placed[f]) {
        seen[f] = 1;
        q.push(f);
      }
    }
    let head = 0;
    let reached = q.length;
    while (head < q.length) {
      const u = q[head++];
      for (const { to, edgeIdx } of dualAdj[u]) {
        if (!excluded[edgeIdx] && !seen[to]) {
          seen[to] = 1;
          reached++;
          q.push(to);
        }
      }
    }
    return reached === F;
  }

  function pickFrontierEdge() {
    let bestEdge = -1;
    let bestParent = -1;
    let bestChild = -1;
    let minChildDeg = Infinity;

    for (let u = 0; u < F; u++) {
      if (!placed[u]) continue;
      for (const { to: v, edgeIdx } of dualAdj[u]) {
        if (placed[v] || excluded[edgeIdx]) continue;
        let deg = 0;
        for (const nbr of dualAdj[v]) {
          if (!excluded[nbr.edgeIdx]) deg++;
        }
        if (deg < minChildDeg) {
          minChildDeg = deg;
          bestEdge = edgeIdx;
          bestParent = u;
          bestChild = v;
          if (deg <= 1) return { edgeIdx: bestEdge, u: bestParent, v: bestChild };
        }
      }
    }
    return bestEdge >= 0 ? { edgeIdx: bestEdge, u: bestParent, v: bestChild } : null;
  }

  function dfs() {
    if (budgetExceeded) return;
    nodesVisited++;
    if (
      nodesVisited > maxNodes ||
      trees.length >= maxTrees ||
      ((nodesVisited & 1023) === 0 && performance.now() - t0 > timeLimitMs)
    ) {
      budgetExceeded = true;
      return;
    }

    if (placedCount === F) {
      trees.push([...treeEdges].sort((a, b) => a - b));
      return;
    }

    const frontier = pickFrontierEdge();
    if (!frontier) return;
    const { edgeIdx, u, v } = frontier;

    const childPoly = unfoldChildFace(poly, u, placedPolys[u], v, edgeIdx);
    const childAABB = computeAABB(childPoly);
    let overlaps = false;
    for (let f = 0; f < F; f++) {
      if (!placed[f]) continue;
      if (polygonsOverlap(childPoly, placedPolys[f], eps, childAABB, aabbs[f]).overlap) {
        overlaps = true;
        break;
      }
    }

    if (!overlaps) {
      placed[v] = 1;
      placedPolys[v] = childPoly;
      aabbs[v] = childAABB;
      placedCount++;
      treeEdges.push(edgeIdx);
      dfs();
      treeEdges.pop();
      placedCount--;
      placed[v] = 0;
    }

    if (budgetExceeded) return;

    excluded[edgeIdx] = 1;
    if (allUnplacedReachable()) {
      dfs();
    }
    excluded[edgeIdx] = 0;
  }

  dfs();
  return {
    status: budgetExceeded ? 'BUDGET_EXCEEDED' : 'EXHAUSTED',
    trees,
    nodesVisited,
    elapsedMs: performance.now() - t0,
  };
}
