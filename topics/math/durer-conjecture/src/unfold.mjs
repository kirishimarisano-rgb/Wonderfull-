// Exact Isometric 2D Unfolding, SAT Overlap Engine, and SVG Renderer
import { vec3 } from './convex_hull_3d.mjs';

export function unfoldChildFace(poly, parentFaceIdx, parentPoly2D, childFaceIdx, edgeIdx) {
  const { vertices, faces, normals, edges } = poly;
  const e = edges[edgeIdx];
  const pf = faces[parentFaceIdx];
  const cf = faces[childFaceIdx];

  // Find directed edge a -> b in CCW order on parentFace
  let aIdx = e.u, bIdx = e.v;
  let posA = pf.indexOf(aIdx);
  if (pf[(posA + 1) % pf.length] !== bIdx) {
    // Swap so aIdx -> bIdx is CCW on parentFace
    [aIdx, bIdx] = [bIdx, aIdx];
    posA = pf.indexOf(aIdx);
  }
  const posB = (posA + 1) % pf.length;

  const A = parentPoly2D[posA];
  const B = parentPoly2D[posB];
  const a3 = vertices[aIdx];
  const b3 = vertices[bIdx];

  const e3D = vec3.normalize(vec3.sub(b3, a3));
  const w3D = vec3.cross(normals[childFaceIdx], e3D);

  const dx = B[0] - A[0];
  const dy = B[1] - A[1];
  const len2 = Math.hypot(dx, dy);
  const e2Dx = dx / len2;
  const e2Dy = dy / len2;
  const p2Dx = -e2Dy;
  const p2Dy = e2Dx;

  const child2D = new Array(cf.length);
  for (let i = 0; i < cf.length; i++) {
    const p3 = vertices[cf[i]];
    const rel = vec3.sub(p3, a3);
    const u = vec3.dot(rel, e3D);
    const v = vec3.dot(rel, w3D);
    child2D[i] = [A[0] + u * e2Dx + v * p2Dx, A[1] + u * e2Dy + v * p2Dy];
  }
  return child2D;
}

export function placeRootFace(poly, rootFace = 0) {
  const { vertices, faces, normals } = poly;
  const fv = faces[rootFace];
  const v0 = vertices[fv[0]];
  const v1 = vertices[fv[1]];
  const u0 = vec3.normalize(vec3.sub(v1, v0));
  const w0 = vec3.cross(normals[rootFace], u0);

  return fv.map((idx) => {
    const rel = vec3.sub(vertices[idx], v0);
    return [vec3.dot(rel, u0), vec3.dot(rel, w0)];
  });
}

export function unfoldTree(poly, treeEdges, rootFace = 0) {
  const F = poly.F;
  if (treeEdges.length !== F - 1) {
    throw new Error(`Expected ${F - 1} tree edges, got ${treeEdges.length}`);
  }
  const treeAdj = Array.from({ length: F }, () => []);
  for (const eIdx of treeEdges) {
    const e = poly.edges[eIdx];
    treeAdj[e.f1].push({ to: e.f2, edgeIdx: eIdx });
    treeAdj[e.f2].push({ to: e.f1, edgeIdx: eIdx });
  }

  const placedFaces = new Array(F);
  const visited = new Uint8Array(F);
  placedFaces[rootFace] = placeRootFace(poly, rootFace);
  visited[rootFace] = 1;

  const queue = [rootFace];
  let head = 0;
  while (head < queue.length) {
    const u = queue[head++];
    for (const { to, edgeIdx } of treeAdj[u]) {
      if (!visited[to]) {
        visited[to] = 1;
        placedFaces[to] = unfoldChildFace(poly, u, placedFaces[u], to, edgeIdx);
        queue.push(to);
      }
    }
  }
  if (queue.length !== F) {
    throw new Error(`Tree edges do not span all ${F} faces (reached ${queue.length})`);
  }
  return placedFaces;
}

export function computeAABB(poly2D) {
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
  for (let i = 0; i < poly2D.length; i++) {
    const [x, y] = poly2D[i];
    if (x < minX) minX = x;
    if (y < minY) minY = y;
    if (x > maxX) maxX = x;
    if (y > maxY) maxY = y;
  }
  return [minX, minY, maxX, maxY];
}

export function polygonsOverlap(polyA, polyB, eps = 1e-9, aabbA = null, aabbB = null) {
  if (aabbA && aabbB) {
    if (
      aabbA[2] <= aabbB[0] + eps ||
      aabbB[2] <= aabbA[0] + eps ||
      aabbA[3] <= aabbB[1] + eps ||
      aabbB[3] <= aabbA[1] + eps
    ) {
      return { overlap: false, penetration: 0, borderline: false };
    }
  }

  let minPenetration = Infinity;
  const polys = [polyA, polyB];
  for (let p = 0; p < 2; p++) {
    const pts = polys[p];
    const m = pts.length;
    for (let i = 0; i < m; i++) {
      const a = pts[i];
      const b = pts[(i + 1) % m];
      const ex = b[0] - a[0];
      const ey = b[1] - a[1];
      const len = Math.hypot(ex, ey);
      if (len === 0) continue;
      const nx = -ey / len;
      const ny = ex / len;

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

      const pen = Math.min(maxA, maxB) - Math.max(minA, minB);
      if (pen <= eps) {
        return { overlap: false, penetration: pen, borderline: Math.abs(pen) <= 1e-7 };
      }
      if (pen < minPenetration) minPenetration = pen;
    }
  }

  return {
    overlap: true,
    penetration: minPenetration,
    borderline: Math.abs(minPenetration) <= 1e-7,
  };
}

export function checkUnfolding(placedFaces, eps = 1e-9) {
  const F = placedFaces.length;
  const aabbs = placedFaces.map(computeAABB);
  const overlapPairs = [];
  const borderlinePairs = [];
  let totalPenetration = 0;
  let maxPenetration = 0;

  for (let i = 0; i < F; i++) {
    for (let j = i + 1; j < F; j++) {
      const res = polygonsOverlap(placedFaces[i], placedFaces[j], eps, aabbs[i], aabbs[j]);
      if (res.overlap) {
        overlapPairs.push([i, j, res.penetration]);
        totalPenetration += res.penetration;
        if (res.penetration > maxPenetration) maxPenetration = res.penetration;
      }
      if (res.borderline) {
        borderlinePairs.push([i, j, res.penetration]);
      }
    }
  }

  return {
    valid: overlapPairs.length === 0,
    overlapPairs,
    totalPenetration,
    maxPenetration,
    borderlinePairs,
  };
}

export function renderNetSVG(placedFaces, treeEdges, poly, { overlapPairs = [], title = 'Polyhedron Net' } = {}) {
  let minX = Infinity, minY = Infinity, maxX = -Infinity, maxY = -Infinity;
  for (const pf of placedFaces) {
    for (const [x, y] of pf) {
      if (x < minX) minX = x;
      if (y < minY) minY = y;
      if (x > maxX) maxX = x;
      if (y > maxY) maxY = y;
    }
  }
  const w = maxX - minX || 1;
  const h = maxY - minY || 1;
  const pad = Math.max(w, h) * 0.08;
  const vx = minX - pad, vy = minY - pad, vw = w + 2 * pad, vh = h + 2 * pad;
  const strokeW = Math.max(vw, vh) * 0.003;

  const overlappingFaces = new Set();
  for (const [i, j] of overlapPairs) {
    overlappingFaces.add(i);
    overlappingFaces.add(j);
  }

  const lines = [];
  lines.push(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="${vx.toFixed(4)} ${vy.toFixed(4)} ${vw.toFixed(4)} ${vh.toFixed(4)}" width="900" height="700" style="background:#0f172a;font-family:sans-serif">`);
  lines.push(`<title>${title}</title>`);

  for (let f = 0; f < placedFaces.length; f++) {
    const pts = placedFaces[f].map(([x, y]) => `${x.toFixed(5)},${y.toFixed(5)}`).join(' ');
    const isOver = overlappingFaces.has(f);
    const fill = isOver ? 'rgba(239, 68, 68, 0.38)' : 'rgba(56, 189, 248, 0.25)';
    const stroke = isOver ? '#f87171' : '#38bdf8';
    lines.push(`<polygon points="${pts}" fill="${fill}" stroke="${stroke}" stroke-width="${strokeW.toFixed(5)}" stroke-linejoin="round"/>`);
  }

  lines.push(`</svg>`);
  return lines.join('\n');
}
