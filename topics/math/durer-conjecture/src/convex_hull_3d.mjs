// Robust 3D Convex Hull & Polyhedron Representation

export const vec3 = {
  sub: (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]],
  add: (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]],
  scale: (a, s) => [a[0] * s, a[1] * s, a[2] * s],
  dot: (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2],
  cross: (a, b) => [
    a[1] * b[2] - a[2] * b[1],
    a[2] * b[0] - a[0] * b[2],
    a[0] * b[1] - a[1] * b[0],
  ],
  normSq: (a) => a[0] * a[0] + a[1] * a[1] + a[2] * a[2],
  norm: (a) => Math.hypot(a[0], a[1], a[2]),
  normalize: (a) => {
    const n = Math.hypot(a[0], a[1], a[2]);
    return n > 0 ? [a[0] / n, a[1] / n, a[2] / n] : [0, 0, 0];
  },
  dist: (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1], a[2] - b[2]),
};

function computeFaceNormal(pts, verts) {
  // Newell's method for robust polygon normal
  let nx = 0, ny = 0, nz = 0;
  for (let i = 0; i < verts.length; i++) {
    const a = pts[verts[i]];
    const b = pts[verts[(i + 1) % verts.length]];
    nx += (a[1] - b[1]) * (a[2] + b[2]);
    ny += (a[2] - b[2]) * (a[0] + b[0]);
    nz += (a[0] - b[0]) * (a[1] + b[1]);
  }
  const len = Math.hypot(nx, ny, nz);
  return len > 0 ? [nx / len, ny / len, nz / len] : [0, 0, 0];
}

function computeFaceArea(pts, verts, normal) {
  let sx = 0, sy = 0, sz = 0;
  const v0 = pts[verts[0]];
  for (let i = 1; i < verts.length - 1; i++) {
    const e1 = vec3.sub(pts[verts[i]], v0);
    const e2 = vec3.sub(pts[verts[i + 1]], v0);
    const c = vec3.cross(e1, e2);
    sx += c[0]; sy += c[1]; sz += c[2];
  }
  return 0.5 * Math.abs(sx * normal[0] + sy * normal[1] + sz * normal[2]);
}

function orientTri(pts, a, b, c, interiorPt) {
  const n = vec3.cross(vec3.sub(pts[b], pts[a]), vec3.sub(pts[c], pts[a]));
  if (vec3.dot(n, vec3.sub(interiorPt, pts[a])) > 0) {
    return [a, c, b];
  }
  return [a, b, c];
}

export function convexHull3D(points, { mergeCoplanar = true, eps = 1e-10 } = {}) {
  const n = points.length;
  if (n < 4) throw new Error("Need at least 4 points for 3D convex hull");

  // 1. Find 4 maximally non-coplanar points
  let i0 = 0, i1 = 1;
  let maxD2 = -1;
  for (let i = 0; i < n; i++) {
    for (let j = i + 1; j < n; j++) {
      const d2 = vec3.normSq(vec3.sub(points[i], points[j]));
      if (d2 > maxD2) {
        maxD2 = d2;
        i0 = i;
        i1 = j;
      }
    }
  }
  if (maxD2 < eps * eps) throw new Error("Degenerate point set: all coincident");

  let i2 = -1;
  let maxArea2 = -1;
  const e01 = vec3.sub(points[i1], points[i0]);
  for (let i = 0; i < n; i++) {
    if (i === i0 || i === i1) continue;
    const area2 = vec3.normSq(vec3.cross(e01, vec3.sub(points[i], points[i0])));
    if (area2 > maxArea2) {
      maxArea2 = area2;
      i2 = i;
    }
  }
  if (maxArea2 < eps * eps) throw new Error("Degenerate point set: collinear");

  const planeN = vec3.normalize(vec3.cross(e01, vec3.sub(points[i2], points[i0])));
  let i3 = -1;
  let maxVol = -1;
  for (let i = 0; i < n; i++) {
    if (i === i0 || i === i1 || i === i2) continue;
    const vol = Math.abs(vec3.dot(planeN, vec3.sub(points[i], points[i0])));
    if (vol > maxVol) {
      maxVol = vol;
      i3 = i;
    }
  }
  if (maxVol < eps) throw new Error("Degenerate point set: coplanar");

  const centroid = [
    (points[i0][0] + points[i1][0] + points[i2][0] + points[i3][0]) / 4,
    (points[i0][1] + points[i1][1] + points[i2][1] + points[i3][1]) / 4,
    (points[i0][2] + points[i1][2] + points[i2][2] + points[i3][2]) / 4,
  ];

  // Active triangle faces: array of { verts: [a,b,c], normal }
  const makeTri = (a, b, c) => {
    const verts = orientTri(points, a, b, c, centroid);
    const normal = vec3.normalize(
      vec3.cross(vec3.sub(points[verts[1]], points[verts[0]]), vec3.sub(points[verts[2]], points[verts[0]]))
    );
    return { verts, normal };
  };

  let tris = [
    makeTri(i0, i1, i2),
    makeTri(i0, i1, i3),
    makeTri(i0, i2, i3),
    makeTri(i1, i2, i3),
  ];

  const usedInit = new Set([i0, i1, i2, i3]);

  // 2. Incremental insertion
  for (let pIdx = 0; pIdx < n; pIdx++) {
    if (usedInit.has(pIdx)) continue;
    const p = points[pIdx];

    const visible = new Array(tris.length).fill(false);
    let anyVisible = false;
    for (let f = 0; f < tris.length; f++) {
      const t = tris[f];
      const d = vec3.dot(t.normal, vec3.sub(p, points[t.verts[0]]));
      if (d > eps) {
        visible[f] = true;
        anyVisible = true;
      }
    }
    if (!anyVisible) continue;

    // Collect directed half-edges of visible faces; horizon edges are those whose reverse is not in visible
    const visEdgeSet = new Set();
    const visEdges = [];
    for (let f = 0; f < tris.length; f++) {
      if (!visible[f]) continue;
      const v = tris[f].verts;
      for (let k = 0; k < 3; k++) {
        const a = v[k], b = v[(k + 1) % 3];
        visEdgeSet.add(`${a},${b}`);
        visEdges.push([a, b]);
      }
    }

    const horizon = [];
    for (const [a, b] of visEdges) {
      if (!visEdgeSet.has(`${b},${a}`)) {
        horizon.push([a, b]);
      }
    }

    const nextTris = [];
    for (let f = 0; f < tris.length; f++) {
      if (!visible[f]) nextTris.push(tris[f]);
    }
    for (const [a, b] of horizon) {
      nextTris.push(makeTri(a, b, pIdx));
    }
    tris = nextTris;
  }

  // 3. Merge coplanar triangles if requested
  let rawFaces;
  if (!mergeCoplanar) {
    rawFaces = tris.map((t) => t.verts);
  } else {
    const numT = tris.length;
    const edgeToTri = new Map();
    for (let f = 0; f < numT; f++) {
      const v = tris[f].verts;
      for (let k = 0; k < 3; k++) {
        edgeToTri.set(`${v[k]},${v[(k + 1) % 3]}`, f);
      }
    }

    const parent = Array.from({ length: numT }, (_, i) => i);
    const find = (x) => (parent[x] === x ? x : (parent[x] = find(parent[x])));
    const unite = (x, y) => {
      const rx = find(x), ry = find(y);
      if (rx !== ry) parent[rx] = ry;
    };

    for (let f = 0; f < numT; f++) {
      const v = tris[f].verts;
      for (let k = 0; k < 3; k++) {
        const twin = edgeToTri.get(`${v[(k + 1) % 3]},${v[k]}`);
        if (twin !== undefined && twin > f) {
          if (vec3.dot(tris[f].normal, tris[twin].normal) > 1 - 1e-9) {
            unite(f, twin);
          }
        }
      }
    }

    const groups = new Map();
    for (let f = 0; f < numT; f++) {
      const r = find(f);
      if (!groups.has(r)) groups.set(r, []);
      groups.get(r).push(f);
    }

    rawFaces = [];
    for (const group of groups.values()) {
      if (group.length === 1) {
        rawFaces.push(tris[group[0]].verts);
        continue;
      }
      const inGroup = new Set(group);
      const nextMap = new Map();
      for (const f of group) {
        const v = tris[f].verts;
        for (let k = 0; k < 3; k++) {
          const a = v[k], b = v[(k + 1) % 3];
          const twin = edgeToTri.get(`${b},${a}`);
          if (twin === undefined || !inGroup.has(twin)) {
            nextMap.set(a, b);
          }
        }
      }
      // Trace boundary cycle
      const start = nextMap.keys().next().value;
      const cycle = [start];
      let curr = nextMap.get(start);
      while (curr !== start && cycle.length <= nextMap.size + 1) {
        cycle.push(curr);
        curr = nextMap.get(curr);
      }
      // Remove collinear vertices
      const cleaned = [];
      const m = cycle.length;
      for (let i = 0; i < m; i++) {
        const prev = points[cycle[(i - 1 + m) % m]];
        const currPt = points[cycle[i]];
        const nextPt = points[cycle[(i + 1) % m]];
        const e1 = vec3.normalize(vec3.sub(currPt, prev));
        const e2 = vec3.normalize(vec3.sub(nextPt, currPt));
        if (vec3.norm(vec3.cross(e1, e2)) > 1e-8) {
          cleaned.push(cycle[i]);
        }
      }
      rawFaces.push(cleaned.length >= 3 ? cleaned : cycle);
    }
  }

  return buildPolyhedronFromFaces(points, rawFaces);
}

export function buildPolyhedronFromFaces(points, rawFaces) {
  // Compact vertices to only those referenced
  const usedMap = new Map();
  const vertices = [];
  const faces = rawFaces.map((f) =>
    f.map((oldIdx) => {
      if (!usedMap.has(oldIdx)) {
        usedMap.set(oldIdx, vertices.length);
        vertices.push([...points[oldIdx]]);
      }
      return usedMap.get(oldIdx);
    })
  );

  const F = faces.length;
  const V = vertices.length;
  const normals = faces.map((f) => computeFaceNormal(vertices, f));
  const areas = faces.map((f, i) => computeFaceArea(vertices, f, normals[i]));

  // Build edges & dual adjacency
  const halfEdgeFace = new Map();
  for (let f = 0; f < F; f++) {
    const fv = faces[f];
    for (let k = 0; k < fv.length; k++) {
      const a = fv[k], b = fv[(k + 1) % fv.length];
      halfEdgeFace.set(`${a},${b}`, f);
    }
  }

  const edges = [];
  const edgeMap = new Map();
  const dualAdj = Array.from({ length: F }, () => []);
  const primalAdj = Array.from({ length: V }, () => []);

  for (let f = 0; f < F; f++) {
    const fv = faces[f];
    for (let k = 0; k < fv.length; k++) {
      const a = fv[k], b = fv[(k + 1) % fv.length];
      const u = Math.min(a, b), v = Math.max(a, b);
      const key = `${u},${v}`;
      if (!edgeMap.has(key)) {
        const f2 = halfEdgeFace.get(`${b},${a}`);
        if (f2 === undefined) {
          throw new Error(`Non-manifold edge (${a},${b}) on face ${f}`);
        }
        const dotN = Math.max(-1, Math.min(1, vec3.dot(normals[f], normals[f2])));
        const delta = Math.acos(dotN);
        const length = vec3.dist(vertices[u], vertices[v]);
        const eIdx = edges.length;
        edges.push({ u, v, f1: f, f2, length, delta });
        edgeMap.set(key, eIdx);
        dualAdj[f].push({ to: f2, edgeIdx: eIdx });
        dualAdj[f2].push({ to: f, edgeIdx: eIdx });
        primalAdj[u].push({ to: v, edgeIdx: eIdx });
        primalAdj[v].push({ to: u, edgeIdx: eIdx });
      }
    }
  }

  // Per-vertex Gaussian curvature: 2*pi - sum(interior angles)
  const vertexCurvature = new Array(V).fill(2 * Math.PI);
  for (let f = 0; f < F; f++) {
    const fv = faces[f];
    const m = fv.length;
    for (let k = 0; k < m; k++) {
      const prev = vertices[fv[(k - 1 + m) % m]];
      const curr = vertices[fv[k]];
      const next = vertices[fv[(k + 1) % m]];
      const d1 = vec3.normalize(vec3.sub(prev, curr));
      const d2 = vec3.normalize(vec3.sub(next, curr));
      const ang = Math.acos(Math.max(-1, Math.min(1, vec3.dot(d1, d2))));
      vertexCurvature[fv[k]] -= ang;
    }
  }

  return {
    vertices,
    faces,
    normals,
    areas,
    edges,
    dualAdj,
    primalAdj,
    vertexCurvature,
    V,
    E: edges.length,
    F,
  };
}

export function validatePolyhedron(poly, tol = 1e-7) {
  const { V, E, F, faces, vertices, normals, edges, vertexCurvature } = poly;
  if (V - E + F !== 2) {
    return { ok: false, reason: `Euler failed: V(${V}) - E(${E}) + F(${F}) = ${V - E + F} != 2` };
  }
  const totalCurv = vertexCurvature.reduce((a, b) => a + b, 0);
  if (Math.abs(totalCurv - 4 * Math.PI) > tol) {
    return { ok: false, reason: `Gauss-Bonnet failed: sum(kappa)=${totalCurv} vs 4*pi=${4 * Math.PI}` };
  }
  for (let v = 0; v < V; v++) {
    if (vertexCurvature[v] <= 1e-11) {
      return { ok: false, reason: `Non-positive curvature at v=${v}: ${vertexCurvature[v]}` };
    }
  }
  for (let f = 0; f < F; f++) {
    const v0 = vertices[faces[f][0]];
    const n = normals[f];
    for (let v = 0; v < V; v++) {
      const d = vec3.dot(vec3.sub(vertices[v], v0), n);
      if (d > 1e-7) {
        return { ok: false, reason: `Convexity violated: vertex ${v} is ${d} above face ${f}` };
      }
    }
  }
  if (edges.length !== E) {
    return { ok: false, reason: `Edge count mismatch` };
  }
  return { ok: true };
}
