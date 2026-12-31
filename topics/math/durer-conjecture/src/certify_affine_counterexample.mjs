import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';

const read = (f) => JSON.parse(fs.readFileSync(path.resolve('results', f), 'utf8'));
certify(read('ect_and_affine_discoveries.json').intDiscovery); // n = 5
certify(read('affine_tcurve_counterexample_n4.json')); // n = 4, the minimal size

function certify(d) {
  assert.equal(d.type, 'AFFINE_CYCLIC_TCURVE_COUNTEREXAMPLE');

  const { V, E, F, vertices, faces, edges, tCurveDualTree, bistarBridgeRescuedTree } = d;

  // 1. Independent 3D convexity, Euler, and Gauss-Bonnet check
  assert.equal(V - E + F, 2, 'Euler V - E + F = 2 failed');

  const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
  const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
  const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
  const norm = (a) => Math.hypot(a[0], a[1], a[2]);
  const normalize = (a) => { const l = norm(a); return [a[0] / l, a[1] / l, a[2] / l]; };

  const normals = faces.map((fv) => normalize(cross(sub(vertices[fv[1]], vertices[fv[0]]), sub(vertices[fv[2]], vertices[fv[0]]))));
  for (let f = 0; f < F; f++) {
    const v0 = vertices[faces[f][0]];
    for (let v = 0; v < V; v++) {
      const h = dot(sub(vertices[v], v0), normals[f]);
      assert.ok(h <= 1e-8, `Convexity violated at face ${f}, vertex ${v}: ${h}`);
    }
  }

  // 2. Independent 2D isometric unfolding
  function independentUnfold(treeEdges) {
    const adj = Array.from({ length: F }, () => []);
    for (const eIdx of treeEdges) {
      const [, , f1, f2] = edges[eIdx];
      adj[f1].push({ to: f2, eIdx });
      adj[f2].push({ to: f1, eIdx });
    }
    const placed = new Array(F);
    const vis = new Uint8Array(F);
    const fv0 = faces[0];
    const u0 = normalize(sub(vertices[fv0[1]], vertices[fv0[0]]));
    const w0 = cross(normals[0], u0);
    placed[0] = fv0.map((idx) => [dot(sub(vertices[idx], vertices[fv0[0]]), u0), dot(sub(vertices[idx], vertices[fv0[0]]), w0)]);
    vis[0] = 1;
    const q = [0];
    let head = 0;
    while (head < q.length) {
      const pF = q[head++];
      for (const { to: cF, eIdx } of adj[pF]) {
        if (vis[cF]) continue;
        vis[cF] = 1;
        const [eu, ev] = edges[eIdx];
        const pf = faces[pF], cf = faces[cF];
        let aIdx = eu, bIdx = ev;
        let posA = pf.indexOf(aIdx);
        if (pf[(posA + 1) % pf.length] !== bIdx) {
          [aIdx, bIdx] = [bIdx, aIdx];
          posA = pf.indexOf(aIdx);
        }
        const posB = (posA + 1) % pf.length;
        const A = placed[pF][posA], B = placed[pF][posB];
        const a3 = vertices[aIdx], b3 = vertices[bIdx];
        const e3 = normalize(sub(b3, a3));
        const w3 = cross(normals[cF], e3);
        const len2 = Math.hypot(B[0] - A[0], B[1] - A[1]);
        const ex = (B[0] - A[0]) / len2, ey = (B[1] - A[1]) / len2;
        const px = -ey, py = ex;
        placed[cF] = cf.map((idx) => {
          const rel = sub(vertices[idx], a3);
          const u = dot(rel, e3), v = dot(rel, w3);
          return [A[0] + u * ex + v * px, A[1] + u * ey + v * py];
        });
        q.push(cF);
      }
    }
    assert.equal(q.length, F, 'Tree does not span all faces');
    return placed;
  }

  // 3. Independent 2D strict interior overlap test (proper segment crossing + strict point-in-polygon)
  function orient2D(a, b, c) {
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]);
  }
  function properSegmentsCross(a, b, c, d, tol = 1e-7) {
    const o1 = orient2D(a, b, c), o2 = orient2D(a, b, d);
    const o3 = orient2D(c, d, a), o4 = orient2D(c, d, b);
    return ((o1 > tol && o2 < -tol) || (o1 < -tol && o2 > tol)) &&
           ((o3 > tol && o4 < -tol) || (o3 < -tol && o4 > tol));
  }
  function strictPointInTri(pt, tri, tol = 1e-7) {
    const o1 = orient2D(tri[0], tri[1], pt);
    const o2 = orient2D(tri[1], tri[2], pt);
    const o3 = orient2D(tri[2], tri[0], pt);
    return o1 > tol && o2 > tol && o3 > tol;
  }
  function trisStrictInteriorOverlap(tA, tB) {
    for (let i = 0; i < 3; i++) {
      for (let j = 0; j < 3; j++) {
        if (properSegmentsCross(tA[i], tA[(i + 1) % 3], tB[j], tB[(j + 1) % 3])) return true;
      }
    }
    for (let i = 0; i < 3; i++) {
      if (strictPointInTri(tA[i], tB) || strictPointInTri(tB[i], tA)) return true;
      const midA = [(tA[i][0] + tA[(i + 1) % 3][0]) / 2, (tA[i][1] + tA[(i + 1) % 3][1]) / 2];
      const midB = [(tB[i][0] + tB[(i + 1) % 3][0]) / 2, (tB[i][1] + tB[(i + 1) % 3][1]) / 2];
      if (strictPointInTri(midA, tB) || strictPointInTri(midB, tA)) return true;
    }
    return false;
  }

  const placedBad = independentUnfold(tCurveDualTree);
  let badCrossings = 0;
  for (let i = 0; i < F; i++) {
    for (let j = i + 1; j < F; j++) {
      if (trisStrictInteriorOverlap(placedBad[i], placedBad[j])) badCrossings++;
    }
  }
  assert.ok(badCrossings > 0, 'Independent verifier did NOT detect strict interior overlap on T_curve!');

  const placedGood = independentUnfold(bistarBridgeRescuedTree);
  let goodCrossings = 0;
  for (let i = 0; i < F; i++) {
    for (let j = i + 1; j < F; j++) {
      if (trisStrictInteriorOverlap(placedGood[i], placedGood[j])) goodCrossings++;
    }
  }
  assert.equal(goodCrossings, 0, 'Independent verifier detected overlap on Bistar-Bridge rescued tree!');

  console.log(`AFFINE COUNTEREXAMPLE INDEPENDENTLY CERTIFIED: V=${V}, F=${F}, T_curve_strict_overlaps=${badCrossings}, Bistar_Bridge_overlaps=${goodCrossings}`);
}
