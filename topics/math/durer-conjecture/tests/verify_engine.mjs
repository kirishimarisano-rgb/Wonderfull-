import assert from 'node:assert/strict';
import { validatePolyhedron, vec3 } from '../src/convex_hull_3d.mjs';
import { unfoldTree, polygonsOverlap, checkUnfolding } from '../src/unfold.mjs';
import {
  tetrahedron,
  cube,
  octahedron,
  triangularPrism,
  icosahedron,
  dodecahedron,
  antiprism,
  twistedStackedAntiprism,
  flatCappedSpindle,
  needlePolyhedron,
  barvinokGhomiInspiredDome,
  randomSphereHull,
  randomEllipsoidHull,
} from '../src/families.mjs';
import { countSpanningTreesKirchhoff, exactSolve } from '../src/exact_solver.mjs';
import { randomSpanningTree, evaluateTree } from '../src/heuristics.mjs';

function area2D(poly2D) {
  let s = 0;
  for (let i = 0; i < poly2D.length; i++) {
    const [x1, y1] = poly2D[i];
    const [x2, y2] = poly2D[(i + 1) % poly2D.length];
    s += x1 * y2 - x2 * y1;
  }
  return 0.5 * s;
}

console.log('1. Validating standard & adversarial polyhedra...');
const solids = [
  ['tetrahedron', tetrahedron()],
  ['cube', cube()],
  ['octahedron', octahedron()],
  ['triangularPrism', triangularPrism()],
  ['icosahedron', icosahedron()],
  ['dodecahedron', dodecahedron()],
  ['antiprism(5)', antiprism(5)],
  ['twistedStackedAntiprism', twistedStackedAntiprism(5, 4)],
  ['flatCappedSpindle', flatCappedSpindle(6)],
  ['needlePolyhedron', needlePolyhedron(16, 15, 42)],
  ['barvinokGhomiInspiredDome', barvinokGhomiInspiredDome(8)],
  ['randomSphereHull', randomSphereHull(12, 7)],
  ['randomEllipsoidHull', randomEllipsoidHull(14, 1, 2.5, 8, 9)],
];

for (const [name, poly] of solids) {
  const v = validatePolyhedron(poly);
  assert.ok(v.ok, `${name} failed validation: ${v.reason}`);
}
console.log(`   All ${solids.length} polyhedra passed Euler, Gauss-Bonnet, manifold, and convexity checks.`);

console.log('2. Checking exact spanning tree counts (Kirchhoff vs Exact Solver)...');
const expectedCounts = [
  ['tetrahedron', tetrahedron(), 16],
  ['triangularPrism', triangularPrism(), 75],
  ['cube', cube(), 384],
  ['octahedron', octahedron(), 384],
];

for (const [name, poly, expected] of expectedCounts) {
  const kCount = countSpanningTreesKirchhoff(poly);
  assert.equal(kCount, expected, `${name} Kirchhoff count ${kCount} !== ${expected}`);
  const ex = exactSolve(poly, { stopAtFirst: false, maxNodes: 500000, timeLimitMs: 10000 });
  assert.equal(ex.status, 'EXHAUSTED', `${name} exactSolve did not exhaust`);
  assert.equal(ex.validCount, expected, `${name} exact validCount ${ex.validCount} !== ${expected}`);
  console.log(`   ${name}: Kirchhoff=${kCount}, ExactValid=${ex.validCount} (nodes=${ex.nodesVisited}, ${ex.elapsedMs.toFixed(1)}ms)`);
}

console.log('3. Checking isometric preservation (< 1e-11) on unfolded faces...');
for (const [name, poly] of solids) {
  const tree = randomSpanningTree(poly);
  const placed = unfoldTree(poly, tree, 0);
  for (let f = 0; f < poly.F; f++) {
    const fv = poly.faces[f];
    const p2 = placed[f];
    const a2 = area2D(p2);
    assert.ok(a2 > 0, `${name} face ${f} has non-positive 2D area ${a2}`);
    assert.ok(Math.abs(a2 - poly.areas[f]) < 1e-10, `${name} face ${f} area mismatch: ${a2} vs ${poly.areas[f]}`);
    for (let k = 0; k < fv.length; k++) {
      const len3 = vec3.dist(poly.vertices[fv[k]], poly.vertices[fv[(k + 1) % fv.length]]);
      const len2 = Math.hypot(
        p2[k][0] - p2[(k + 1) % fv.length][0],
        p2[k][1] - p2[(k + 1) % fv.length][1]
      );
      assert.ok(Math.abs(len3 - len2) < 1e-11, `${name} face ${f} edge ${k} length error: ${Math.abs(len3 - len2)}`);
    }
  }
}
console.log('   All unfolded faces preserve edge lengths (< 1e-11) and positive areas.');

console.log('4. Checking SAT overlap detection...');
const sqA = [[0, 0], [1, 0], [1, 1], [0, 1]];
const sqB_touch = [[1, 0], [2, 0], [2, 1], [1, 1]];
const sqC_overlap = [[0.5, 0.5], [1.5, 0.5], [1.5, 1.5], [0.5, 1.5]];
assert.equal(polygonsOverlap(sqA, sqB_touch).overlap, false, 'Touching squares should not overlap');
assert.equal(polygonsOverlap(sqA, sqC_overlap).overlap, true, 'Overlapping squares must be detected');

// Check that a high-aspect-ratio needle produces overlapping random unfoldings
const needle = needlePolyhedron(18, 20, 123);
let foundOverlap = false;
for (let i = 0; i < 30; i++) {
  const ev = evaluateTree(needle, randomSpanningTree(needle));
  if (!ev.valid) {
    foundOverlap = true;
    break;
  }
}
assert.ok(foundOverlap, 'Expected at least one overlapping random unfolding on needle(18, 20)');
console.log('   SAT overlap and needle overlap checks passed.');
console.log('ALL VERIFICATION TESTS PASSED.');
