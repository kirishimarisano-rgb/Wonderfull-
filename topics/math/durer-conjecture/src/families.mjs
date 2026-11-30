// Standard & Adversarial Convex Polyhedron Family Generators
import { convexHull3D } from './convex_hull_3d.mjs';

export function mulberry32(seed) {
  let a = seed >>> 0;
  return function () {
    a |= 0;
    a = (a + 0x6d2b79f5) | 0;
    let t = Math.imul(a ^ (a >>> 15), 1 | a);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

export function tetrahedron() {
  return convexHull3D([
    [1, 1, 1],
    [1, -1, -1],
    [-1, 1, -1],
    [-1, -1, 1],
  ]);
}

export function cube() {
  const pts = [];
  for (const x of [-1, 1]) {
    for (const y of [-1, 1]) {
      for (const z of [-1, 1]) {
        pts.push([x, y, z]);
      }
    }
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

export function octahedron() {
  return convexHull3D([
    [1, 0, 0], [-1, 0, 0],
    [0, 1, 0], [0, -1, 0],
    [0, 0, 1], [0, 0, -1],
  ]);
}

export function triangularPrism(h = 1.5) {
  const pts = [];
  for (let i = 0; i < 3; i++) {
    const a = (2 * Math.PI * i) / 3;
    pts.push([Math.cos(a), Math.sin(a), -h / 2]);
    pts.push([Math.cos(a), Math.sin(a), h / 2]);
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

export function icosahedron() {
  const phi = (1 + Math.sqrt(5)) / 2;
  const pts = [
    [-1, phi, 0], [1, phi, 0], [-1, -phi, 0], [1, -phi, 0],
    [0, -1, phi], [0, 1, phi], [0, -1, -phi], [0, 1, -phi],
    [phi, 0, -1], [phi, 0, 1], [-phi, 0, -1], [-phi, 0, 1],
  ];
  return convexHull3D(pts, { mergeCoplanar: true });
}

export function dodecahedron() {
  const phi = (1 + Math.sqrt(5)) / 2;
  const invPhi = 1 / phi;
  const pts = [];
  for (const x of [-1, 1]) {
    for (const y of [-1, 1]) {
      for (const z of [-1, 1]) pts.push([x, y, z]);
    }
  }
  for (const s1 of [-1, 1]) {
    for (const s2 of [-1, 1]) {
      pts.push([0, s1 * invPhi, s2 * phi]);
      pts.push([s1 * invPhi, s2 * phi, 0]);
      pts.push([s1 * phi, 0, s2 * invPhi]);
    }
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

export function antiprism(n = 5, height = 1.0, twist = null) {
  const tw = twist !== null ? twist : Math.PI / n;
  const pts = [];
  for (let i = 0; i < n; i++) {
    const a = (2 * Math.PI * i) / n;
    pts.push([Math.cos(a), Math.sin(a), -height / 2]);
    pts.push([Math.cos(a + tw), Math.sin(a + tw), height / 2]);
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

// Adversarial Family 1: Twisted Stacked Antiprism / Helical Tower (Schlickenrieder-style)
export function twistedStackedAntiprism(k = 5, layers = 4, { height = 4.0, twistPerLayer = 0.55, bulge = 0.25 } = {}) {
  const pts = [];
  for (let l = 0; l < layers; l++) {
    const t = layers === 1 ? 0.5 : l / (layers - 1);
    const z = (t - 0.5) * height;
    // Convex profile: r(t) = 1 - bulge * (2t - 1)^2
    const r = 1.0 - bulge * (2 * t - 1) * (2 * t - 1);
    const phase = l * twistPerLayer;
    for (let i = 0; i < k; i++) {
      const a = (2 * Math.PI * i) / k + phase;
      pts.push([r * Math.cos(a), r * Math.sin(a), z]);
    }
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

// Adversarial Family 2: Flat-Capped Tilted Spindle (notorious for breaking Steepest-Edge & Flat-Spanning)
export function flatCappedSpindle(n = 6, { capRadius = 0.35, bodyRadius = 1.0, height = 6.0, capTilt = 0.35, twist = 0.45 } = {}) {
  const pts = [];
  for (let i = 0; i < n; i++) {
    const a = (2 * Math.PI * i) / n;
    // Bottom cap (tilted)
    const xb = capRadius * Math.cos(a);
    const yb = capRadius * Math.sin(a);
    pts.push([xb, yb, -height / 2 + capTilt * xb]);

    // Middle ring
    pts.push([bodyRadius * Math.cos(a + twist * 0.5), bodyRadius * Math.sin(a + twist * 0.5), 0]);

    // Top cap (oppositely tilted)
    const xt = capRadius * Math.cos(a + twist);
    const yt = capRadius * Math.sin(a + twist);
    pts.push([xt, yt, height / 2 - capTilt * xt]);
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

// Adversarial Family 3: High-Aspect-Ratio Needle Polyhedron
export function needlePolyhedron(n = 16, aspectRatio = 15.0, seed = 42) {
  const rng = mulberry32(seed);
  const pts = [[0, 0, aspectRatio], [0, 0, -aspectRatio]];
  for (let i = 0; i < n - 2; i++) {
    const z = (rng() * 2 - 1) * 0.92;
    const r = Math.sqrt(Math.max(0.01, 1 - z * z));
    const theta = rng() * 2 * Math.PI;
    pts.push([r * Math.cos(theta), r * Math.sin(theta), z * aspectRatio]);
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

// Adversarial Family 4: Barvinok-Ghomi-Inspired Spiral Curvature Dome
export function barvinokGhomiInspiredDome(n = 8, { spiralTurns = 1.4, pinch = 0.15, height = 2.5 } = {}) {
  const pts = [];
  const rings = 3;
  for (let rIdx = 0; rIdx < rings; rIdx++) {
    const t = rIdx / (rings - 1);
    const z = (t - 0.5) * height;
    const rad = Math.sqrt(Math.max(0.08, 1 - 0.75 * (2 * t - 1) * (2 * t - 1)));
    const phase = t * spiralTurns * Math.PI;
    for (let i = 0; i < n; i++) {
      const a = (2 * Math.PI * i) / n + phase;
      const modR = rad * (1 - pinch * Math.sin(2 * a));
      pts.push([modR * Math.cos(a), modR * Math.sin(a), z]);
    }
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

export function randomSphereHull(n = 12, seed = 1) {
  const rng = mulberry32(seed);
  const pts = [];
  for (let i = 0; i < n; i++) {
    const z = rng() * 2 - 1;
    const r = Math.sqrt(Math.max(0, 1 - z * z));
    const theta = rng() * 2 * Math.PI;
    pts.push([r * Math.cos(theta), r * Math.sin(theta), z]);
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}

export function randomEllipsoidHull(n = 14, sx = 1, sy = 2.5, sz = 8.0, seed = 1) {
  const rng = mulberry32(seed);
  const pts = [];
  for (let i = 0; i < n; i++) {
    const z = rng() * 2 - 1;
    const r = Math.sqrt(Math.max(0, 1 - z * z));
    const theta = rng() * 2 * Math.PI;
    pts.push([sx * r * Math.cos(theta), sy * r * Math.sin(theta), sz * z]);
  }
  return convexHull3D(pts, { mergeCoplanar: true });
}
