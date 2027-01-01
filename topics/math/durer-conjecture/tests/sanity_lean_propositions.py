"""Independent numerical test of the Lean statements of Propositions 1 and 2 (not of the proofs).

Proposition 1 (spanning star): random convex polyhedra with a vertex D that is adjacent to all
others. Cut all edges at D, flatten, and look for overlaps. Also test that no distance between two
corners is smaller than in space.
Proposition 2 (bridge separation): random bistar polyhedra, all edges of the Hamiltonian cycle. If
the edge is on the convex hull of both fans, hinge them there and look for overlaps.
The flattening only uses side lengths and "neighbours lie on opposite sides of the common edge".
Run: python3 tests/sanity_lean_propositions.py (about 45 seconds)
"""
import itertools
import math
import random
import time


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def cross(a, b):
    return a.real * b.imag - a.imag * b.real


def place(a, b, c, pa, pb, side):
    """The planar position of `c`, on the given side of the line from `pa` to `pb`."""
    ab, ac, bc = math.dist(a, b), math.dist(a, c), math.dist(b, c)
    x = (ab * ab + ac * ac - bc * bc) / (2 * ab)
    return pa + complex(x, side * math.sqrt(max(ac * ac - x * x, 0))) * (pb - pa) / ab


def flatten(points, faces, uncut):
    """Flatten the faces across the uncut edges; returns one dict vertex -> position per face."""
    a, b, c = faces[0]
    pb = complex(math.dist(points[a], points[b]))
    out = {0: {a: 0j, b: pb, c: place(points[a], points[b], points[c], 0j, pb, 1)}}
    todo = [0]
    while todo:
        f = todo.pop()
        for g, face in enumerate(faces):
            common = set(faces[f]) & set(face)
            if g in out or frozenset(common) not in uncut:
                continue
            x, y = common
            z = (set(faces[f]) - common).pop()
            new = (set(face) - common).pop()
            px, py = out[f][x], out[f][y]
            side = -1 if cross(py - px, out[f][z] - px) > 0 else 1
            out[g] = {x: px, y: py, new: place(points[x], points[y], points[new], px, py, side)}
            todo.append(g)
    assert len(out) == len(faces)
    return [out[i] for i in range(len(faces))]


def area(p):
    return abs(sum(cross(p[k], p[(k + 1) % len(p)]) for k in range(len(p)))) / 2 if len(p) > 2 else 0


def clip(tri, other):
    sign = 1 if cross(other[1] - other[0], other[2] - other[0]) > 0 else -1
    poly = list(tri)
    for k in range(3):
        a, b, out = other[k], other[(k + 1) % 3], []
        for m, p in enumerate(poly):
            q = poly[(m + 1) % len(poly)]
            fp, fq = sign * cross(b - a, p - a), sign * cross(b - a, q - a)
            if fp >= 0:
                out.append(p)
            if fp * fq < 0:
                out.append(p + (q - p) * fp / (fp - fq))
        poly = out
        if not poly:
            break
    return poly


def overlap(layout):
    """The largest overlap area of two triangles, relative to the smaller triangle."""
    tris = [list(t.values()) for t in layout]
    size = max(abs(p - q) for t in tris for p in t for q in t)
    worst = 0
    for s, t in itertools.combinations(tris, 2):
        small = min(area(s), area(t))
        if small > 1e-8 * size * size:
            worst = max(worst, area(clip(s, t)) / small)
    return worst


def hull2(points):
    points, out = sorted(points), []
    for seq in (points, points[::-1]):
        part = []
        for p in seq:
            while len(part) > 1 and ((part[-1][0] - part[-2][0]) * (p[1] - part[-2][1])
                                     - (part[-1][1] - part[-2][1]) * (p[0] - part[-2][0])) <= 0:
                part.pop()
            part.append(p)
        out += part[:-1]
    return out


def star_polyhedron():
    """Random neighbours of the apex 0 in cyclic order, and the faces that do not contain it."""
    while True:
        ring = hull2([(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(random.randint(3, 14))])
        height, spread = 10 ** random.uniform(-1.3, 1), random.choice([0.05, 0.3, 1])
        w = []
        for x, y in ring:
            s = 10 ** random.uniform(-spread, spread)
            w.append((s * x, s * y, s * height))
        if min(abs(det(*t)) for t in itertools.combinations(w, 3)) < 1e-4:
            continue
        faces = []
        for i, j, k in itertools.combinations(range(len(w)), 3):
            d = det(w[i], w[j], w[k])
            normal = [(det(e, w[j], w[k]) + det(w[i], e, w[k]) + det(w[i], w[j], e)) / d
                      for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
            others = [sum(a * b for a, b in zip(normal, w[x])) for x in range(len(w))
                      if x not in (i, j, k)]
            if all(v < 1 - 1e-7 for v in others):
                faces.append((i, j, k))
        if len(faces) == len(w) - 2:
            return w, faces


def test_star(seconds):
    start, cases, bad, worst, shrink, control = time.time(), 0, 0, 0, 1, 0
    while time.time() - start < seconds:
        w, faces = star_polyhedron()
        size, apex = len(w), len(w)
        points = w + [(0, 0, 0)]
        faces = faces + [(i, apex, (i + 1) % size) for i in range(size)]
        edges = {frozenset(e) for f in faces for e in itertools.combinations(f, 2)}
        layout = flatten(points, faces, {e for e in edges if apex not in e})
        cases += 1
        rel = overlap(layout)
        worst = max(worst, rel)
        for s, t in itertools.combinations(range(len(faces)), 2):
            for x in faces[s]:
                for y in faces[t]:
                    space = math.dist(points[x], points[y])
                    if space > 0:
                        shrink = min(shrink, abs(layout[s][x] - layout[t][y]) / space)
        bad += rel > 1e-6 or shrink < 1 - 1e-6
        # Control: a random spanning tree instead of the star.
        seen, uncut, pool = {0}, set(), list(edges)
        while len(seen) < len(faces):
            e = random.choice(pool)
            f, g = [i for i, face in enumerate(faces) if e <= set(face)]
            if (f in seen) != (g in seen):
                seen |= {f, g}
                uncut.add(e)
        control += overlap(flatten(points, faces, uncut)) > 1e-3
    print("Proposition 1:", cases, "random polyhedra, failures", bad, "| largest relative overlap",
          worst, "| smallest planar/space distance", round(shrink, 9))
    print("Control, random spanning trees: overlap in", control, "of", cases)
    assert bad == 0 and control > 0


def bistar_points():
    """Random points such that all quadruples with the first or last point have one orientation."""
    while True:
        count = random.randint(4, 9)
        t = sorted(random.uniform(-2, 2) for _ in range(count))
        if min(b - a for a, b in zip(t, t[1:])) < 0.05:
            continue
        noise = random.choice([0, 0.02, 0.1, 0.4])
        m = [[random.gauss(0, 1) for _ in range(3)] for _ in range(3)]
        s = [10 ** random.uniform(-1.2, 1.2) for _ in range(3)]
        raw = [[x + random.gauss(0, noise) for x in (a, a * a, a ** 3)] for a in t]
        v = [tuple(s[r] * sum(m[r][c] * p[c] for c in range(3)) for r in range(3)) for p in raw]
        size = max(math.dist(p, q) for p in v for q in v)
        vols = {q: det(*(sub(v[x], v[q[0]]) for x in q[1:])) / size ** 3
                for q in itertools.combinations(range(count), 4)}
        ends = [x for q, x in vols.items() if q[0] == 0 or q[3] == count - 1]
        if min(ends) > 1e-7 or max(ends) < -1e-7:
            return v, min(vols.values()) * max(vols.values()) < 0


def one_side(layout, a, b):
    """Is the edge `a b` on the boundary of the convex hull of this fan?"""
    pa, pb = next((t[a], t[b]) for t in layout if a in t and b in t)
    values = [cross(pb - pa, p - pa) / abs(pb - pa) ** 2 for t in layout for p in t.values()]
    return min(values) > -1e-9 or max(values) < 1e-9


def turn(layout, apex):
    total = 0
    for t in layout:
        p, q = [z - t[apex] for x, z in t.items() if x != apex]
        total += abs(math.atan2(cross(p, q), (p.conjugate() * q).real))
    return math.degrees(total)


def test_bridge(seconds):
    start, hinged, bad, worst, other, control, wide, general = time.time(), 0, 0, 0, 0, 0, 0, 0
    while time.time() - start < seconds:
        v, mixed = bistar_points()
        n = len(v) - 1
        lower = [(0, i, i + 1) for i in range(1, n)]
        upper = [(n, i, i + 1) for i in range(n - 1)]
        inner = {frozenset((0, i)) for i in range(2, n)} | {frozenset((n, i)) for i in range(1, n - 1)}
        fans = flatten(v, lower, inner), flatten(v, upper, inner)
        for k in range(n + 1):
            a, b = k, (k + 1) % (n + 1)
            rel = overlap(flatten(v, lower + upper, inner | {frozenset((a, b))}))
            if all(one_side(fan, a, b) for fan in fans):
                hinged += 1
                general += mixed
                wide += max(turn(fans[0], 0), turn(fans[1], n)) > 180
                worst = max(worst, rel)
                bad += rel > 1e-6
            else:
                other += 1
                control += rel > 1e-3
    print("Proposition 2:", hinged, "hull edges, failures", bad, "| largest relative overlap", worst,
          "| with a fan angle above 180 degrees:", wide, "| bistar but not alternating:", general)
    print("Control, cycle edges that are not hull edges: overlap in", control, "of", other)
    assert bad == 0 and control > 0 and wide > 0 and general > 0


if __name__ == "__main__":
    random.seed(33)
    test_star(22)
    test_bridge(20)
