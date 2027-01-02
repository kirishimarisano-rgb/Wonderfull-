"""Independent numerical check of the theorem on polyhedra with five vertices (Theorem 6).

Random triangular bipyramids, many of them thin, needle-like or nearly flat, with each of their six
Hamiltonian cycles. Cutting a cycle v0 v1 v2 v3 v4 leaves two halves with three faces each. The three
chain nets hinge them at v4v0, v0v1 or v3v4.

1. The theorem: at least one of the three nets does not overlap.
2. The angle relations of `HalfAngles` in lean/CyclicUnfolding/Holes.lean.
3. The step that is NOT checked by Lean: if a net overlaps, walk along the boundary of one half from
   both ends of the hinge until it meets the other half. At one end the region between the two
   boundaries must be a bounded polygon that fulfils `IsHole`, and is of type A, B or C.
4. Controls: always hinging at the same edge overlaps in many cases, and after swapping two vertices
   of the cycle the relations of `HalfAngles` fail.

Standard library only, about 45 seconds.
"""

import math
import random
import time

from sanity_lean_propositions import cross, det, flatten, overlap, sub

PI = math.pi
TOL = 1e-7
LOWER = [(0, 1, 2), (0, 2, 3), (0, 3, 4)]
UPPER = [(4, 0, 1), (4, 1, 2), (4, 2, 3)]
INNER = [frozenset(e) for e in ((0, 2), (0, 3), (4, 1), (4, 2))]
HINGES = [(4, 0), (0, 1), (3, 4)]
# an equator vertex sits at position 0, 2, 4 and a pole at position 1, 3
CYCLES = [(0, 3, 1, 4, 2), (0, 4, 1, 3, 2), (1, 3, 2, 4, 0), (1, 4, 2, 3, 0), (2, 3, 0, 4, 1),
          (2, 4, 0, 3, 1)]


def vol(a, b, c, d):
    return det(sub(b, a), sub(c, a), sub(d, a))


def bipyramid():
    """Equator p0 p1 p2 and poles p3 p4, such that the segment p3 p4 crosses the equator triangle."""
    while True:
        s = [10 ** random.uniform(-3, 0) for _ in range(3)]
        spread = random.choice([0, 1, 2])
        p = []
        for _ in range(5):
            m = 10 ** random.uniform(-spread, 0)
            p.append(tuple(random.gauss(0, 1) * m * r for r in s))
        signs = [vol(p[3], p[4], p[i], p[(i + 1) % 3]) for i in range(3)]
        if not (min(signs) > 0 or max(signs) < 0):
            continue
        if vol(p[0], p[1], p[2], p[3]) * vol(p[0], p[1], p[2], p[4]) >= 0:
            continue
        # skip inputs that are too flat for floating point numbers
        quads = [(p[3], p[4], p[i], p[(i + 1) % 3]) for i in range(3)]
        quads += [(p[0], p[1], p[2], p[3]), (p[0], p[1], p[2], p[4])]
        if all(abs(vol(*q)) > 1e-6 * size3(q) for q in quads):
            return p


def size3(q):
    """Product of the three longest distances at the first point; scales like the volume."""
    return math.dist(q[0], q[1]) * math.dist(q[0], q[2]) * math.dist(q[0], q[3])


def angle(a, o, b):
    x, y = sub(a, o), sub(b, o)
    n = [x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]]
    return math.atan2(math.hypot(*n), sum(s * t for s, t in zip(x, y)))


def corner_angles(v, faces):
    out = [0.0] * 5
    for f in faces:
        for i in range(3):
            out[f[i]] += angle(v[f[i - 1]], v[f[i]], v[f[i - 2]])
    return out


def half_angles(low, up):
    """The smallest slack in the inequalities of `HalfAngles`, minus the error of the equations."""
    return min(
        min(low), min(up), min(2 * PI - a - b for a, b in zip(low, up)),
        PI - low[1], PI - low[4], PI - up[0], PI - up[3],
        2 * PI - low[1] - low[2], 2 * PI - low[3] - low[4],
        2 * PI - up[0] - up[1], 2 * PI - up[2] - up[3],
        8 * PI - 2 * (up[1] + up[2]) - low[0] - up[0] - low[3] - up[3],
        8 * PI - 2 * (low[2] + low[3]) - low[1] - up[1] - low[4] - up[4]
    ) - abs(sum(low) - 3 * PI) - abs(sum(up) - 3 * PI)


def first_contact(pos_u, pos_l, path):
    """Follow the boundary of one half along `path` and return the first point on the boundary of
    the other half: (vertices passed on the first half, vertices passed on the other half, point)."""
    for i in range(4):
        a, b = pos_u[path[i]], pos_u[path[i + 1]]
        best = None
        for j in range(4):
            c, d = pos_l[path[j]], pos_l[path[j + 1]]
            if i == j == 0 or i == j == 3:
                continue  # these edges only meet in an end of the hinge
            den = cross(b - a, d - c)
            if den == 0:
                continue
            s, t = cross(c - a, d - c) / den, cross(c - a, b - a) / den
            if 0 < s < 1 and 0 < t < 1 and (best is None or s < best[0]):
                best = s, i, j, a + s * (b - a)
        if best:
            return best[1:]
    return None


def hole(v, low, up, pos_l, pos_u, path):
    """Checks the region between the two boundaries at the start of `path`. Returns None if it is
    not a bounded polygon between the halves, otherwise its type, the smallest slack in the
    inequalities of `IsHole` and of the type, and the error of the angle sum."""
    found = first_contact(pos_u, pos_l, path)
    if found is None:
        return None
    i, j, m = found
    w, x, y = path[:3]
    poly = ([pos_u[w]] + [pos_u[k] for k in path[1:i + 1]] + [m]
            + [pos_l[k] for k in path[1:j + 1]][::-1])
    # angles of the polygon, measured in the plane on the side between the two halves
    want = ([2 * PI - low[w] - up[w]] + [2 * PI - up[k] for k in path[1:i + 1]] + [None]
            + [2 * PI - low[k] for k in path[1:j + 1]][::-1])
    size, area = len(poly), sum(cross(poly[k - 1], poly[k]) for k in range(len(poly)))
    got = []
    for k in range(size):
        p, q = poly[k - 1] - poly[k], poly[(k + 1) % size] - poly[k]
        t = math.atan2(cross(q, p), (q.conjugate() * p).real)
        got.append((t if area > 0 else -t) % (2 * PI))
    delta = got[want.index(None)]
    error = max(abs(g - a) for g, a in zip(got, want) if a is not None)
    if error > 1e-6:
        return None  # this is the unbounded region
    error = abs(sum(a for a in want if a is not None) + delta - (i + j) * PI)
    slack = [delta]
    kappa = [2 * PI - a - b for a, b in zip(low, up)]
    if i + j == 1:
        big = (up if i else low)[x]
        slack += [delta - (2 * PI - big),
                  1 - math.dist(v[w], v[x]) * math.sin(kappa[w])
                  / (math.dist(v[x], v[y]) * math.sin(delta))]
    big = up if i > j else low
    if sorted((i, j)) == [0, 1]:
        kind, value = "A", 2 * big[x] - 3 * PI - kappa[w]
    elif sorted((i, j)) == [0, 2]:
        kind, value = "B", big[x] + big[y] - 2 * PI - kappa[w]
    elif sorted((i, j)) == [1, 2]:
        kind, value = "C", big[y] - PI - kappa[w] - kappa[x]
    else:
        return "other", -1.0, error
    return kind, min(slack + [value]), error


def main(seconds):
    random.seed(5)
    cases = fail = no_hole = swapped = 0
    overlaps, kinds = [0, 0, 0], {}
    worst_angle = worst_hole = 1.0
    worst_sum = 0.0
    end = time.time() + seconds
    while time.time() < end:
        p = bipyramid()
        for order in CYCLES:
            v = [p[i] for i in order]
            low, up = corner_angles(v, LOWER), corner_angles(v, UPPER)
            cases += 1
            worst_angle = min(worst_angle, half_angles(low, up))
            u = [v[1], v[0]] + v[2:]
            swapped += half_angles(corner_angles(u, LOWER), corner_angles(u, UPPER)) < -1e-6
            bad = 0
            for h, (a, b) in enumerate(HINGES):
                layout = flatten(v, LOWER + UPPER, INNER + [frozenset((a, b))])
                if overlap(layout) <= TOL:
                    continue
                bad += 1
                overlaps[h] += 1
                pos_l, pos_u = {}, {}
                for t in layout[:3]:
                    pos_l.update(t)
                for t in layout[3:]:
                    pos_u.update(t)
                results = []
                for w, o in ((a, b), (b, a)):
                    step = -1 if (w + 1) % 5 == o else 1
                    path = [(w + step * k) % 5 for k in range(5)]
                    results.append(hole(v, low, up, pos_l, pos_u, path))
                results = [r for r in results if r]
                no_hole += not results
                for kind, slack, error in results:
                    kinds[kind] = kinds.get(kind, 0) + 1
                    worst_hole = min(worst_hole, slack)
                    worst_sum = max(worst_sum, error)
            fail += bad == 3
    print(f"{cases} cases (bipyramid and cycle), all three nets overlap: {fail}")
    print(f"Angle relations: smallest slack {worst_angle:.1g}; control with two vertices swapped: "
          f"violated in {swapped}")
    print(f"Control, always the same hinge: overlaps at v4v0, v0v1, v3v4: {overlaps}")
    print(f"Overlapping nets without a hole: {no_hole}; holes by type: {dict(sorted(kinds.items()))}; "
          f"smallest slack {worst_hole:.1g}, largest error of the angle sum {worst_sum:.1g}")
    assert cases > 1000 and fail == 0 and no_hole == 0 and "other" not in kinds
    assert worst_angle > -1e-8 and worst_hole > -1e-6 and worst_sum < 1e-5 and swapped > 0 and min(overlaps) > 0


if __name__ == "__main__":
    main(42)
