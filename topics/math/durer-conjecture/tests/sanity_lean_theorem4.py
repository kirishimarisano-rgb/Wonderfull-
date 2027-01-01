"""Independent exact test of the two counterexamples in the Lean proof of Theorem 4.

It reads the integer vertices and the planar coordinates from `lean/CyclicUnfolding/Affine.lean`
and checks everything again in exact rational arithmetic with other methods: brute force for the
facets, and polygon clipping for the overlaps. Run: python3 tests/sanity_lean_theorem4.py
"""
import re
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

TEXT = (Path(__file__).parent.parent / "lean/CyclicUnfolding/Affine.lean").read_text()


def table(name):
    """The values of a function on 0, 1, … that is defined by cases."""
    body = re.search(r"def " + name + r" : .*?\n((?:  \| .*\n)+)", TEXT).group(1)
    rows = [re.search(r"(?:!\[|⟨)(.*?)(?:\]|⟩)", line).group(1) for line in body.splitlines()]
    return [tuple(F(x.replace(" ", "")) for x in row.split(",")) for row in rows]


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dist2(a, b):
    return sum(x * x for x in sub(a, b))


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def facets(v):
    """All triples with every other vertex strictly on one side."""
    out = set()
    for t in combinations(range(len(v)), 3):
        s = {det3(sub(v[t[1]], v[t[0]]), sub(v[t[2]], v[t[0]]), sub(p, v[t[0]])) > 0
             for i, p in enumerate(v) if i not in t}
        flat = any(det3(sub(v[t[1]], v[t[0]]), sub(v[t[2]], v[t[0]]), sub(p, v[t[0]])) == 0
                   for i, p in enumerate(v) if i not in t)
        if len(s) == 1 and not flat:
            out.add(t)
    return out


def side(a, b, p):
    return (b[0] - a[0]) * (p[1] - a[1]) - (b[1] - a[1]) * (p[0] - a[0])


def clip(s, t):
    """The vertices of the intersection of two triangles (Sutherland-Hodgman)."""
    if side(*t) < 0:
        t = (t[0], t[2], t[1])
    poly = list(s)
    for a, b in ((t[0], t[1]), (t[1], t[2]), (t[2], t[0])):
        new = []
        for p, q in zip(poly, poly[1:] + poly[:1]):
            sp, sq = side(a, b, p), side(a, b, q)
            if sp >= 0:
                new.append(p)
            if sp * sq < 0:
                r = sp / (sp - sq)
                new.append((p[0] + r * (q[0] - p[0]), p[1] + r * (q[1] - p[1])))
        poly = new
    return set(poly)


def area(points):
    """Twice the largest triangle area among the points: zero exactly for a segment or a point."""
    return max((abs(side(*t)) for t in combinations(points, 3)), default=F(0))


def matrix(word):
    body = TEXT[TEXT.index("theorem affine_breakdown_" + word):]
    rows = re.search(r"!!\[(.*?)\]", body).group(1).split(";")
    cases = re.search(r"match i with (.*?), z", body, re.S).group(1)
    return ([[F(x.replace(" ", "")) for x in row.split(",")] for row in rows],
            [F(x) for x in re.findall(r"=> (\d+)", cases)])


def main():
    for mark, word in (("₄", "four"), ("₅", "five")):
        v = table("z" + mark)
        n = len(v) - 1
        a, t = matrix(word)
        assert all(x < y for x, y in zip(t, t[1:])) and det3(*a) > 0
        assert all(sum(r * s ** (j + 1) for j, r in enumerate(row)) == v[i][k]
                   for i, s in enumerate(t) for k, row in enumerate(a))
        lower = [(0, i, i + 1) for i in range(1, n)]
        upper = [(i, i + 1, n) for i in range(n - 1)]
        assert facets(v) == set(lower + upper)
        for net, glued in (("curve", (0, n)), ("bridge", (1, 2))):
            pos = {"L": table(net + "P" + mark), "U": table(net + "Q" + mark)}
            assert all(pos["L"][i] == pos["U"][i] for i in glued)
            tris = [("L", f) for f in lower] + [("U", f) for f in upper]
            for s, f in tris:
                assert all(dist2(pos[s][i], pos[s][j]) == dist2(v[i], v[j])
                           for i, j in combinations(f, 2))
            overlaps = []
            for (s, f), (r, g) in combinations(tris, 2):
                common = {pos[s][i] for i in set(f) & set(g) if s == r or i in glued}
                meet = clip([pos[s][i] for i in f], tuple(pos[r][i] for i in g))
                if len(common) == 2:  # neighbours lie on opposite sides of the common edge
                    assert area(meet) == 0
                if area(meet) > 0:
                    overlaps.append((s + str(f), r + str(g), float(area(meet))))
                elif net == "bridge":
                    assert meet == common, (f, g, meet, common)
            print(f"{n + 1} vertices, {net} cut: overlapping pairs {overlaps}")
            assert bool(overlaps) == (net == "curve")


if __name__ == "__main__":
    main()
