"""Independent numerical check of the theorem on tetrahedra (lean/CyclicUnfolding/Tetra.lean).

1. Random tetrahedra, many of them nearly flat. For each of the three Hamiltonian cycles there must
   be an edge with the rest of both unfolded halves strictly on one side, and the bridge cut at this
   edge must not overlap. Control: bridge cuts at the other edges do overlap in some cases.
2. Bistar polyhedra with 5 to 9 vertices, which the theorem does NOT cover. This counts how often
   there is no common hull edge, and whether one of the three bridge cuts whose faces form a chain
   still works.

Standard library only, about 45 seconds.
"""

import math
import random
import time

from sanity_lean_propositions import bistar_points, cross, det, flatten, one_side, overlap, sub

TOL = 1e-7


def cut(n, k=None):
    """Faces of the two halves, and the uncut edges (with the cycle edge k, if given)."""
    lower = [(0, i, i + 1) for i in range(1, n)]
    upper = [(n, i, i + 1) for i in range(n - 1)]
    uncut = {frozenset((0, i)) for i in range(2, n)} | {frozenset((n, i)) for i in range(1, n - 1)}
    if k is not None:
        uncut.add(frozenset((k, (k + 1) % (n + 1))))
    return lower, upper, uncut


def strictly_one_side(layout, a, b):
    pa, pb = next((t[a], t[b]) for t in layout if a in t and b in t)
    side = [cross(pb - pa, p - pa) / abs(pb - pa) ** 2
            for t in layout for x, p in t.items() if x not in (a, b)]
    return min(side) > 1e-9 or max(side) < -1e-9


def is_chain(n, k):
    lower, upper, uncut = cut(n, k)
    return all(sum(e <= set(f) for e in uncut) <= 2 for f in lower + upper)


def tetrahedra(seconds):
    random.seed(1)
    cases = no_edge = bad = control = control_bad = 0
    largest = 0.0
    end = time.time() + seconds
    while time.time() < end:
        scale = [10 ** random.uniform(-2.5, 0) for _ in range(3)]
        p = [tuple(random.gauss(0, 1) * 10 ** random.uniform(-1, 1) * s for s in scale)
             for _ in range(4)]
        size = max(math.dist(x, y) for x in p for y in p)
        if abs(det(*(sub(x, p[0]) for x in p[1:]))) < 1e-8 * size ** 3:
            continue
        for order in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 1, 3, 2)):
            v = [p[i] for i in order]
            cases += 1
            lower, upper, uncut = cut(3)
            halves = flatten(v, lower, uncut), flatten(v, upper, uncut)
            good = [k for k in range(4)
                    if all(strictly_one_side(h, k, (k + 1) % 4) for h in halves)]
            no_edge += not good
            for k in range(4):
                lower, upper, uncut = cut(3, k)
                area = overlap(flatten(v, lower + upper, uncut))
                if k in good:
                    largest = max(largest, area)
                    bad += area > TOL
                else:
                    control += 1
                    control_bad += area > TOL
    print(f"Tetrahedra: {cases} cases (tetrahedron and cycle), without a common edge {no_edge}, "
          f"failures {bad}, largest relative overlap {largest:.1g}")
    print(f"Control, bridge cuts at the other edges: overlap in {control_bad} of {control}")
    assert cases > 1000 and no_edge == 0 and bad == 0 and control_bad > 0


def larger(seconds):
    for n in range(3, 10):
        chains = [k for k in range(n + 1) if is_chain(n, k)]
        assert chains == ([0, 1, 2, 3] if n == 3 else [0, n - 1, n])
    random.seed(2)
    count = {}
    end = time.time() + seconds
    while time.time() < end:
        v, _ = bistar_points()
        n = len(v) - 1
        if n < 4:
            continue
        lower, upper, uncut = cut(n)
        halves = flatten(v, lower, uncut), flatten(v, upper, uncut)
        row = count.setdefault(n + 1, [0, 0, 0])
        row[0] += 1
        row[1] += not any(all(one_side(h, k, (k + 1) % (n + 1)) for h in halves)
                          for k in range(n + 1))
        row[2] += all(overlap(flatten(v, lower + upper, cut(n, k)[2])) > TOL
                      for k in (n, 0, n - 1))
    print("Not covered by the theorem, [cases, no common hull edge, no chain bridge works]:")
    for m, row in sorted(count.items()):
        print(f"  {m} vertices: {row}")


if __name__ == "__main__":
    tetrahedra(20)
    larger(22)
