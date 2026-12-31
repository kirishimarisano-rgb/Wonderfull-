"""Independent numerical test of the Lean statement of Theorem 2 (the statement, not the proof).

It rebuilds the definitions `IsSimpleNet` and `IsFacet` in Python and tests them on random
polytopes from the five curve families of the corollary, with random diagonal scalings.
Run: python3 tests/sanity_lean_theorem2.py (about 40 seconds)
"""
import math
import random
import time

from sanity_lean_statement import run

FAMILIES = {
    "power": lambda: (lambda p, q: (lambda x: x ** p, lambda x: x ** q, 0.05, 3))(
        random.uniform(1.1, 2.5), random.uniform(2.7, 5)),
    "exp": lambda: (lambda x: x ** 1.7, lambda x: x ** 3.1, 0.1, 6),
    "hyperbolic": lambda: (math.cosh, math.sinh, 0.01, 3),
    "log": lambda: (math.log, lambda x: x * x, 0.05, 4),
    "helix": lambda: (math.cos, math.sin, 0.001, math.pi / 2 - 0.001),
}


def det(u, v, w):
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0]))


def facets_ok(v):
    """The facets (all other vertices strictly on one side) are the two fans."""
    n = len(v) - 1
    sub = lambda a, b: [x - y for x, y in zip(a, b)]
    for i in range(n + 1):
        for j in range(i + 1, n + 1):
            for k in range(j + 1, n + 1):
                s = [det(sub(v[j], v[i]), sub(v[k], v[i]), sub(v[m], v[i]))
                     for m in range(n + 1) if m not in (i, j, k)]
                facet = all(x > 0 for x in s) or all(x < 0 for x in s)
                if facet != ((i == 0 and k == j + 1) or (k == n and j == i + 1)):
                    return False
    return True


def sample(a, b, count):
    while True:
        xs = sorted(random.uniform(a, b) for _ in range(count))
        if min(q - p for p, q in zip(xs, xs[1:])) > 0.01 * (b - a):
            return xs


def main():
    random.seed(11)
    start, cases, bad, angle, overlap = time.time(), 0, 0, 0, 0
    while time.time() - start < 30:
        name = random.choice(list(FAMILIES))
        f, g, a, b = FAMILIES[name]()
        s = [random.choice([-1, 1]) * 10 ** random.uniform(-1, 1) for _ in range(3)]
        v = [(s[0] * x, s[1] * f(x), s[2] * g(x)) for x in sample(a, b, random.randint(4, 10))]
        ok, w, fan = run(None, v)
        cases += 1
        angle, overlap = max(angle, fan), max(overlap, w)
        bad += (not ok) or w > 1e-6 or fan >= 180 or not facets_ok(v)
    print("Theorem 2:", cases, "random cases, failures", bad, "| largest fan angle",
          round(angle, 2), "| largest relative overlap", overlap)
    assert bad == 0

    # Control: without the monotonicity hypothesis (x -> x^2 is not monotone on [-1, 5]) the bound
    # on the fan angle fails for some diagonal scalings, so the test can detect a wrong statement.
    wide = sum(run(None, [(x, 60 * x * x, 25 * x ** 3) for x in sample(-1, 5, 9)])[2] >= 180
               for _ in range(1500))
    print("Control without monotonicity: fan angle >= 180 in", wide, "of 1500")
    # Control: the facet test notices a wrong vertex order.
    v = [(x, x ** 2, x ** 3) for x in (1, 2, 3, 4, 5, 6)]
    v[2], v[4] = v[4], v[2]
    print("Control with two swapped vertices: facet test passes:", facets_ok(v))
    assert wide > 0 and not facets_ok(v)


if __name__ == "__main__":
    main()
