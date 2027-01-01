"""Independent numerical test of the Lean statement of Theorem 3 (the statement, not the proof).

It rebuilds the definitions `IsSimpleNet` and `IsFacet` in Python and tests them, and the bound
pi/2 + arctan(c pi / (2 R)) for both fan angles, on random helices with span at most pi.
Run: python3 tests/sanity_lean_theorem3.py (about 25 seconds)
"""
import math
import random
import time

from sanity_lean_statement import run
from sanity_lean_theorem2 import facets_ok


def helix(radius, c, start, span, count):
    """`count` points with parameters from `start` to `start + span`, both included."""
    while True:
        cuts = [0] + sorted(random.uniform(0, span) for _ in range(count - 2)) + [span]
        if min(b - a for a, b in zip(cuts, cuts[1:])) > 0.01 * span:
            return [(radius * math.cos(start + p), radius * math.sin(start + p), c * (start + p))
                    for p in cuts]


def bound(radius, c):
    return 90 + math.degrees(math.atan(c * math.pi / (2 * radius)))


def main():
    random.seed(21)
    start, cases, bad, angle, overlap = time.time(), 0, 0, 0, 0
    while time.time() - start < 20:
        radius, c = 10 ** random.uniform(-1, 1), 10 ** random.uniform(-1, 1)
        span = random.choice([math.pi, random.uniform(0.5, math.pi)])
        v = helix(radius, c, random.uniform(-6, 6), span, random.randint(4, 10))
        ok, w, fan = run(None, v)
        cases += 1
        angle, overlap = max(angle, fan), max(overlap, w)
        bad += (not ok) or w > 1e-6 or fan >= bound(radius, c) or not facets_ok(v)
    print("Theorem 3:", cases, "random cases, failures", bad, "| largest fan angle",
          round(angle, 2), "| largest relative overlap", overlap)
    assert bad == 0

    # Control: for spans above pi the bound fails, so the test can detect a wrong statement.
    wide = sum(run(None, helix(1, 0.1, 0, 1.8 * math.pi, 9))[2] >= bound(1, 0.1)
               for _ in range(500))
    print("Control with span 1.8 pi: bound violated in", wide, "of 500")
    assert wide > 0


if __name__ == "__main__":
    main()
