"""Random deep copy programs (3-4 steps, up to MAXV variables) against the height-8 survivors.

Usage: python3 frontier_deep_search.py MAXV SECONDS_PER_POINT SEED
"""
import sys
import random
import time
from integer_frontier_cuts import lp_feasible
from integer_frontier_core import point

SURVIVORS = [[0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 0, 0, 0, 1, 1, 1],
             [0, 0, 1, 1, 0, 0, 0, 0, 1, 1], [0, 0, 1, 1, 0, 0, 0, 1, 1, 0]]


def rand_program(rng, maxv):
    sc, n = [], 4
    for _ in range(rng.choice([3, 3, 4])):
        a = rng.choice([1, 1, 2])
        if n + a > maxv:
            a = 1
        if n + a > maxv:
            break
        A = tuple(rng.sample(range(n), a))
        rest = [x for x in range(n) if x not in A]
        B = tuple(sorted(rng.sample(rest, rng.randint(1, min(len(rest), 5)))))
        sc.append((A, B))
        n += a
    return sc


if __name__ == "__main__":
    maxv, secs, seed = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    for d in SURVIVORS:
        h = point(1, d)
        t0, tries, hit = time.time(), 0, None
        while time.time() - t0 < secs:
            sc = rand_program(rng, maxv)
            tries += 1
            if not lp_feasible(h, sc):
                hit = sc
                break
        print(d, "tries", tries, "->", hit, flush=True)
