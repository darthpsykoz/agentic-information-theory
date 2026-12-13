"""Find copy schemes that cut the integer chamber points left uncertified by exact_frontier_lb.py.

For each orbit representative d (chamber symmetries i<->j, k<->l), try the current scheme pool,
then all two-step schemes with at most MAXV variables (first step copies <= 2 variables), then
(optionally) random three-step schemes.  A found scheme is relabelled over the symmetry group and
added to the pool.  Output: JSON list of schemes (to be fed to exact_frontier_lb.py).

Usage: python3 frontier_scheme_search.py certs_W4.json MAXV N3 SEED > schemes_W4.json
"""
import sys
import json
import random
import time
from itertools import combinations
from integer_frontier_cuts import lp_feasible, subsets
from integer_frontier_core import point
from frontier_sym import rep, orbit, map_scheme, VAR_IJ, VAR_KL


def steps(n, maxA):
    for a in range(1, maxA + 1):
        for A in combinations(range(n), a):
            rest = [x for x in range(n) if x not in A]
            for B in subsets(rest):
                if B:
                    yield (A, B)


def two_step(maxv):
    for s1 in steps(4, 2):
        n1 = 4 + len(s1[0])
        yield [s1]
        for s2 in steps(n1, maxv - n1):
            yield [s1, s2]


def rand3(rng, maxv):
    sc, n = [], 4
    for _ in range(3):
        a = rng.choice([1, 1, 2]) if maxv - n >= 2 else 1
        if n + a > maxv:
            break
        A = tuple(sorted(rng.sample(range(n), a)))
        rest = [x for x in range(n) if x not in A]
        B = tuple(sorted(rng.sample(rest, rng.randint(1, min(len(rest), 4)))))
        sc.append((A, B))
        n += a
    return sc


def sym_images(sc):
    out = []
    for vm in ({}, VAR_IJ, VAR_KL):
        out.append(map_scheme(sc, vm))
    out.append(map_scheme(map_scheme(sc, VAR_IJ), VAR_KL))
    return out


if __name__ == "__main__":
    U = json.load(open(sys.argv[1]))["uncertified"]
    maxv, n3, seed = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    rng = random.Random(seed)
    reps = sorted({rep(u) for u in U})
    pool, found_for = [], {}
    t0 = time.time()
    for d in reps:
        h = point(1, list(d))
        hit = next((sc for sc in pool if not lp_feasible(h, sc)), None)
        if hit is None:
            hit = next((sc for sc in two_step(maxv) if not lp_feasible(h, sc)), None)
        if hit is None:
            for _ in range(n3):
                sc = rand3(rng, maxv)
                if not lp_feasible(h, sc):
                    hit = sc
                    break
        print(f"{list(d)} -> {hit}  ({time.time()-t0:.0f}s)", file=sys.stderr, flush=True)
        if hit is not None:
            found_for[str(list(d))] = hit
            for im in sym_images(hit):
                if im not in pool:
                    pool.append(im)
    json.dump(pool, sys.stdout)
