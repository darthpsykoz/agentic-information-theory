"""Brute-force check of the dynamic program in cubic_coefficient.py.

For n <= NB (default 9) enumerate all words x in {0,1}^n and all deletion masks with
at most 3 deletions, count embeddings by brute force, weight by the exact stationary
renewal cylinder probability P_t(x) (as a power series in t) and by d^k (1-d)^(n-k),
and compare the coefficients [t^i d^j] F_n, i+j <= 3, with the DP.
Usage: python3 check_cubic_dp_bruteforce.py [NB]
"""
import itertools
import math
import sys

import numpy as np

NB = int(sys.argv[1]) if len(sys.argv) > 1 else 9
sys.argv = [sys.argv[0], "12", "400", "3"]  # arguments seen by cubic_coefficient.py
import importlib.util, os

spec = importlib.util.spec_from_file_location(
    "cc", os.path.join(os.path.dirname(os.path.abspath(__file__)), "cubic_coefficient.py"))
cc = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cc)
DEG = cc.DEG
g, z, P0, P1 = cc.g, cc.z, cc.P0, cc.P1
LMAX = len(g)


def smul(a, b):
    out = [0.0] * (DEG + 1)
    for i in range(DEG + 1):
        for j in range(DEG + 1 - i):
            out[i + j] += a[i] * b[j]
    return out


mu = [2.0, float(np.sum(np.arange(1, LMAX + 1) * g * z)), 0.0, 0.0]
inv2mu = cc.series_ratio([1.0], [2 * mu[0], 2 * mu[1]])


def cyl(x):
    runs = [len(list(gr)) for _, gr in itertools.groupby(x)]
    if len(runs) == 1:
        n = runs[0]
        s0 = sum((l - n + 1) * g[l - 1] for l in range(n, LMAX + 1))
        s1 = sum((l - n + 1) * g[l - 1] * z[l - 1] for l in range(n, LMAX + 1))
        return smul([s0, s1, 0, 0], inv2mu)
    out = smul([P0[runs[0] - 1], P1[runs[0] - 1], 0, 0], [P0[runs[-1] - 1], P1[runs[-1] - 1], 0, 0])
    for r in runs[1:-1]:
        out = smul(out, [g[r - 1], g[r - 1] * z[r - 1], 0, 0])
    return smul(out, inv2mu)


def trace(x, dels):
    return tuple(b for i, b in enumerate(x) if i not in dels)


def F_brute(n):
    F = np.zeros((DEG + 1, DEG + 1))
    for x in itertools.product((0, 1), repeat=n):
        px = cyl(x)
        for k in range(1, 4):
            if k > n:
                break
            groups = {}
            for D in itertools.combinations(range(n), k):
                groups.setdefault(trace(x, set(D)), []).append(D)
            for tr, Ds in groups.items():
                lg = math.log2(len(Ds))
                if lg == 0:
                    continue
                # weight d^k (1-d)^(n-k), truncated
                for j in range(k, DEG + 1):
                    cdj = math.comb(n - k, j - k) * (-1) ** (j - k)
                    for i in range(DEG + 1 - j):
                        F[i, j] += px[i] * cdj * lg * len(Ds)
    return F


if __name__ == "__main__":
    Fdp = cc.run()
    worst = 0.0
    for n in range(1, NB + 1):
        Fb = F_brute(n)
        err = float(np.max(np.abs(Fb - Fdp[n])))
        worst = max(worst, err)
        print(f"n={n}: max |brute - DP| over [t^i d^j], i+j<=3 = {err:.2e}")
    print("worst", worst)
    assert worst < 1e-10
