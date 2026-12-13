"""Independent numerical cross-check of the exact high-noise series.

(1) Birch bounds computed by brute force:
      upper_n = H(Y_n | Y^{n-1})         (filter started at U = 0, X_1 uniform)
      lower_n = H(Y_n | Y^{n-1}, X_1)    (filter started at U = +1, by symmetry)
    obtained by propagating all 2^(n-1) filter atoms U -> a(U+sb)/(1+sbU)
    with weights (1+sbU)/2, in float64.  F = ln 2 - H (nats).
(2) A filter-free check of upper_n for small n: H(Y_1^n) - H(Y_1^{n-1}) via
    explicit 2x2 forward matrices over all 2^n output words (no use of U).
(3) The truncated exact series sum_{k<=K} c_k(x) t^k from high_noise_series.py
    (read from the JSON it writes).

Usage: python crosscheck_numeric.py c16.json
Parameters used in the attempt file: (a, b) in {(0.5, 0.3), (0.8, 0.1), (0.3, 0.4), (0.8, 0.2)},
n = 22 for the Birch bounds, n = 12 for the filter-free check.
"""
import itertools
import json
import math
import sys
from fractions import Fraction

import numpy as np

cs = json.load(open(sys.argv[1]))
K = max(int(k) for k in cs)


def series(a, b, K_use):
    x, t = a * a, b * b
    tot = 0.0
    for k in range(K_use + 1):
        num, den = cs[str(k)]
        nv = sum(float(Fraction(c)) * x**e for e, c in enumerate(num))
        dv = sum(float(Fraction(c)) * x**e for e, c in enumerate(den))
        tot += nv / dv * t**k
    return tot


def birch(a, b, n, u0):
    U = np.array([u0], dtype=np.float64)
    W = np.array([1.0])
    for _ in range(n - 1):
        pp = (1 + b * U) / 2
        Up = a * (U + b) / (1 + b * U)
        Um = a * (U - b) / (1 - b * U)
        U = np.concatenate([Up, Um])
        W = np.concatenate([W * pp, W * (1 - pp)])
    q = (1 + b * U) / 2
    h = -(q * np.log(q) + (1 - q) * np.log(1 - q))
    return math.log(2) - float(np.dot(W, h))


def blockH(a, b, n):
    alpha, p = (1 - a) / 2, (1 - b) / 2
    Pm = np.array([[1 - alpha, alpha], [alpha, 1 - alpha]])
    H = 0.0
    for ys in itertools.product((0, 1), repeat=n):
        v = np.array([0.5, 0.5])
        for k, y in enumerate(ys):
            if k > 0:
                v = v @ Pm
            v = v * np.array([1 - p if y == 0 else p, p if y == 0 else 1 - p])
        pr = v.sum()
        H -= pr * math.log(pr)
    return H


for (a, b) in [(0.5, 0.3), (0.8, 0.1), (0.3, 0.4), (0.8, 0.2)]:
    n = 22
    Fup_lowH = birch(a, b, n, 0.0)   # F from upper bound on H  -> lower bound on F
    Flow_upH = birch(a, b, n, 1.0)   # F from lower bound on H  -> upper bound on F
    print(f"a={a} b={b}: Birch n={n}:  {Fup_lowH:.15e} <= F <= {Flow_upH:.15e}")
    for Ku in (4, 8, 12, K):
        print(f"   series K={Ku:2d}: {series(a, b, Ku):.15e}")
    nn = 12
    d = math.log(2) - (blockH(a, b, nn) - blockH(a, b, nn - 1))
    print(f"   filter-free check n={nn}: ln2 - [H(Y^n)-H(Y^(n-1))] = {d:.15e}, "
          f"filter value = {birch(a, b, nn, 0.0):.15e}")
