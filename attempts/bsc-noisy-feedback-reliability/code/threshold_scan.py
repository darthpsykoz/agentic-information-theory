"""(i) Grid check that the 1-D minimization over mu in coupling_converse.U is global;
(ii) bisection for q_c(p, f): the smallest q at which the coupling bound with
disagreement budget f drops to the noiseless zero-rate exponent F3(p).
For q > q_c the passive noisy-feedback exponent is strictly below the noiseless
one (f = 1/2: every M_n -> infinity, in particular zero rate; f = 2/3: M = 3).

Usage: python3 threshold_scan.py
"""
import math

import numpy as np

from coupling_converse import U, phi


def F3(p):
    return -math.log(p ** (1 / 3) * (1 - p) ** (2 / 3) + p ** (2 / 3) * (1 - p) ** (1 / 3))


def grid_min(p, q, f, n=201):
    best = min((phi(p, q, mu, f)[0], mu) for mu in np.linspace(0, 1, n))
    return best


def qc(p, f, lo=1e-4, hi=0.4999, it=30):
    # U is decreasing in q on the tested range (checked on the grid tables)
    target = F3(p)
    if U(p, lo, f)[0] < target:
        return lo
    for _ in range(it):
        mid = (lo + hi) / 2
        if U(p, mid, f)[0] < target:
            hi = mid
        else:
            lo = mid
    return hi


if __name__ == "__main__":
    print("grid check (p, q, f): local-opt value vs 201-point grid value")
    for p, q in [(0.1, 0.05), (0.1, 0.2), (0.1, 0.4), (0.3, 0.1), (0.01, 0.2)]:
        for f in (0.5, 2 / 3):
            v = U(p, q, f)[0]
            gv, gmu = grid_min(p, q, f)
            print(f"  p={p} q={q} f={f:.3f}: U={v:.6f}  grid={gv:.6f} at mu={gmu:.3f}")
    print("\nthresholds: above q_c the coupling bound is < F3(p)")
    print("p      B/2       F3        q_c(f=1/2)  q_c(M=3)")
    for p in [0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.45]:
        B = -math.log(2 * math.sqrt(p * (1 - p)))
        print(f"{p:<6} {B/2:.6f}  {F3(p):.6f}  {qc(p, 0.5):.5f}     {qc(p, 2/3):.5f}")
