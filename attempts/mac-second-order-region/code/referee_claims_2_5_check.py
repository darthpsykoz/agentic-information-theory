#!/usr/bin/env python3
"""Referee spot checks (2026-12-13) for Claims 2 and 5 of
2026-12-12-claude-opus-5-5-coop-tight-and-adder.md.  Floating point; consistency checks only
(the proofs are checked by hand in the referee file).

(1) Claim 2 (Gaussian J_min = P2*x, unique two-atom minimiser).  For random (P1, P2, R1) on the
    relative interior of the sum face (labelled so R1 >= P1 C(S)/S), draw 2e4 random admissible
    profiles with 2-4 atoms (weights solved for the mean constraint, inadmissible draws discarded)
    and record min over draws of J(nu) - P2*x.  The proved bound says this is >= 0.
(2) Claim 5 (noisy AND MAC coverage).  Along the product CAID family p*q = 1/2, p in [2^-1/2, 1),
    I1 + I2 - Cbar = I(X1;X2|Y) > 0, so each face interval (Cbar - I2, I1) is non-empty; the
    intervals move continuously and their left end tends to 0 as p -> 1.  By connectedness the
    union is the whole open face (0, Cbar) (see referee file).  Here we just tabulate
    I1 + I2 - Cbar and Cbar - I2 near p = 1 for delta in {0, 0.1}.
Usage: python3 referee_claims_2_5_check.py   (runtime a few seconds; seed fixed)
"""
import math
import numpy as np
from scipy.optimize import brentq

rng = np.random.default_rng(20261213)
C = lambda a: 0.5 * np.log1p(a)


def jmin_closed(P1, P2, R1):
    S = P1 + P2
    R2 = C(S) - R1
    f = lambda a: (C(S) - C(a)) / (S - a)
    x = 0.0 if abs(f(0) - R2 / P2) < 1e-15 else brentq(lambda a: f(a) - R2 / P2, 0.0, P1)
    return P2 * x, x


def check_claim2(trials=12, draws=20000):
    print("(1) Claim 2: min over random admissible profiles of J - P2*x (should be >= 0)")
    for _ in range(trials):
        P1, P2 = rng.uniform(0.2, 5, 2)
        S = P1 + P2
        lo = P1 * C(S) / S
        R1 = rng.uniform(lo, C(P1))
        R2 = C(S) - R1
        J0, x = jmin_closed(P1, P2, R1)
        best = np.inf
        for _ in range(draws):
            k = rng.integers(2, 5)
            a = rng.uniform(0, S, k)
            a[rng.integers(k)] = rng.choice([x, S, rng.uniform(0, S)])
            w = rng.dirichlet(np.ones(k))
            # adjust to mean P1 by mixing with a two-atom correction {min a, max a}
            m = w @ a
            lo_a, hi_a = a.min(), a.max()
            if not (lo_a <= P1 <= hi_a) or hi_a == lo_a:
                continue
            # move mass between the extreme atoms to hit the mean exactly
            i_lo, i_hi = a.argmin(), a.argmax()
            d = (P1 - m) / (hi_a - lo_a)
            w2 = w.copy(); w2[i_hi] += d; w2[i_lo] -= d
            if w2.min() < 0:
                continue
            if w2 @ C(a) < R1 - 1e-12 or w2 @ C(S - a) < R2 - 1e-12:
                continue
            best = min(best, w2 @ (a * (S - a)) - J0)
        print(f"   P1={P1:.3f} P2={P2:.3f} R1={R1:.4f}: x={x:.4f} J_min={J0:.4f}  min(J - J_min) = {best:.3e}")
    print()


def h(p):
    return 0.0 if p <= 0 or p >= 1 else -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def star(a, d):
    return a * (1 - d) + (1 - a) * d


def check_claim5():
    print("(2) Claim 5: noisy AND MAC, product CAIDs pq = 1/2")
    for d in (0.0, 0.1):
        Cbar = 1 - h(d)
        rows = []
        for p in [2 ** -0.5, 0.8, 0.9, 0.99, 0.999, 0.9999]:
            q = 0.5 / p
            I1 = q * (h(star(p, d)) - h(d))
            I2 = p * (h(star(q, d)) - h(d))
            rows.append((p, I1 + I2 - Cbar, Cbar - I2, I1))
        print(f"   delta={d}: Cbar={Cbar:.6f}")
        for p, gap, left, right in rows:
            print(f"     p={p:.4f}: I1+I2-Cbar = {gap:.3e} (>0)   interval for R1 = ({left:.3e}, {right:.3e})")
    print()


if __name__ == "__main__":
    check_claim2()
    check_claim5()
