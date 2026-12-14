#!/usr/bin/env python3
"""
Referee check of the Count-2 scan genie bookkeeping on LITERAL Poisson points
(independent of the authors' code).

For random genie states (K1 / G1(u) / G2(w) components + fresh space) and random
transmission sets S (a sub-piece of each component and a fresh slice of measure x),
we
  1. sample actual points from the exact conditional laws (rejection sampling),
  2. compute the true ternary feedback min(N(S), 2),
  3. run the genie scan (fresh last, stop at count 2) on the actual points, and check
     that its transcript determines the feedback as claimed,
  4. compute the realised  Delta S + Delta Psi  under the potential of the 0.551
     certificate, and compare its Monte-Carlo mean with an exact recursion that uses
     only the Poisson formulas,
  5. additionally evaluate the exact one-slot drift on many random configurations and
     report the maximum (it must be <= c for the certificate to be plausible).
Positions are encoded on the line: each component is an interval [0, size).
Uses numpy only (floating point; this is a consistency test, not a proof).
"""
import numpy as np
from math import comb, exp, expm1

rng = np.random.default_rng(20261213)
c, beta, rho = 0.551, 0.465, 0.35
A1 = [208046, 1327287, -4721640, 13254743, -20487310, 23535318, -19859705,
      13865768, -7026116, 3146124, -428456, 546119, 449000]
B2 = [550429, 507553, 572088, 903789, -824382, 2463843, -1999893, 2774238,
      -1202521, 1480203, 243576, 721813, 655813]


def bern(cs, s):
    n = len(cs) - 1
    return sum(cs[k] / 1e6 * comb(n, k) * s ** k * (1 - s) ** (n - k) for k in range(n + 1))


def psi1(u): return bern(A1, exp(-rho * u))
def psi2(w): return bern(B2, exp(-rho * w))


phi1 = 1 - c


def p1(x): return -expm1(-x)
def p2(x): return 1 - (1 + x) * exp(-x)


def sample_cond(size, kmin):
    """PPP(Leb on [0,size)) conditioned on N >= kmin."""
    while True:
        n = rng.poisson(size)
        if n >= kmin:
            return np.sort(rng.uniform(0, size, n))


def literal_slot(comps, x):
    """comps: list of (type, size, frac) with the transmitted piece = [0, frac*size).
    K1 is a uniform single point on [0,size). Returns (feedback_true, feedback_genie, dS+dPsi)."""
    pts = []
    for typ, size, fr in comps:
        if typ == 'K1': pts.append(np.array([rng.uniform(0, size)]))
        elif typ == 'G1': pts.append(sample_cond(size, 1))
        else: pts.append(sample_cond(size, 2))
    fresh = np.sort(rng.uniform(0, x, rng.poisson(x))) if x > 0 else np.array([])
    ntot = sum(int(np.sum(p < fr * size)) for p, (typ, size, fr) in zip(pts, comps)) + len(fresh)
    fb_true = min(ntot, 2)
    # genie scan
    cnt = 0; dpsi = 0.0; dS = 0; holder = None
    for p, (typ, size, fr) in zip(pts, comps):
        if cnt >= 2: break
        a = fr * size; b = size - a; k = int(np.sum(p < a))
        if typ == 'K1':
            if k == 1: cnt += 1; holder = 'K1'
            continue
        if typ == 'G1':
            pre = psi1(size)
            if cnt == 0:
                if k == 0: dpsi += psi1(b) - pre
                elif k == 1: dpsi += phi1 - pre; cnt = 1
                else: dpsi += psi2(a) - pre; cnt = 2
            else:
                if k == 0: dpsi += psi1(b) - pre
                else: dpsi += psi1(a) - pre; cnt = 2
        else:
            pre = psi2(size)
            if k == 0: dpsi += psi2(b) - pre
            elif k == 1: dpsi += phi1 + psi1(b) - pre; cnt += 1
            else: dpsi += psi2(a) - pre; cnt = 2
    if cnt == 2: fb_gen = 2
    else:
        nf = len(fresh)
        if cnt == 0:
            if nf == 0: fb_gen = 0
            elif nf == 1: fb_gen = 1; dS = 1
            else: fb_gen = 2; dpsi += psi2(x)
        else:
            if nf == 0: fb_gen = 1; dS = 1; dpsi -= phi1
            else: fb_gen = 2; dpsi += psi1(x)
    return fb_true, fb_gen, dS + dpsi


def exact_drift(comps, x):
    """exact E[dS + dPsi] by the scan recursion over (P0, P1) -- Poisson formulas only."""
    P0, P1 = 1.0, 0.0; R = 0.0
    for typ, size, fr in comps:
        a = fr * size; b = size - a
        if typ == 'K1':
            P0, P1 = (1 - fr) * P0, fr * P0 + (1 - fr) * P1
            continue
        if typ == 'G1':
            den = p1(size); q0 = exp(-a) * p1(b) / den; q1 = a * exp(-a) / den; q2 = p2(a) / den
            pre = psi1(size)
            R += P0 * (q0 * (psi1(b) - pre) + q1 * (phi1 - pre) + q2 * (psi2(a) - pre))
            R += P1 * (q0 * (psi1(b) - pre) + (1 - q0) * (psi1(a) - pre))
            P0, P1 = q0 * P0, q1 * P0 + q0 * P1
        else:
            den = p2(size); q0 = exp(-a) * p2(b) / den; q1 = a * exp(-a) * p1(b) / den; q2 = p2(a) / den
            pre = psi2(size)
            g = q0 * (psi2(b) - pre) + q1 * (phi1 + psi1(b) - pre) + q2 * (psi2(a) - pre)
            R += (P0 + P1) * g
            P0, P1 = q0 * P0, q1 * P0 + q0 * P1
    R += P0 * (x * exp(-x) + p2(x) * psi2(x)) + P1 * (exp(-x) * (1 - phi1) + p1(x) * psi1(x))
    return R


def rand_config():
    m = rng.integers(0, 5)
    comps = []
    for _ in range(m):
        typ = rng.choice(['K1', 'G1', 'G2'])
        size = float(np.exp(rng.uniform(np.log(0.01), np.log(6))))
        fr = float(rng.choice([1.0, rng.uniform(0.001, 1.0)]))
        comps.append((typ, size, fr))
    x = float(rng.choice([0.0, np.exp(rng.uniform(np.log(0.01), np.log(4)))]))
    return comps, x


if __name__ == '__main__':
    # (A) literal Monte Carlo vs exact recursion on fixed configurations
    tests = [([('K1', 0.35, 0.6), ('G1', 1.8, 0.39), ('G2', 2.9, 0.38), ('G1', 0.6, 0.75)], 0.85),
             ([('G2', 0.4, 0.5), ('G1', 3.0, 0.01)], 1.2),
             ([('G1', 0.05, 1.0), ('G2', 5.0, 0.2)], 0.0),
             ([], 1.27)]
    NMC = 60000
    for comps, x in tests:
        vals = np.empty(NMC); mism = 0
        for i in range(NMC):
            ft, fg, v = literal_slot(comps, x)
            mism += (ft != fg); vals[i] = v
        ex = exact_drift(comps, x)
        se = vals.std() / np.sqrt(NMC)
        print(f"config {comps} x={x}: feedback mismatches {mism}/{NMC}; MC mean {vals.mean():.5f} +- {2*se:.5f} (2SE); "
              f"exact {ex:.5f}; z = {(vals.mean()-ex)/se:.2f}")
    # (B) exact drift over random configurations: max must be <= c
    best = -1; arg = None
    for i in range(200000):
        comps, x = rand_config()
        v = exact_drift(comps, x)
        if v > best: best, arg = v, (comps, x)
    print(f"max exact one-slot drift over 200000 random configurations: {best:.6f} (c = {c}); at {arg}")
