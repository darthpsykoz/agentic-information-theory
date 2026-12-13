#!/usr/bin/env python3
"""Examples for the 'cooperation-tight' DM-MAC theorem (Claim 4 of the 2026-12-12 claude attempt).

For a DM-MAC W whose cooperative capacity Cbar = max_{P_{X1X2}} I(X1X2;Y) is attained by a
product input P1 x P2, the theorem says that at relative-interior sum-face points covered by
that product (individual constraints slack) the second-order region is the half-plane
L1 + L2 <= sqrt(Vbar) Phi^{-1}(eps), with Vbar the (cooperative) conditional information variance.

This script checks, in floating point (bits):
  (1) KKT identity: under a product cooperative CAID, Var[i12] (i.i.d. ensemble) equals the
      conditional variance E[Var(i12 | X1,X2)], i.e. the cross-codeword interaction term vanishes.
      Contrast: binary adder MAC (not cooperation-tight), where the two differ by 1/4.
  (2) Noisy AND (multiplying) MAC Y = (X1 AND X2) xor N, N ~ Bern(delta): the union over
      product CAIDs (pq = 1/2) of the open sum-face intervals (Cbar - I2, I1) -- which points of
      the sum face are covered by Claim 4 without time sharing.
  (3) Dispersion values for the noisy XOR MAC and an additive-noise MAC over Z_3.

Usage: python3 coop_tight_examples.py
"""
import itertools
import math
import numpy as np


def h(p):
    return 0.0 if p <= 0 or p >= 1 else -p * math.log2(p) - (1 - p) * math.log2(1 - p)


def stats(W, P1, P2):
    """W[x1][x2] = output pmf (dict y->prob). Returns I12, Var(i12), E Var(i12|x), I1, I2."""
    X1, X2 = range(len(P1)), range(len(P2))
    Ys = sorted({y for a in X1 for b in X2 for y in W[a][b]})
    PY = {y: sum(P1[a] * P2[b] * W[a][b].get(y, 0) for a in X1 for b in X2) for y in Ys}
    PYx2 = {(y, b): sum(P1[a] * W[a][b].get(y, 0) for a in X1) for y in Ys for b in X2}
    PYx1 = {(y, a): sum(P2[b] * W[a][b].get(y, 0) for b in X2) for y in Ys for a in X1}
    m = m2 = cv = I1 = I2 = 0.0
    for a in X1:
        for b in X2:
            pab = P1[a] * P2[b]
            if pab == 0:
                continue
            vals = [(w, math.log2(w / PY[y])) for y, w in W[a][b].items() if w > 0]
            mu = sum(w * v for w, v in vals)
            cv += pab * sum(w * (v - mu) ** 2 for w, v in vals)
            m += pab * mu
            m2 += pab * sum(w * v * v for w, v in vals)
            I1 += pab * sum(w * math.log2(w / PYx2[(y, b)]) for y, w in W[a][b].items() if w > 0)
            I2 += pab * sum(w * math.log2(w / PYx1[(y, a)]) for y, w in W[a][b].items() if w > 0)
    return m, m2 - m * m, cv, I1, I2


def noisy_and(delta):
    W = [[None, None], [None, None]]
    for a, b in itertools.product((0, 1), repeat=2):
        s = a & b
        W[a][b] = {s: 1 - delta, 1 - s: delta} if delta > 0 else {s: 1.0}
    return W


def noisy_xor(delta):
    W = [[None, None], [None, None]]
    for a, b in itertools.product((0, 1), repeat=2):
        s = a ^ b
        W[a][b] = {s: 1 - delta, 1 - s: delta}
    return W


def adder(_):
    return [[{a + b: 1.0} for b in (0, 1)] for a in (0, 1)]


def zq_additive(pz):
    q = len(pz)
    return [[{(a + b + z) % q: pz[z] for z in range(q)} for b in range(q)] for a in range(q)]


def part1():
    print("(1) Var[i12] (iid) vs conditional variance E Var(i12|X1,X2), bits^2")
    cases = [
        ("noisy XOR d=0.11, uniform", noisy_xor(0.11), [0.5, 0.5], [0.5, 0.5]),
        ("noisy XOR d=0.11, p=0.5,q=0.8", noisy_xor(0.11), [0.5, 0.5], [0.2, 0.8]),
        ("noisy AND d=0.1, p=q=2^-1/2", noisy_and(0.1), [1 - 2 ** -0.5, 2 ** -0.5], [1 - 2 ** -0.5, 2 ** -0.5]),
        ("noisy AND d=0.1, p=0.9,q=5/9", noisy_and(0.1), [0.1, 0.9], [1 - 5 / 9, 5 / 9]),
        ("Z3 additive pz=(.7,.2,.1), uniform", zq_additive([0.7, 0.2, 0.1]), [1 / 3] * 3, [1 / 3] * 3),
        ("binary adder (NOT coop-tight), uniform", adder(0), [0.5, 0.5], [0.5, 0.5]),
    ]
    for name, W, P1, P2 in cases:
        I12, var, cv, I1, I2 = stats(W, P1, P2)
        print(f"  {name:40s} I12={I12:.6f} Var={var:.6f} condVar={cv:.6f} diff={var-cv:.2e} I1={I1:.4f} I2={I2:.4f}")
    print()


def part2(delta=0.1, N=20000):
    print(f"(2) Noisy AND MAC, delta={delta}: sum-face coverage by single product CAIDs (pq=1/2)")
    Cbar = 1 - h(delta)
    lo_min, hi_max = 1.0, 0.0
    intervals = []
    for p in np.linspace(0.5, 1.0, N + 1)[1:-1]:
        q = 0.5 / p
        P1 = [1 - p, p]; P2 = [1 - q, q]
        I12, var, cv, I1, I2 = stats(noisy_and(delta), P1, P2)
        assert abs(I12 - Cbar) < 1e-9
        if I1 + I2 > Cbar:
            lo, hi = Cbar - I2, I1
            intervals.append((lo, hi))
    # symmetric counterpart (swap users)
    intervals += [(Cbar - b, Cbar - a) for a, b in intervals]
    intervals.sort()
    cover_lo = min(a for a, _ in intervals); cover_hi = max(b for _, b in intervals)
    # check union is an interval (no gaps)
    reach = intervals[0][1]; gap = False
    for a, b in intervals[1:]:
        if a > reach + 1e-9:
            gap = True
        reach = max(reach, b)
    print(f"  Cbar={Cbar:.6f};  union of open face intervals = ({cover_lo:.6f}, {cover_hi:.6f}) for R1; gaps: {gap}")
    print(f"  face endpoints if the union reached the axes: (0, {Cbar:.6f})\n")


def part3():
    print("(3) Second-order sum coefficients sqrt(V) Phi^{-1}(eps), eps=1e-3, bits")
    from scipy.stats import norm
    z = norm.ppf(1e-3)
    d = 0.11
    V = d * (1 - d) * math.log2((1 - d) / d) ** 2
    print(f"  noisy XOR d={d}: Cbar={1-h(d):.6f}, V={V:.6f}, coefficient={math.sqrt(V)*z:.4f}")
    pz = [0.7, 0.2, 0.1]
    m = sum(p * -math.log2(p) for p in pz)
    V3 = sum(p * math.log2(p) ** 2 for p in pz) - m * m
    print(f"  Z3 additive pz={pz}: Cbar={math.log2(3)-m:.6f}, V={V3:.6f}, coefficient={math.sqrt(V3)*z:.4f}")
    print(f"  noisy AND d=0.1: V = BSC dispersion = {0.1*0.9*math.log2(9)**2:.6f}")


if __name__ == "__main__":
    part1(); part2(); part2(0.0, 4000); part3()
