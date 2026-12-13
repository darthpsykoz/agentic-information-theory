"""Noisy preprocessing + long repetition for qubit Pauli channels (Z letters).

Pauli law P = (p0, px, py, pz).  Letter (I + xZ)/2, |x| <= 1.
Bob:  BSC with reliability eta = p0 + pz - px - py;  A_B(x) = sqrt(1 - eta^2 x^2).
Eve:  two orthogonal Kraus-label blocks (I,Z) and (X,Y); block (u,v) has weight
      w = u+v and normalised state tau(x) = (I + r Z + d x X)/2 with
      r = (u-v)/(u+v), d = 2 sqrt(uv)/(u+v).  Exactly,
      Tr sqrt(tau(x)) sqrt(tau(-x)) = 1 - (1 - d sqrt(1-x^2)) d^2 x^2/(r^2 + d^2 x^2).
A_E(x) = sum_blocks w * (that).   P(N) > 0 if A_B(x) < A_E(x) for some x.

Local (x -> 0) condition:  eta^2 > sum_blocks 2uv / M(u,v)  with
  M = ((sqrt u + sqrt v)/2)^2   (Wigner-Yanase / Hellinger mean)   -> this attempt
  M = logarithmic mean                                              -> single-use (12-02/12-03)
  M = arithmetic mean (u+v)/2                                       -> measured less-noisy (12-04)

Part 1: the three thresholds for depolarizing, BB84 (independent X/Z flips) and
        two-Pauli (X,Z) laws.
Part 2: float check that min over x in (0,1] of ln A_B - ln A_E changes sign at the
        local (WY) threshold, i.e. interior x does not beat x -> 0 (grid evidence).
Part 3: exact rational certificates A_B(x) < A_E(x) (outward-rounded square roots).
"""
from fractions import Fraction as Fr
from math import isqrt, log, sqrt
import numpy as np
from scipy.optimize import brentq

LAWS = {
    "depolarizing": (lambda t: (1 - t, t / 3, t / 3, t / 3), 0.3),
    "bb84": (lambda t: ((1 - t) ** 2, t * (1 - t), t * t, t * (1 - t)), 0.2),
    "two-pauli": (lambda t: (1 - t, t / 2, 0 * t, t / 2), 0.33),
}

def metric(u, v, mean):
    if u == 0 or v == 0:
        return 0.0
    M = {"AM": (u + v) / 2, "WY": ((sqrt(u) + sqrt(v)) / 2) ** 2,
         "LM": (u - v) / log(u / v) if u != v else u}[mean]
    return 2 * u * v / M

def local_margin(P, mean):
    p0, px, py, pz = P
    return (p0 + pz - px - py) ** 2 - metric(p0, pz, mean) - metric(px, py, mean)

def gap(P, x):
    p0, px, py, pz = P
    eta = p0 + pz - px - py
    AB = np.sqrt(1 - (eta * x) ** 2)
    AE = 0.0
    for u, v in ((p0, pz), (px, py)):
        if u + v == 0:
            continue
        w = u + v; r = (u - v) / w; d = 2 * np.sqrt(u * v) / w
        AE = AE + w * (1 - (1 - d * np.sqrt(1 - x * x)) * d * d * x * x / (r * r + d * d * x * x))
    return np.log(AB) - np.log(AE)

# ---- exact part -----------------------------------------------------------
N = 10 ** 40
def s_lo(q):
    return Fr(isqrt(q.numerator * N * N // q.denominator), N)
def s_hi(q):
    s = s_lo(q); return s if s * s == q else s + Fr(1, N)

def certificate(P, x):
    """Return (upper bound on A_B, lower bound on A_E) in exact rationals.
    A_E is increasing in d and in sqrt(1-x^2) for fixed d^2; we bound d from
    below only through the term d*sqrt(1-x^2) (d^2 is rational)."""
    p0, px, py, pz = P
    eta = p0 + pz - px - py
    AB_hi = s_hi(1 - (eta * x) ** 2)
    AE_lo = Fr(0)
    for u, v in ((p0, pz), (px, py)):
        if u + v == 0:
            continue
        w = u + v; r = (u - v) / w; d2 = 4 * u * v / (w * w)
        t = d2 * x * x / (r * r + d2 * x * x)          # rational, in [0,1]
        dlow = s_lo(d2 * (1 - x * x))                    # lower bound on d sqrt(1-x^2)
        AE_lo += w * (1 - (1 - dlow) * t)                # 1-(1-y)t increasing in y
    return AB_hi, AE_lo

if __name__ == "__main__":
    for name, (law, hi) in LAWS.items():
        roots = {mean: brentq(lambda t: local_margin(law(t), mean), 1e-6, hi, xtol=1e-15)
                 for mean in ("LM", "WY", "AM")}
        print(name, {k: round(v, 10) for k, v in roots.items()})
        tw = roots["WY"]
        xs = np.linspace(1e-4, 1 - 1e-9, 20001)
        for t in (tw - 1e-4, tw + 1e-4, tw + 1e-3, tw + 1e-2):
            g = gap(law(t), xs)
            print("   t=%.6f  min_x gap = % .3e at x=%.4f" % (t, g.min(), xs[int(np.argmin(g))]))
    certs = [("depolarizing", Fr(2224, 10000), Fr(7, 100)),
             ("bb84", Fr(1311, 10000), Fr(5, 100)),
             ("two-pauli", Fr(2717, 10000), Fr(5, 100))]
    for name, t, x in certs:
        P = LAWS[name][0](t)
        AB, AE = certificate(P, x)
        assert AB < AE, name
        print("exact: %s t=%s x=%s  A_B <= %.15f < %.15f <= A_E" % (name, t, x, AB, AE))
