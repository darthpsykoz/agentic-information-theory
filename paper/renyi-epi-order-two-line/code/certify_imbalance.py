"""Certificate for the imbalance lemma: every minimizing pair for c*(2,1)
has t = V/U < 1.05, where U, V are the squared L2 norms (t >= 1 after
exchanging the inputs).

The argument is the Fourier-cap argument of the paper (Appendix on the
imbalance lemma).  Transcendental constants come from mpmath interval
arithmetic (mpmath.iv); every decision is an exact rational inequality.  The
cap parameter z is chosen on the grid (1/2000)Z by a floating-point
golden-section search, which only selects parameters.  The interval
[1.05, 4.6] of ratios is covered by dyadic boxes (near range [1.05, 1.17]
with the refined three-term bound, far range [1.17, 4.6] with the two-term
bound).  Ratios t > 4.6 are excluded by Young's inequality M <= U.

The witness value 0.954187 exceeds c*(2,1): certify_trial.py proves
c*(2,1) <= 1/(2 J(v)^2) < 0.954175.

Run:  python3 -I certify_imbalance.py     (needs mpmath; about 1 s)
"""
from fractions import Fraction as Fr
from functools import lru_cache
import math

import mpmath
from mpmath import iv

iv.dps = 30
WITNESS = Fr(954187, 10**6)     # c*(2,1) < 0.954175 < WITNESS (certify_trial.py)


def to_fr(x):
    sign, man, exp, _ = mpmath.mpf(x)._mpf_
    val = Fr(man) * Fr(2) ** exp
    return -val if sign else val


@lru_cache(None)
def cap_data(k):
    """Rigorous constants for z = k/2000 with unit period.

    h = (cos 2 pi x - cos z)_+ on [-1/2, 1/2],  B = int h, Q = int h^2,
    P = h / B, P_1 = cos z + Q/B, P_2 = sin^3 z / (3 pi B),
    tail(P) = (Q/B^2 - 1)/2 = sum_{k>=1} P_k^2.
    Returns exact rationals (B_lo, B_hi, Q_hi, c_hi, Dlo) with Dlo a lower
    bound for min(P_2^2, tail - P_1^2 - P_2^2).
    """
    z = iv.mpf(k) / 2000
    s, c = iv.sin(z), iv.cos(z)
    B = (s - z * c) / iv.pi
    Q = (z / 2 - 3 * s * c / 2 + z * c * c) / iv.pi
    P1 = c + Q / B
    P2 = s**3 / (3 * iv.pi * B)
    tailm = (Q / B**2 - 1) / 2 - P1**2 - P2**2
    Dlo = min(to_fr((P2**2).a), to_fr(tailm.a))
    return to_fr(B.a), to_fr(B.b), to_fr(Q.b), to_fr(c.b), Dlo


def cap(W):
    """Cap x >= F_1 for any even nonincreasing density F on [-1/2,1/2]
    with int F^2 <= W, plus lower bound b on B and deletion bound D."""
    W = float(W)

    def obj(z):
        s, c = math.sin(z), math.cos(z)
        B = (s - z * c) / math.pi
        Q = (z / 2 - 1.5 * s * c + z * c * c) / math.pi
        return c + (B * W + Q / B) / 2
    a, b = 0.3, 3.0
    g = (math.sqrt(5) - 1) / 2
    for _ in range(80):
        c1, c2 = b - g * (b - a), a + g * (b - a)
        if obj(c1) < obj(c2):
            b = c2
        else:
            a = c1
    k = round((a + b) / 2 * 2000)
    Blo, Bhi, Qhi, chi, Dlo = cap_data(k)
    return Blo, Bhi, Qhi, chi, Dlo


def certify(l, rr, near):
    """True if every pair with t in [l, rr] has ratio > WITNESS."""
    U = Fr(round(22200 / math.sqrt(rr)), 10000) if near else Fr(19, 10)
    assert U >= Fr(19, 10)       # supports then fit in [-1/2, 1/2]
    S = (U - 1) / 2
    R = (U * rr - 1) / 2
    out = []
    for W in (U, U * rr):
        Blo, Bhi, Qhi, chi, Dlo = cap(W)
        xcap = chi + (Bhi * W + Qhi / Blo) / 2
        out.append((xcap, Blo, Dlo))
    (x, bf, Df), (y, bg, Dg) = out
    X, Y = x * x, y * y
    p, q = S - X, R - Y
    if not (0 < p < X and q > 0):
        return False
    H = X * Y + p * min(q, Y)
    if near:
        j = Fr(3, 1000)
        if not (0 < 2 * Df < p and 0 < 2 * Dg < q and min(x, y) > j):
            return False
        a = (2 * x - j) * (2 * (y - j) ** 2 - R)     # lower bound of dH/dx
        d = (2 * y - j) * (2 * (x - j) ** 2 - S)     # lower bound of dH/dy
        if min(a, d) <= 0:
            return False
        mm, nn = q - Dg, p - Df
        save_small = Df * mm * a * bf / (a * bf + mm) + Dg * nn * d * bg / (d * bg + nn)
        H -= min(j * a, j * d, save_small)
    # ratio >= U^2 t^2 / (M^2 (1+t^2)) >= U^2 l^2 / ((1+2H)^2 (1+l^2))
    return WITNESS * (1 + 2 * H) ** 2 * (1 + l * l) < (U * l) ** 2


def cover(l, rr, near, depth=0):
    if certify(l, rr, near):
        return 1
    if depth > 30:
        raise RuntimeError(f"failed at [{float(l)}, {float(rr)}]")
    mid = (l + rr) / 2
    return cover(l, mid, near, depth + 1) + cover(mid, rr, near, depth + 1)


if __name__ == "__main__":
    # t > 4.6: ratio >= t^2/(1+t^2) > WITNESS (Young: M <= U).
    assert Fr(46, 10) ** 2 / (1 + Fr(46, 10) ** 2) > WITNESS
    # Support bounds (paper, imbalance appendix): U L_f, U L_g <= 1.83 < 1.9 for every t >= 1
    # (chord (1+s)^{3/2} <= 1 + 1.83 s on [0,1]; checked exactly at s = 1 and
    #  convexity), hence supports fit in a unit period when U >= 1.9.
    assert (1 + Fr(183, 100)) ** 2 > 8          # (1+1)^{3/2} = sqrt 8 <= 2.83
    n1 = cover(Fr(105, 100), Fr(117, 100), True)
    n2 = cover(Fr(117, 100), Fr(46, 10), False)
    print("certified boxes: near", n1, " far", n2)
    print("Imbalance exclusion t in [1.05, 4.6] CERTIFIED (with witness 0.954187)")
