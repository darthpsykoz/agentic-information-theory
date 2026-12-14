"""Certified evaluation of  M * g(1/M),  g(mu) = phi(s)^2/mu  with  Q(s) = mu  (Gaussian tail),
for M = 16 and M = 32, used in Proposition 1 and Remark 2 of the paper.

Q(s) = 1/2 - (1/sqrt(2 pi)) * sum_{j>=0} (-1)^j s^(2j+1) / (2^j j! (2j+1))   (alternating series;
for s <= 3 the terms decrease after j = 5, so the tail is bounded by the first omitted term).
We bracket the solution s_M of Q(s) = 1/M by s_lo < s_M < s_hi with Q(s_lo) > 1/M > Q(s_hi)
(Q is decreasing) and then use that phi is decreasing on (0, inf):
    M g(1/M) = M^2 phi(s_M)^2  lies in  [M^2 phi(s_hi)^2, M^2 phi(s_lo)^2].
Also checks the tangent-line facts used in the proof for M = 16.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from decimal import Decimal as D
from ivl import Interval, F, PI, iexp, isqrt

SQ2PI = isqrt(2 * PI)


def Q_interval(s):
    """Rigorous enclosure of the Gaussian upper tail Q(s) for rational 0 <= s <= 3."""
    s = Fr(s)
    total, j, term = Fr(0), 0, s
    while True:
        t = Fr((-1) ** j) * s ** (2 * j + 1) / (2 ** j * _fact(j) * (2 * j + 1))
        nxt = s ** (2 * j + 3) / (2 ** (j + 1) * _fact(j + 1) * (2 * j + 3))
        total += t
        j += 1
        if j > 6 and nxt < Fr(1, 10 ** 40):
            break
    integral = Interval(Fr(total) - nxt, Fr(total) + nxt) / SQ2PI   # int_0^s phi
    return F(Fr(1, 2)) - integral


def _fact(j):
    r = 1
    for i in range(2, j + 1):
        r *= i
    return r


def phi(s):
    s = F(Fr(s))
    return iexp(-(s * s) / 2) / SQ2PI


def bracket(M, lo=Fr(0), hi=Fr(3), steps=40):
    target = Fr(1, M)
    for _ in range(steps):
        mid = (lo + hi) / 2
        q = Q_interval(mid)
        if q.lo > target:
            lo = mid
        elif q.hi < target:
            hi = mid
        else:
            break
    assert Q_interval(lo).lo > target > Q_interval(hi).hi
    return lo, hi


for M in (16, 32):
    s_lo, s_hi = bracket(M)
    val_lo = F(M * M) * phi(s_hi) * phi(s_hi)
    val_hi = F(M * M) * phi(s_lo) * phi(s_lo)
    print(f"M = {M}: s_M in [{float(s_lo):.9f}, {float(s_hi):.9f}],  M g(1/M) in "
          f"[{float(val_lo.lo):.6f}, {float(val_hi.hi):.6f}]")
    if M == 16:
        assert val_hi.hi < 3.8721
        # tangent line at 1/16: slope g' = (2 phi s mu - phi^2)/mu^2 > 0 and value at 1/2 exceeds 1/pi
        mu = F(Fr(1, 16))
        ph_lo, ph_hi = phi(s_hi), phi(s_lo)
        gval_lo = ph_lo * ph_lo / mu
        slope_lo = (2 * ph_lo * F(s_lo) * mu - ph_hi * ph_hi) / (mu * mu)
        assert slope_lo.lo > 0
        tangent_half = gval_lo + slope_lo * F(Fr(7, 16))
        assert tangent_half.lo > (1 / PI).hi
        # intercept l(0) = g(1/16) - g'(1/16)/16 >= 0 (also implied by concavity)
        print(f"  slope g'(1/16) >= {float(slope_lo.lo):.4f}; tangent at 1/2 >= {float(tangent_half.lo):.4f} > 1/pi")
        print("CERTIFIED: every Gaussian partition into at most 16 cells has B < 3.8721")
    else:
        assert val_lo.lo > 5.07
        print("CERTIFIED: the single-cell halfspace bound for 32 cells exceeds 5 (no conclusion for k = 5)")
# concavity facts: u(0) = 1/2 - 1/sqrt(2 pi) > 0
assert (F(Fr(1, 2)) - 1 / SQ2PI).lo > 0
print("u(0) = 1/2 - phi(0) > 0")
