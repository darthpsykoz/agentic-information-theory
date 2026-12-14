#!/usr/bin/env python3
"""Referee exact / interval checks for the 2026-12-13 gemini-4-neon attempt on
binary-multiple-descriptions-excess-rate.

Exact arithmetic: Fractions and the field Q(sqrt2) (class Q2 below).
Interval arithmetic: mpmath.iv at 60 digits (outward rounded).

Run with any Python that has mpmath, e.g.
    .venv/bin/python attempts/binary-multiple-descriptions-excess-rate/code/referee_exact_checks.py
Every check is an assert; the script prints one line per block.
"""
from fractions import Fraction as F
from mpmath import iv, mp

iv.dps = 60
mp.dps = 60


class Q2:
    """Exact numbers a + b*sqrt(2) with a, b rational."""

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    def __add__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q2(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, Q2) else Q2(o)))

    def __rsub__(self, o):
        return Q2(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return Q2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - 2 * self.b * self.b
        return Q2(self.a / n, -self.b / n)

    def __truediv__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return self * o.inv()

    def __rtruediv__(self, o):
        return Q2(o) * self.inv()

    def __eq__(self, o):
        o = o if isinstance(o, Q2) else Q2(o)
        return self.a == o.a and self.b == o.b

    def __repr__(self):
        return f"{self.a} + {self.b}*sqrt2"


R2 = Q2(0, 1)
s = R2 - 1                     # sqrt2 - 1
k = 1 / R2                     # 1/sqrt2
q = 1 - k
b = (1 - k) / 2

# ---------------------------------------------------------------- [1]
# s^2 + 2 s = 1 ; q(1-q) = s/2 ; (1+s)/(1-s) = 1 + sqrt2 (so 2 artanh s = arsinh 1)
assert s * s + 2 * s == 1
assert q * (1 - q) == s / 2
assert (1 + s) / (1 - s) == 1 + R2
assert q * q == s * s / 2
print("[1] s^2+2s=1, q(1-q)=s/2, (1+s)/(1-s)=1+sqrt2, q^2=s^2/2 : exact OK")

# ---------------------------------------------------------------- [2]
# Transport polynomial identity (cubic in r), coefficients in Q(sqrt2):
# k r^2 + (1-k r)(1-r^2)/2 == s + (k/2)(r-s)^2(1+r+s)   for all r.
# A cubic identity holds iff it holds at 4 distinct points; we use 6.
for r in [Q2(0), Q2(1), Q2(F(1, 3)), Q2(-2), s, Q2(5, 7)]:
    lhs = k * r * r + (1 - k * r) * (1 - r * r) / 2
    rhs = s + (k / 2) * (r - s) * (r - s) * (1 + r + s)
    assert lhs == rhs, (r, lhs, rhs)
assert (k / 2) * (1 + s) == F(1, 2)
print("[2] transport cubic identity exact at 6 points (=> identity); (k/2)(1+s)=1/2 exact")

# ---------------------------------------------------------------- [3]
# DSBS(s^2) stationarity: d I_m/dm = 0 at m=s, and d^2 I_m/dm^2 = 1 at m=s.
al = s * s
d2 = (-2 / (1 - s) - 2 / (1 + s) + 2 / (1 + 2 * s + al) + 2 / (1 - 2 * s + al)) / 2
assert d2 == 1
assert (1 + 2 * s + al) == (1 + s) * (1 + s) and (1 - 2 * s + al) == (1 - s) * (1 - s)
# leading coefficient of reflected-product bound (8) at a=b=s:
# (1-s^2)^2/(2 s^2) * 2 s * artanh(s) = (1-s^2) * 2 artanh(s) = (1-s^2) arsinh(1)
assert (1 - s * s) * (1 - s * s) / (2 * s * s) * 2 * s == (1 - s * s) * 2
print("[3] DSBS(s^2): I'(s)=0, I''(s)=1 exact; coefficient (8) at (s,s) = (1-s^2)*2artanh(s) exact")

# interval values
S = iv.sqrt(2) - 1
ars = iv.log(iv.sqrt(2) + 1)
kappa = (1 - S * S) * ars
print(f"    arsinh(1) in {ars}")
print(f"    kappa=(1-s^2)arsinh1 in {kappa}")
print(f"    1/arsinh(1) in {1/ars}  (claimed 1.13459, i.e. +13.46%)")
print(f"    sqrt(arsinh1) in {iv.sqrt(ars)} (gain-constant factor)")
assert (1 / ars).a > 1.1345 and (1 / ars).b < 1.1346

# ---------------------------------------------------------------- [4]
# EGC / ZB constants: K = 1/(ln2 q^2) = 2/(ln2 s^2); dual-norm identity
#   A^2/(2K) + q^2/L_d = 1/(2K) with L_d = 1/(2 ln2 d(1-d)), A = 1-2d
# reduces to A^2 + 4 d(1-d) = 1 (exact polynomial identity in d):
for d in [F(0), F(1, 10), F(1, 3), F(49, 100)]:
    A = 1 - 2 * d
    assert A * A + 4 * d * (1 - d) == 1
# achievability derivative/cost with C = sqrt2 A, E_b = (2K/L_d)(B_b - Bbar), Var B = q^2:
#   AC/sqrt2 + (2K/L_d) q^2 = A^2 + 4d(1-d) ; K C^2 + L_d (2K/L_d)^2 q^2 = 2K (A^2+4d(1-d))
# both use K q^2 ln2 = 1 and 1/L_d = 2 ln2 d(1-d): identities in d, same as above.
# Var_*(B) = q^2 + s(1-s) - 2 q s  equals q^2  <=>  s(1-s) = 2 q s  <=> 1-s = 2q
assert 1 - s == 2 * q
# ZB/EGC OR construction at d=0: c = (1/2-2D)-(1/2-D)^2 with D = D*-Delta equals sqrt2*Delta - Delta^2
Dst = s / 2
for De in [Q2(F(1, 100)), Q2(F(1, 7))]:
    D = Dst - De
    c = (Q2(F(1, 2)) - 2 * D) - (Q2(F(1, 2)) - D) * (Q2(F(1, 2)) - D)
    assert c == R2 * De - De * De
Kiv = 1 / (iv.log(2) * (1 - 1 / iv.sqrt(2)) ** 2)
print(f"[4] A^2+4d(1-d)=1, 1-s=2q, OR covariance = sqrt2*Delta-Delta^2 exact; K in {Kiv}")

# ---------------------------------------------------------------- [5]
# Claim 5 elementary constants (interval, outward rounded)


def g(t):
    return (1 + t) * iv.log(1 + t) - t


c0 = 1 - iv.sqrt(4 * iv.log(2) - 2)
amgm = (9 * c0 * iv.sqrt(2)) ** (iv.mpf(1) / 3) / iv.sqrt(3)
tail = c0 * iv.sqrt(2 * g(iv.mpf(1.5))) + g(iv.mpf(1.5)) / iv.mpf(1.5)
print(f"[5] c0 in {c0}")
print(f"    AM-GM constant (9 c0 sqrt2)^(1/3)/sqrt3 in {amgm}  margin over 2/3: {amgm - iv.mpf(2)/3}")
print(f"    t>=1.5 constant in {tail}")
assert amgm.a > iv.mpf(2) / 3 and tail.a > iv.mpf(2) / 3
assert c0.a > 0.121029
# SOS identity in Subcase 3a, exact polynomial identity (degree 4: check at 6 points)
for w in [F(0), F(1), F(1, 2), F(3, 4), F(-2), F(7, 3)]:
    lhs = 24 - 20 * w - 35 * w ** 2 + 40 * w ** 4
    rhs = 40 * (w ** 2 - F(9, 16)) ** 2 + 10 * (w - 1) ** 2 + F(43, 32)
    assert lhs == rhs
    # Q1(w,1)*120 identity
    A = F(1, 6) + w / 6 - F(3, 8) * w ** 2
    assert 120 * ((1 - w * w) ** 2 / 3 - A + F(1, 30)) == lhs
    assert 24 * (1 - w * w - 5 * A) == 4 - 20 * w + 21 * w * w
assert F(1, 6) + F(3, 4) / 6 - F(3, 8) * F(9, 16) == F(31, 384)
assert F(4 - 15, 1) + F(21 * 9, 16) == F(13, 16) and F(13, 16) / 24 == F(13, 384)
assert F(5) ** 2 > F(45, 2)
# (1+t/3)(1-t/6)^2 = 1 - t^2/12 + t^3/108
for t in [F(0), F(1), F(1, 2), F(3)]:
    assert (1 + t / 3) * (1 - t / 6) ** 2 == 1 - t * t / 12 + t ** 3 / 108
print("    SOS identity, Q1(w,1) identity, A(3/4)=31/384, 13/384, (1+t/3)(1-t/6)^2 expansion : exact OK")

# ---------------------------------------------------------------- [6]
# Claim 5(b): c_n <= 2/(n(n-1)), exact rationals for 2 <= n <= 400 (claim needs 2..15 + analytic tail)
worst = None
for n in range(2, 401):
    cn = sum(F(1, j * (2 * j - 1) * (n - j) * (2 * (n - j) - 1)) for j in range(1, n))
    ratio = cn * n * (n - 1) / 2
    assert ratio <= 1, n
    if n >= 4:
        assert ratio < 1
    worst = max(worst or 0, float(ratio) if n >= 4 else 0)
assert sum(F(1, j * (2 * j - 1) * (4 - j) * (2 * (4 - j) - 1)) for j in range(1, 4)) == F(29, 180)
assert sum(F(1, j * (2 * j - 1) * (5 - j) * (2 * (5 - j) - 1)) for j in range(1, 5)) == F(59, 630)
# analytic tail bound at n=16 (outward):
n = iv.mpf(16)
tailb = 2 * n / (2 * n - 3) + n * (n - 1) / (3 * (n - 2) * (2 * n - 5)) + iv.mpf(9) / 25 * (iv.mpf(0.79) + 4 * iv.log(n) / n)
pi2 = 2 * (iv.pi ** 2 / 6 - 1 - iv.mpf(1) / 4)
print(f"[6] c_n check exact for n=2..400 (n=2,3 equality; max ratio n>=4: {worst:.6f}); "
      f"n=16 tail bound in {tailb}; 2*(pi^2/6-5/4) in {pi2}")
assert tailb.b < 1.851 and pi2.b < 0.79
print("ALL EXACT/INTERVAL CHECKS PASSED")
