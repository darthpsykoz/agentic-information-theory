#!/usr/bin/env python3
"""Exact and interval-arithmetic certificates for every printed constant and
every algebraic identity used in the paper.

Run:  python3 -I certify_constants.py      (needs mpmath; stdlib otherwise)

Part 1  exact arithmetic in Q(sqrt 2) (class QR2 below, Fractions only):
        all scalar identities and the polynomial identities of Lemmas 7 and 9.
Part 2  exhaustive enumerations (sign / bit identities used pointwise).
Part 3  mpmath interval enclosures (iv, 40 digits) of every printed constant,
        printed with outward rounding: lower bounds DOWN, upper bounds UP.
Part 4  the numerical table (Table II): certified upper bounds from Corollary 1
        at d = 0 and certified lower bounds from the explicit Zhang-Berger
        construction of Proposition 2, both evaluated in interval arithmetic.
Every assertion must pass; the script prints CERTIFIED at the end.
"""
from fractions import Fraction as Fr
import itertools
import math

from mpmath import iv, mpf

iv.dps = 40


# ---------------------------------------------------------------- Part 1
class QR2:
    """a + b*sqrt(2) with rational a, b (exact)."""

    def __init__(self, a, b=0):
        self.a, self.b = Fr(a), Fr(b)

    def __add__(self, o):
        o = o if isinstance(o, QR2) else QR2(o)
        return QR2(self.a + o.a, self.b + o.b)
    __radd__ = __add__

    def __neg__(self):
        return QR2(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, QR2) else QR2(o)))

    def __rsub__(self, o):
        return QR2(o) - self

    def __mul__(self, o):
        o = o if isinstance(o, QR2) else QR2(o)
        return QR2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)
    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - 2 * self.b * self.b
        return QR2(self.a / n, -self.b / n)

    def __truediv__(self, o):
        o = o if isinstance(o, QR2) else QR2(o)
        return self * o.inv()

    def __rtruediv__(self, o):
        return QR2(o) * self.inv()

    def __eq__(self, o):
        o = o if isinstance(o, QR2) else QR2(o)
        return self.a == o.a and self.b == o.b

    def __repr__(self):
        return f"{self.a} + {self.b}*sqrt2"


R2 = QR2(0, 1)
s = R2 - 1                 # sqrt2 - 1
k = 1 / R2                 # 1/sqrt2
q = 1 - k                  # 1 - 1/sqrt2
b0 = (1 - k) / 2

checks = {
    "1 - s^2 = 2 s": (1 - s * s) == 2 * s,
    "k (1 + s) = 1": k * (1 + s) == 1,
    "1 - 2q = s": (1 - 2 * q) == s,
    "2 q (1 - q) = s": 2 * q * (1 - q) == s,
    "(1 - q)^2 = 1/2": (1 - q) * (1 - q) == Fr(1, 2),
    "q = s/sqrt2": q == s / R2,
    "1/2 - s - q^2 = 0": (Fr(1, 2) - s - q * q) == 0,
    "s^2 / q^2 = 2": (s * s) / (q * q) == 2,
    "(1+s)/(1-s) = 1 + sqrt2": (1 + s) / (1 - s) == 1 + R2,
    "(1+s)^2 = 1 + 2s + s^2 (DSBS remark)": (1 + s) * (1 + s) == 1 + 2 * s + s * s,
    "4q + 2qs = sqrt2  (ZB covariance slope = s)": (4 * q + 2 * q * s) == R2,
    "-1 + 4q + 2qs = s": (-1 + 4 * q + 2 * q * s) == s,
    "2k - k^2 > 0 (= sqrt2 - 1/2)": (2 * k - k * k) == R2 - Fr(1, 2),
    "1/(2K) + s^2/(2L) = 1/K  <=>  q^2/2 + s^2/4 = q^2  (times ln2)":
        (q * q / 2 + s * s / 4) == q * q,
    "D*(d) = 2d - 1/2 + (1-2d)/sqrt2 (ZB hyperbola, symbolic in d: coefficients)":
        (s / 2 == Fr(-1, 2) + 1 / R2) and (1 - s == 2 - 2 / R2),
}
for name, ok in checks.items():
    assert ok, name
    print(f"[exact] {name}: OK")


# polynomials in one variable r with QR2 coefficients
def padd(p, r_):
    n = max(len(p), len(r_))
    return [(p[i] if i < len(p) else QR2(0)) + (r_[i] if i < len(r_) else QR2(0)) for i in range(n)]


def pmul(p, r_):
    out = [QR2(0)] * (len(p) + len(r_) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(r_):
            out[i + j] = out[i + j] + x * y
    return out


def pscale(p, c):
    return [c * x for x in p]


r = [QR2(0), QR2(1)]
one = [QR2(1)]
lhs = padd(pmul(pscale(r, k), r),
           pscale(pmul(padd(one, pscale(r, -k)), padd(one, pscale(pmul(r, r), -1))), Fr(1, 2)))
rs = padd(r, [-s])
rhs = padd([s], pscale(pmul(pmul(rs, rs), padd([1 + s], r)), k / 2))
diff = padd(lhs, pscale(rhs, -1))
assert all(c == 0 for c in diff), diff
print("[exact] Lemma 7 transport identity  k r^2 + (1-kr)(1-r^2)/2 = s + (k/2)(r-s)^2(1+r+s): OK")


# multivariate polynomial identity of Lemma 9, variables (u, y, c):
# m1 = q+u+y, m2 = q+u-y, r11 = m1 m2 + c,
#   P(Y1 != Y2) = m1 + m2 - 2 r11 = s + 2 s u - 2u^2 + 2y^2 - 2c,
#   r00 - r11   = 1 - m1 - m2     = s - 2u.
# Both sides are polynomials of degree <= 2 in (u, y, c); exact agreement on the
# 3x3x3 grid {0,1,2}^3 (with QR2 arithmetic) proves the identity (a nonzero polynomial
# of degree <= 2 in each variable cannot vanish on a 3x3x3 grid).
for u, y, c in itertools.product(range(3), repeat=3):
    m1, m2 = q + u + y, q + u - y
    r11 = m1 * m2 + c
    assert (m1 + m2 - 2 * r11) == (s + 2 * s * u - 2 * u * u + 2 * y * y - 2 * c)
    assert (1 - m1 - m2) == (s - 2 * u)
    # complement: u -> s - u
    assert ((1 - m1) + (1 - m2)) / 2 - q == s - u
print("[exact] Lemma 9 parametrisation identities (degree-2, 27-point grid): OK")

# EGC construction (Prop. 2): masses (1/2, D, D, 1/2 - 2D), D = s/2 - Delta, X = OR
for Delta in [Fr(0), Fr(1, 100), Fr(3, 7)]:
    D = s / 2 - Delta
    m = Fr(1, 2) - D                    # P(Y1 = 1) = r10 + r11
    c = (Fr(1, 2) - 2 * D) - m * m
    assert m == q + Delta
    assert c == R2 * Delta - Delta * Delta
# ZB slice (Prop. 2): masses (1/2+u, D, D, 1/2-u-2D), D = s/2 - 2qu
for u in [Fr(0), Fr(1, 100), Fr(2, 9)]:
    D = s / 2 - 2 * q * u
    m = (Fr(1, 2) - u - 2 * D) + D
    c = (Fr(1, 2) - u - 2 * D) - m * m
    assert m == q - s * u
    assert c == s * u - s * s * u * u
print("[exact] EGC and ZB construction moments: OK")

# ---------------------------------------------------------------- Part 2
for y0, a, b in itertools.product((-1, 1), repeat=3):
    assert 1 - y0 * (a + b) / 2 == (y0 != a) + (y0 != b)
    assert abs(y0 - a) + abs(y0 - b) >= abs(2 * y0 - a - b)
    assert (y0 != a) + (y0 != b) >= (a != b)
for y0, y1, y2 in itertools.product((0, 1), repeat=3):
    f = (y0 != y1) + (y0 != y2) - (y1 == 0 and y2 == 0) + (y1 == 1 and y2 == 1) - 2 * y0 + 1
    assert f >= 0
print("[enum] sign identities and pointwise transport inequality (Lemma 9 (i)): OK")


# ---------------------------------------------------------------- Part 3
def down(x, nd=6):
    v = math.floor(float(x.a) * 10 ** nd) / 10 ** nd
    assert iv.mpf(v) <= x.a
    return f"{v:.{nd}f}"


def up(x, nd=6):
    v = math.ceil(float(x.b) * 10 ** nd) / 10 ** nd
    assert iv.mpf(v) >= x.b
    return f"{v:.{nd}f}"


LN2 = iv.log(2)
S2 = iv.sqrt(2)
S = S2 - 1
Kk = 1 / S2
Q = 1 - Kk
B0 = Q / 2
KZB = 1 / (LN2 * Q * Q)
ARS = iv.log(1 + S2)               # arsinh(1)
KAP = (1 - S * S) * ARS            # kappa
ATS = iv.log((1 + S) / (1 - S)) / 2
assert abs(float((ATS - ARS / 2).b)) < 1e-35 and abs(float((ATS - ARS / 2).a)) < 1e-35

consts = [
    ("s = sqrt2 - 1", S, 6),
    ("D_* = s/2", S / 2, 6),
    ("q = 1 - 1/sqrt2", Q, 6),
    ("b0 = q/2", B0, 6),
    ("K = 1/(ln2 q^2)", KZB, 4),
    ("2K", 2 * KZB, 4),
    ("arsinh 1", ARS, 6),
    ("1/arsinh 1", 1 / ARS, 7),
    ("sqrt(arsinh 1)", iv.sqrt(ARS), 5),
    ("1 - s^2 = 2s", 1 - S * S, 6),
    ("kappa = (1-s^2) arsinh 1", KAP, 7),
    ("sqrt(ln2/8)        (basic constant)", iv.sqrt(LN2 / 8), 5),
    ("sqrt((1-s^2)ln2/8) (linear-correlation constant)", iv.sqrt((1 - S * S) * LN2 / 8), 5),
    ("sqrt(kappa ln2/8)  (Theorem 2 constant)", iv.sqrt(KAP * LN2 / 8), 5),
    ("(1-k) sqrt(ln2) = 1/sqrt(K)  (ZB gain coeff)", Q * iv.sqrt(LN2), 5),
    ("(1-k) sqrt(ln2/2) = 1/sqrt(2K) (EGC gain coeff)", Q * iv.sqrt(LN2 / 2), 5),
]
for name, x, nd in consts:
    print(f"[iv] {name:55s} in [{down(x, nd)}, {up(x, nd)}]")
assert abs(float((1 / KZB - Q * Q * LN2).b)) < 1e-35

# good-cell constants (Lemma 8): gamma0, eta <= 1/10
lo1 = 1 - S - iv.mpf(1) / 10                      # lower bound on 1 - |mu|
prod = lo1 * lo1
tau_max = (iv.mpf(1) / 10) / prod
mn = (S - iv.mpf(1) / 10) ** 2                    # lower bound on mu*nu
G1 = 1 / (4 * mn * prod * prod)
assert tau_max.b < 0.5 and mn.a > 0 and G1.b < 46
print(f"[iv] good cells: (1-s-1/10)^2 >= {down(prod, 4)}, tau <= {up(tau_max, 4)} < 1/2, "
      f"mu*nu >= {down(mn, 4)}, G1 <= {up(G1, 2)} <= 46")

# F(s,s) = kappa exactly: F(s,s) = (1-s^2)^2 artanh(s)/s = 4 s artanh(s) = 2 s arsinh 1
F_ss = (1 - S * S) ** 2 * ATS / S
assert abs(float((F_ss - KAP).a)) < 1e-30 and abs(float((F_ss - KAP).b)) < 1e-30
print("[iv] F(s,s) = kappa: OK")


def down_sig(x, sig=4):
    e = math.floor(math.log10(float(x.a)))
    nd = sig - 1 - e
    v = math.floor(float(x.a) * 10 ** nd) / 10 ** nd
    assert iv.mpf(v) <= x.a
    return f"{v:.{sig-1}e}"


def up_sig(x, sig=4):
    e = math.floor(math.log10(float(x.b)))
    nd = sig - 1 - e
    v = math.ceil(float(x.b) * 10 ** nd) / 10 ** nd
    assert iv.mpf(v) >= x.b
    return f"{v:.{sig-1}e}"


# ---------------------------------------------------------------- Part 4
def h_iv(p):
    return -(p * iv.log(p) + (1 - p) * iv.log(1 - p)) / LN2


def mi_bits(r00, r01, r10, r11):
    m1 = r10 + r11
    m2 = r01 + r11
    cells = [(r00, 1 - m1, 1 - m2), (r01, 1 - m1, m2), (r10, m1, 1 - m2), (r11, m1, m2)]
    tot = iv.mpf(0)
    for rr, p1, p2 in cells:
        tot += rr * iv.log(rr / (p1 * p2))
    return tot / LN2


def zb_point(u):
    """Zhang-Berger construction of Proposition 2 at d = 0: returns (sigma, Delta)."""
    u = iv.mpf(u)
    D = S / 2 - 2 * Q * u
    r00, r01, r10, r11 = iv.mpf(0.5) + u, D, D, iv.mpf(0.5) - u - 2 * D
    assert r11.a > 0 and D.a > 0
    sig = (1 - h_iv(iv.mpf(0.5) - u)) + mi_bits(r00, r01, r10, r11)
    return sig, 2 * Q * u


def conv_upper(sig, delta):
    """Corollary 1 / Theorem 1 at d = 0 (z = 0, A = 1): bound on G_0(sigma)."""
    sig, delta = iv.mpf(sig), iv.mpf(delta)
    c = LN2 * sig
    T = 2 + iv.log(1 / delta)
    # exact max over Z >= 0 of sqrt(c(T + Z/delta)) - b0 Z (cap Z <= 1 dropped: larger)
    y_star = c / (2 * B0 * delta)
    yT = iv.sqrt(c * T)
    if y_star.b <= yT.a:
        inner = yT
    elif y_star.a >= yT.b:
        inner = c / (4 * B0 * delta) + B0 * delta * T
    else:   # ambiguous: take the larger of the two (both are upper bounds of the max)
        inner = iv.mpf([min(yT.a, (c / (4 * B0 * delta) + B0 * delta * T).a),
                        max(yT.b, (c / (4 * B0 * delta) + B0 * delta * T).b)])
    return (delta / 2 + inner) / 2


def best_delta(sig):
    best = (1e9, None)
    for i in range(1, 4000):
        dl = 10 ** (-12 * i / 4000)
        v = float(conv_upper(sig, dl).b)
        if v < best[0]:
            best = (v, dl)
    return best[1]


def zb_lower(sig):
    """largest u (bisection, floats) with certified sigma(u) <= sig; returns Delta interval."""
    lo, hi = 0.0, 0.05
    for _ in range(80):
        mid = (lo + hi) / 2
        if zb_point(mid)[0].b <= sig:
            lo = mid
        else:
            hi = mid
    sg, dl = zb_point(lo)
    assert sg.b <= sig
    return dl


print("[table] sigma | ZB construction: certified lower bound on G_0 | Corollary 1: certified upper bound on G_0")
rows = []
for sig in [1e-2, 1e-3, 1e-4, 1e-6, 1e-8]:
    lo = zb_lower(sig)
    dl = best_delta(sig)
    upb = conv_upper(sig, dl)
    ratio = upb / lo
    print(f"    {sig:.0e} | >= {down_sig(lo)} | <= {up_sig(upb)} (delta={dl:.3e}) | "
          f"ratio <= {up_sig(ratio, 3)}")

# ---------------------------------------------------------------- Part 5 (floating point, diagnostic only)
def split_form(sig, dl):          # Corollary 1(a) at d = 0
    c = math.log(2) * sig
    return (dl / 2 + math.sqrt(c * (2 + math.log(1 / dl))) + c / (4 * float(B0.a) * dl)) / 2


ratios = []
for e in [1, 2, 3, 4, 5, 6, 7, 8]:
    sig = 10.0 ** (-e)
    a = min(split_form(sig, 10 ** (-12 * i / 6000)) for i in range(1, 6000))
    b = min(float(conv_upper(sig, 10 ** (-12 * i / 1500)).b) for i in range(1, 1500))
    ratios.append(a / b)
print(f"[float] Corollary 1(a) / Theorem 1 (d=0), both optimised over delta, sigma in [1e-8,1e-1]: "
      f"{min(ratios):.3f}-{max(ratios):.3f}")
print("CERTIFIED")
