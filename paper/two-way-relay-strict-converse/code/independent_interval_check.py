"""Independent re-certification of Theorem 2 of "The Cut-Set Bound Is Not Tight for the
Symmetric Gaussian Two-Way Relay Channel".

Written from the statement of Proposition 1 of the paper, not from converse_certificate.py;
it does NOT import ivdec.py.  Arithmetic: exact rationals (fractions.Fraction); after every
operation the enclosure is rounded OUTWARD to the dyadic grid 2^-PREC.  Transcendentals:
  sqrt  -- integer isqrt bracket on the grid (rigorous);
  ln    -- ln y = 2 atanh z, z=(y-1)/(y+1), partial sum + geometric tail bound;
  1-exp(-y), 0<y<1 -- alternating-series bracket  y - y^2/2 <= 1-e^{-y} <= y - y^2/2 + y^3/6.
Every function is monotone on the inputs used, so endpoint evaluation is valid
(ln, sqrt increasing; |.| handled by explicit case split).

For each design the script checks the side conditions (2 beta gamma <= 1, 0 < a <= 1,
0 < lambda_DV < 1/2, with lambda_DV a fixed dyadic rational just below sqrt(2x)) and
LHS_lo = (G/(2K))_lo > RHS_hi = r_hi at the stated x.  It also bisects (in the rationals)
for the largest x at which the same design still certifies, to show the stated x is not at
the edge.

Usage (from this directory): python3 independent_interval_check.py   (stdlib only, ~1 s)
"""
from fractions import Fraction as F
from math import isqrt

PREC = 320
SCALE = 1 << PREC


def dn(q):  # largest grid point <= q
    return F((q.numerator * SCALE) // q.denominator, SCALE)


def up(q):  # smallest grid point >= q
    return F(-((-q.numerator * SCALE) // q.denominator), SCALE)


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = F(lo)
        hi = lo if hi is None else F(hi)
        assert lo <= hi
        self.lo, self.hi = dn(lo), up(hi)

    @staticmethod
    def c(z):
        return z if isinstance(z, Iv) else Iv(z)

    def __add__(s, o):
        o = Iv.c(o); return Iv(s.lo + o.lo, s.hi + o.hi)
    __radd__ = __add__

    def __sub__(s, o):
        o = Iv.c(o); return Iv(s.lo - o.hi, s.hi - o.lo)

    def __rsub__(s, o):
        return Iv.c(o) - s

    def __neg__(s):
        return Iv(-s.hi, -s.lo)

    def __mul__(s, o):
        o = Iv.c(o)
        p = [s.lo * o.lo, s.lo * o.hi, s.hi * o.lo, s.hi * o.hi]
        return Iv(min(p), max(p))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = Iv.c(o)
        assert o.lo > 0, "division by interval not strictly positive"
        return s * Iv(1 / o.hi, 1 / o.lo)

    def __rtruediv__(s, o):
        return Iv.c(o) / s


def i_abs(z):
    if z.lo >= 0:
        return Iv(z.lo, z.hi)
    if z.hi <= 0:
        return Iv(-z.hi, -z.lo)
    return Iv(0, max(-z.lo, z.hi))


def sqrt_pt(q, upper):
    assert q >= 0
    m = (q.numerator * SCALE * SCALE) // q.denominator   # floor(q * 4^PREC)
    r = isqrt(m)
    # r^2 <= m <= q*4^P  -> r/2^P <= sqrt q ;  (r+1)^2 > m+... >= q*4^P -> (r+1)/2^P > sqrt q
    return F(r + 1, SCALE) if upper else F(r, SCALE)


def i_sqrt(z):
    return Iv(sqrt_pt(z.lo, False), sqrt_pt(z.hi, True))


def ln_pt(y, upper):
    """Rigorous bound on ln(y), y>0 rational."""
    assert y > 0
    if y < 1:
        return -ln_pt(1 / y, not upper)
    # y >= 1: ln y = 2 sum_{k>=0} z^{2k+1}/(2k+1), 0 <= z < 1; reduce y by powers of 2 first
    k2 = 0
    while y > 2:
        y /= 2; k2 += 1
    z = (y - 1) / (y + 1)           # 0 <= z <= 1/3
    z2lo, z2hi = dn(z * z), up(z * z)
    # two separately rounded copies of the series: s_lo uses terms rounded down, s_hi up
    tlo, thi = dn(z), up(z)
    slo, shi, k = F(0), F(0), 0
    while True:
        slo += dn(tlo / (2 * k + 1))
        shi += up(thi / (2 * k + 1))
        tlo, thi = dn(tlo * z2lo), up(thi * z2hi)
        k += 1
        if thi < F(1, 1 << (PREC - 16)):   # (rounded-up terms never drop below 2^-PREC)
            break
    tail = up(thi / ((2 * k + 1) * (1 - z2hi)))   # >= sum of all remaining terms
    lo, hi = 2 * slo, 2 * (shi + tail)
    if k2:
        l2lo, l2hi = LN2
        lo += k2 * l2lo; hi += k2 * l2hi
    return hi if upper else lo


def _ln2():
    # ln 2 = 2 atanh(1/3), computed directly
    z = F(1, 3); z2 = z * z
    s, term, k = F(0), z, 0
    while term > F(1, 1 << (PREC + 20)):
        s += term / (2 * k + 1); term *= z2; k += 1
    tail = term / ((2 * k + 1) * (1 - z2))
    return (dn(2 * s), up(2 * (s + tail)))


LN2 = _ln2()


def i_ln(z):
    assert z.lo > 0
    return Iv(ln_pt(z.lo, False), ln_pt(z.hi, True))


def one_minus_exp_neg(y):
    """Enclosure of 1 - e^{-y} for y in (0,1) (increasing in y)."""
    assert y.lo > 0 and y.hi < 1
    lo = y.lo - y.lo ** 2 / 2
    hi = y.hi - y.hi ** 2 / 2 + y.hi ** 3 / 6
    return Iv(lo, hi)


def evaluate(S, x, gam, beta, t, mu):
    S, x, gam, beta, t, mu = (Iv(F(v)) for v in (S, x, gam, beta, t, mu))
    b = 1 + S
    c = i_ln(b) / 2
    p = b * one_minus_exp_neg(2 * x)
    kap = i_sqrt(S * p)
    G = 2 * (c - x) - i_ln(1 + 2 * S + 2 * kap) / 2
    sg = i_sqrt(gam)
    lam = t * sg
    e = t * gam
    v = 1 + lam * lam
    al = mu * sg
    cA = sg - al * (1 + e)
    cB = -(beta * sg) - al * (1 - beta * e)
    one_m_allam = 1 - al * lam
    u = one_m_allam * one_m_allam + al * al + (cA * cA + cB * cB) * S + 2 * i_abs(cA * cB) * kap
    Lf = ((1 - beta * e) * (1 - beta * e) * S + v) / b
    a = (1 + e * (1 - beta) / 2) / i_sqrt(v)
    mid = e * e * (1 + beta) * (1 + beta) * (S + kap) / (4 * v)
    eta = 2 * x
    lam_dv = i_sqrt(eta)
    # sigma^2 with lambda_DV = sqrt(eta): (eta - ln(1-2 lambda)/2)/lambda.  The DV lambda must be a
    # fixed number; we take lambda := lam_dv.lo (a fixed rational) to avoid any dependence issue.
    L = Iv(lam_dv.lo)
    assert L.lo > 0 and L.hi < F(1, 2)
    sig2 = (eta - i_ln(1 - 2 * L) / 2) / L
    R = i_sqrt(2 * eta) + eta + i_sqrt(2 * eta * sig2) + 2 * eta
    r = x + i_ln(u * Lf) / 2 + mid + R
    K = 1 + (1 - 2 * beta * gam) / (gam * (1 + beta) * (1 + beta))
    lhs = G / (2 * K)
    side = (2 * beta * gam).hi <= 1 and a.hi <= 1 and a.lo > 0 and beta.lo >= 0 and gam.lo > 0
    return lhs, r, side, c


DESIGNS = [  # S, x (nats), gamma, beta, t, mu -- the designs of Table II
    ("1/10", "7.93e-11", "0.0346518792", "0.0213589921", "1.07742122", "0.944979566"),
    ("1/2", "4.64e-8", "0.0585038105", "0.06816555", "1.40844706", "0.872400373"),
    ("1", "1.58e-7", "0.0440952404", "0.090345525", "1.8450257", "0.858588594"),
    ("3", "8.49e-8", "0.0112592644", "0.0889343773", "3.71185311", "0.889550148"),
    ("10", "2.21e-9", "0.000864191606", "0.0508413368", "10.5266931", "0.945502278"),
    ("100", "5.91e-14", "2.00207794e-06", "0.010116577", "100.017596", "0.989885417"),
]


def to_f(s):
    from decimal import Decimal
    return F(Decimal(s)) if ("e" in s or "." in s) else F(s)


def floor_sig(q, k=5):
    """Largest number with k significant decimal digits that is <= the positive rational q."""
    e = 0
    while q * F(10) ** (k - 1 - e) >= F(10) ** k:
        e += 1
    while q * F(10) ** (k - 1 - e) < F(10) ** (k - 1):
        e -= 1
    m = (q * F(10) ** (k - 1 - e)).__floor__()
    return "%d.%se%d" % (m // 10 ** (k - 1), str(m % 10 ** (k - 1)).zfill(k - 1), e)


def ceil_sig(q, k=8):
    """Smallest number with k significant decimal digits that is >= the positive rational q."""
    e = 0
    while q * F(10) ** (k - 1 - e) >= F(10) ** k:
        e += 1
    while q * F(10) ** (k - 1 - e) < F(10) ** (k - 1):
        e -= 1
    m = -((-(q * F(10) ** (k - 1 - e))).__floor__())
    if m >= 10 ** k:
        m //= 10; e += 1
    return "%d.%se%d" % (m // 10 ** (k - 1), str(m % 10 ** (k - 1)).zfill(k - 1), e)


def certifies(S, x, g, be, t, mu):
    lhs, r, side, _ = evaluate(S, x, g, be, t, mu)
    return side and lhs.lo > r.hi, lhs, r


if __name__ == "__main__":
    for row in DESIGNS:
        S, x, g, be, t, mu = (to_f(s) for s in row)
        ok, lhs, r = certifies(S, x, g, be, t, mu)
        gap_bits = Iv(x) / Iv(*LN2)
        print("S=%-5s x=%s: side+violation=%s  LHS_lo>=%s  RHS_hi<=%s  margin>=%s  gap_bits>=%s"
              % (row[0], row[1], ok, floor_sig(lhs.lo, 8), ceil_sig(r.hi, 8), floor_sig(lhs.lo - r.hi, 4),
                 floor_sig(gap_bits.lo)))
        assert ok
        # largest certifiable x for this fixed design (rational bisection on a log scale)
        lo, hi = x, 2 * x
        while certifies(S, hi, g, be, t, mu)[0]:
            lo, hi = hi, 2 * hi
        for _ in range(14):
            mid = (lo + hi) / 2
            if certifies(S, mid, g, be, t, mu)[0]:
                lo = mid
            else:
                hi = mid
        print("        largest certified x for this design (to 1e-4 rel): %.6e nats = %.6e bits (float conversion, informational only)"
              % (float(lo), float(lo) / 0.6931471805599453))
