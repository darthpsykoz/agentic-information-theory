"""Minimal rigorous interval arithmetic on Python Decimals (standard library only).

Every Interval [lo, hi] is guaranteed to contain the exact real value it represents.
Arithmetic is performed with directed rounding (floor for lower endpoints, ceiling for
upper endpoints).  Elementary functions are evaluated at the endpoints of their monotone
pieces by truncated Taylor series whose truncation error is bounded explicitly; the
result is then widened by an explicit slack EPS that dominates both the truncation error
and the rounding error of the series evaluation (precision PREC digits, EPS = 1e-45).
"""
from decimal import Decimal as D, getcontext, localcontext, ROUND_FLOOR, ROUND_CEILING
from fractions import Fraction

PREC = 70
getcontext().prec = PREC
EPS = D("1e-45")


def _dn(op):
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        return +op()


def _up(op):
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        return +op()


def _d(x):
    if isinstance(x, D):
        return x
    if isinstance(x, Fraction):
        return None
    return D(x)


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        if isinstance(lo, Fraction) or isinstance(hi, Fraction):
            lo, hi = Fraction(lo), Fraction(hi)
            self.lo = _dn(lambda: D(lo.numerator) / D(lo.denominator))
            self.hi = _up(lambda: D(hi.numerator) / D(hi.denominator))
        else:
            self.lo, self.hi = D(lo), D(hi)
        assert self.lo <= self.hi, (self.lo, self.hi)

    @staticmethod
    def c(x):
        return x if isinstance(x, Interval) else Interval(Fraction(x) if not isinstance(x, D) else x)

    def __add__(s, o):
        o = Interval.c(o)
        return Interval(_dn(lambda: s.lo + o.lo), _up(lambda: s.hi + o.hi))
    __radd__ = __add__

    def __neg__(s):
        return Interval(-s.hi, -s.lo)

    def __sub__(s, o):
        return s + (-Interval.c(o))

    def __rsub__(s, o):
        return Interval.c(o) - s

    def __mul__(s, o):
        o = Interval.c(o)
        ps_lo = [_dn(lambda a=a, b=b: a * b) for a in (s.lo, s.hi) for b in (o.lo, o.hi)]
        ps_hi = [_up(lambda a=a, b=b: a * b) for a in (s.lo, s.hi) for b in (o.lo, o.hi)]
        return Interval(min(ps_lo), max(ps_hi))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = Interval.c(o)
        assert o.lo > 0 or o.hi < 0, "division by interval containing 0"
        inv = Interval(_dn(lambda: D(1) / o.hi), _up(lambda: D(1) / o.lo)) if o.lo > 0 else \
            Interval(_dn(lambda: D(1) / o.hi), _up(lambda: D(1) / o.lo))
        return s * inv

    def __rtruediv__(s, o):
        return Interval.c(o) / s

    def __repr__(s):
        return f"[{float(s.lo):.12g}, {float(s.hi):.12g}]"


def widen(lo, hi):
    return Interval(lo - EPS, hi + EPS)


# --- elementary functions at a single Decimal point, with explicit error control -------
def _exp_pt(x):
    # Decimal.exp is correctly rounded at the context precision; widen by EPS.
    with localcontext() as c:
        c.prec = PREC
        v = x.exp()
    return v


def _ln_pt(x):
    assert x > 0
    with localcontext() as c:
        c.prec = PREC
        v = x.ln()
    return v


def _sin_cos_pt(x):
    """Taylor series for |x| <= 8 with term count chosen so that the tail is < 1e-60."""
    assert abs(x) <= 8
    with localcontext() as c:
        c.prec = PREC + 10
        s, cc = D(0), D(0)
        term_s, term_c = x, D(1)
        k = 0
        while True:
            s += term_s
            cc += term_c
            k += 1
            term_c = -term_c * x * x / ((2 * k - 1) * (2 * k))
            term_s = -term_s * x * x / ((2 * k) * (2 * k + 1))
            if k > 10 and abs(term_c) < D("1e-62") and abs(term_s) < D("1e-62"):
                break
    return s, cc


PI = Interval(D("3.141592653589793238462643383279502884197169399375105820974944592307816406"),
              D("3.141592653589793238462643383279502884197169399375105820974944592307816407"))


def iexp(I):
    I = Interval.c(I)
    return widen(_exp_pt(I.lo), _exp_pt(I.hi))


def iln(I):
    I = Interval.c(I)
    return widen(_ln_pt(I.lo), _ln_pt(I.hi))


def isqrt(I):
    I = Interval.c(I)
    assert I.lo >= 0
    with localcontext() as c:
        c.prec = PREC
        return widen(I.lo.sqrt(), I.hi.sqrt())


def ipow(I, e):
    """I**e for I > 0, real exponent e given as Fraction (monotone increasing for e > 0)."""
    I = Interval.c(I)
    assert I.lo > 0 and e > 0
    return iexp(iln(I) * Interval(Fraction(e)))


def _range_by_sampling_monotone(f, I, increasing):
    lo, hi = f(I.lo), f(I.hi)
    return (lo, hi) if increasing else (hi, lo)


def icos(I):
    """cos on an interval contained in [0, pi] (monotone decreasing there)."""
    I = Interval.c(I)
    assert I.lo > D("-1e-30") and I.hi <= D("3.1415926535"), I
    if I.lo < 0:  # tiny negative rounding spill-over: cos is even and <= 1
        a = _sin_cos_pt(max(-I.lo, I.hi))[1]
        return widen(a, D(1))
    a = _sin_cos_pt(I.hi)[1]
    b = _sin_cos_pt(I.lo)[1]
    return widen(a, b)


def isin(I):
    """sin on an interval contained in [0, pi/2] (monotone increasing there)."""
    I = Interval.c(I)
    assert I.lo > D("-1e-30") and I.hi <= D("1.5707963267"), I
    return widen(_sin_cos_pt(I.lo)[0], _sin_cos_pt(I.hi)[0])


def imin(*xs):
    return Interval(min(x.lo for x in xs), min(x.hi for x in xs))


def imax(*xs):
    return Interval(max(x.lo for x in xs), max(x.hi for x in xs))


def hull(a, b):
    return Interval(min(a.lo, b.lo), max(a.hi, b.hi))


def F(x):
    return Interval(Fraction(x))


if __name__ == "__main__":
    import math
    print(icos(F("0.5")), math.cos(0.5))
    print(isin(F("0.5")), math.sin(0.5))
    print(iexp(F("-2.5")), math.exp(-2.5))
    print(iln(F("0.3")), math.log(0.3))
    print(PI * 2, isqrt(F(2)))
