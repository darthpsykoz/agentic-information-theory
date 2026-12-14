"""Minimal rigorous interval arithmetic on Python's decimal module (stdlib only).

Every interval [lo, hi] is guaranteed to contain the exact real value.
+, -, *, / use directed rounding (ROUND_FLOOR / ROUND_CEILING), which the
decimal module performs exactly-then-rounded.  exp, ln, sqrt are computed at
working precision (decimal guarantees < 1 ulp error) and then widened by a
relative margin of 10^(5-PREC), far larger than 1 ulp.
"""
from decimal import Decimal as D, localcontext, ROUND_FLOOR, ROUND_CEILING, getcontext

PREC = 80
getcontext().prec = PREC
_REL = D(10) ** (5 - PREC)
_ABS = D(10) ** (-(PREC * 4))


def _dn(x):
    return x - abs(x) * _REL - _ABS


def _up(x):
    return x + abs(x) * _REL + _ABS


def _op(f, *args):
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_FLOOR
        lo = f(*args)
    with localcontext() as c:
        c.prec = PREC
        c.rounding = ROUND_CEILING
        hi = f(*args)
    return lo, hi


class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        lo = D(lo) if not isinstance(lo, D) else lo
        hi = lo if hi is None else (D(hi) if not isinstance(hi, D) else hi)
        assert lo <= hi, (lo, hi)
        self.lo, self.hi = lo, hi

    @staticmethod
    def c(x):
        return x if isinstance(x, I) else I(D(str(x)) if isinstance(x, float) else D(x))

    def __add__(s, o):
        o = I.c(o)
        return I(_op(lambda: s.lo + o.lo)[0], _op(lambda: s.hi + o.hi)[1])
    __radd__ = __add__

    def __neg__(s):
        return I(-s.hi, -s.lo)

    def __sub__(s, o):
        return s + (-I.c(o))

    def __rsub__(s, o):
        return I.c(o) - s

    def __mul__(s, o):
        o = I.c(o)
        cands_lo = [_op(lambda a=a, b=b: a * b)[0] for a in (s.lo, s.hi) for b in (o.lo, o.hi)]
        cands_hi = [_op(lambda a=a, b=b: a * b)[1] for a in (s.lo, s.hi) for b in (o.lo, o.hi)]
        return I(min(cands_lo), max(cands_hi))
    __rmul__ = __mul__

    def __truediv__(s, o):
        o = I.c(o)
        assert o.lo > 0 or o.hi < 0, "division by interval containing 0"
        cl = [_op(lambda a=a, b=b: a / b)[0] for a in (s.lo, s.hi) for b in (o.lo, o.hi)]
        ch = [_op(lambda a=a, b=b: a / b)[1] for a in (s.lo, s.hi) for b in (o.lo, o.hi)]
        return I(min(cl), max(ch))

    def __rtruediv__(s, o):
        return I.c(o) / s

    def __repr__(s):
        return f"[{s.lo:.12e}, {s.hi:.12e}]"

    def gt(s, o):  # certainly greater
        return s.lo > I.c(o).hi

    def lt(s, o):
        return s.hi < I.c(o).lo


def exp(x):
    x = I.c(x)
    return I(max(_dn(x.lo.exp()), D(0)), _up(x.hi.exp()))


def ln(x):
    x = I.c(x)
    assert x.lo > 0
    return I(_dn(x.lo.ln()), _up(x.hi.ln()))


def sqrt(x):
    x = I.c(x)
    assert x.lo >= 0
    return I(max(_dn(x.lo.sqrt()), D(0)), _up(x.hi.sqrt()))


def imin(a, b):
    a, b = I.c(a), I.c(b)
    return I(min(a.lo, b.lo), min(a.hi, b.hi))


def imax(a, b):
    a, b = I.c(a), I.c(b)
    return I(max(a.lo, b.lo), max(a.hi, b.hi))


def pi():
    """pi via Machin's formula, enclosed rigorously (alternating series)."""
    def arctan_inv(n):
        # arctan(1/n) = sum (-1)^k / ((2k+1) n^(2k+1)); alternating, decreasing
        with localcontext() as c:
            c.prec = PREC + 20
            x = D(1) / n
            x2 = x * x
            term, s, k = x, D(0), 0
            while abs(term) > D(10) ** (-(PREC + 15)):
                s += term / (2 * k + 1) * (1 if k % 2 == 0 else -1)
                term *= x2
                k += 1
            err = abs(term)
        return I(s - err - _ABS, s + err + _ABS)
    return 16 * arctan_inv(5) - 4 * arctan_inv(239)


PI = pi()


def erf(x):
    """erf for a nonnegative point x (Decimal/str), as a rigorous interval.
    erf(x) = 2/sqrt(pi) * exp(-x^2) * sum_{n>=0} 2^n x^(2n+1) / (1*3*...*(2n+1)) (positive terms)."""
    x = D(x)
    assert x >= 0
    with localcontext() as c:
        c.prec = PREC + 40
        x2 = x * x
        term = x
        s = D(0)
        n = 0
        while True:
            s += term
            r = 2 * x2 / (2 * n + 3)  # ratio term_{n+1}/term_n
            term = term * r
            n += 1
            if r < D("0.5") and term < D(10) ** (-(PREC + 30)) * (s if s > 0 else 1):
                # tail <= term/(1-r') with r' <= r < 1/2 decreasing ratios
                tail = 2 * term
                break
        S = I(s - _ABS, s + tail + _ABS)
    return 2 / sqrt(PI) * exp(-I(x) * I(x)) * S


def erf_iv(x):
    """erf on an interval argument x >= 0 (erf is increasing)."""
    x = I.c(x)
    return I(erf(x.lo).lo, erf(x.hi).hi)
