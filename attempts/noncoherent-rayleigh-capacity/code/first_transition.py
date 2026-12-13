"""Enclose the first support transition of the average-only Rayleigh channel.

Python 3, standard library only. See 2026-12-12-codex-scheduled.md for
the series, omitted tails, and the fixed point argument.
"""

from fractions import Fraction


SCALE = 10**32


class Interval:
    """Endpoints are signed integers in units of 1/SCALE."""

    def __init__(self, lo, hi):
        if lo > hi:
            raise ValueError("reversed endpoints")
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        b = point(other)
        return Interval(self.lo + b.lo, self.hi + b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-point(other))

    def __rsub__(self, other):
        return point(other) + (-self)

    def __mul__(self, other):
        b = point(other)
        products = (self.lo*b.lo, self.lo*b.hi, self.hi*b.lo, self.hi*b.hi)
        return Interval(min(products)//SCALE, -((-max(products))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = point(other)
        if b.lo <= 0:
            raise ValueError("need a positive divisor")
        return self * Interval(SCALE**2//b.hi, -((-SCALE**2)//b.lo))

    def __rtruediv__(self, other):
        return point(other) / self

    def inside(self, other):
        return other.lo < self.lo and self.hi < other.hi


def point(x):
    if isinstance(x, Interval):
        return x
    y = Fraction(x) * SCALE
    if y.denominator != 1:
        raise ValueError("inexact point")
    return Interval(y.numerator, y.numerator)


def ball(radius):
    v = point(radius).hi
    return Interval(-v, v)


def evaluate(d, k):
    """Return both equations and their Jacobian in (d,k) coordinates."""
    if not (4*SCALE < d.lo <= d.hi < 5*SCALE and
            49*SCALE < k.lo <= k.hi < 50*SCALE):
        raise ValueError("outside tail estimates")
    x = d / (2+d)
    power = x
    log_r = 0
    for i in range(100):
        log_r += 2*power/(2*i+1)
        power *= x*x
    f, g = -log_r, -1
    fd, fk, gd, gk = -1/(1+d), 0, 0, 0
    q = k/(1+k)
    w, h, j = point(1), point(0), point(0)
    for n in range(1, 3001):
        u = 1/(1+n*d)
        w *= q*(1-u)
        h += u
        j += n*u*u
        v = 1/(n+1+1/d)
        a, b = w*v, w*h/n
        f += a
        g += b
        fd += a*(h+v/d)/d
        gd += w*(h*h/d-j)/n
        fk += n*a/(k*(1+k))
        gk += n*b/(k*(1+k))
    error = ball("1e-19")
    return ((f+error, g+error), ((fd+error, fk+error), (gd+error, gk+error)))


def check():
    # Bound each omitted series by sum_{n>3000} 4 n q^n.
    q = Fraction(50, 51)
    tail = 4*q**3001*(3001/(1-q)+q/(1-q)**2)
    x = Fraction(5, 7)
    if tail + 2*x**201/(1-x*x) >= Fraction("1e-19"):
        raise ArithmeticError("tail too large")
    center = point("4.546318000197313"), point("49.527827820501834")
    delta = ball("1e-10")
    d, k = (c+delta for c in center)
    values, _ = evaluate(*center)
    _, jac = evaluate(d, k)
    matrix = ((point("9.485"), point("-11.422")), (point("112.24"), point("16.70")))
    for i, row in enumerate(matrix):
        shift = -sum(row[j]*values[j] for j in range(2))
        for col in range(2):
            entry = int(i == col) - sum(row[j]*jac[j][col] for j in range(2))
            shift += entry*delta
        if not shift.inside(delta):
            raise ArithmeticError("fixed point test failed")
    p = d*(1+d)/(k+1+d)
    lo, hi = "0.4578432399", "0.4578432400"
    if not p.inside(Interval(point(lo).lo, point(hi).hi)):
        raise ArithmeticError("power enclosure failed")
    print(f"Fixed point certified. {lo} < P_2 < {hi}")


if __name__ == "__main__":
    check()
