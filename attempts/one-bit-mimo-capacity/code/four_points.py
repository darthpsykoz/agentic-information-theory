"""Rational certificates for the four-point theorem. Python 3.9+, no packages."""
from fractions import Fraction as F
from math import isqrt

SCALE = 10**65


def down(x):
    return F(x * SCALE // 1, SCALE)


def up(x):
    return -down(-x)


class I:
    """Closed intervals rounded out after each elementary operation."""

    def __init__(self, lo, hi=None):
        self.l = down(F(lo))
        self.h = up(F(hi) if hi is not None else F(lo))
        assert self.l <= self.h

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, y):
        y = interval(y)
        return I(self.l + y.l, self.h + y.h)

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-interval(y))

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = interval(y)
        products = [a*b for a in (self.l, self.h) for b in (y.l, y.h)]
        return I(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = interval(y)
        assert y.l > 0
        return self * I(1/y.h, 1/y.l)

    def __rtruediv__(self, y):
        return interval(y) / self


def interval(x):
    return x if isinstance(x, I) else I(x)


def sqrt(x):
    x = interval(x)
    return I(F(isqrt(x.l*SCALE**2 // 1), SCALE),
             F(1 + isqrt(x.h*SCALE**2 // 1), SCALE))


def atan_inv(n):
    # Alternating series through an even and an odd number of terms.
    a = sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(60))
    return I(a, a + F(1, 121*n**121))


NORMAL = 1 / sqrt(2*(16*atan_inv(5) - 4*atan_inv(239)))  # Machin


def gaussian(t):
    # Integrate the density series from 0 to t. The omitted tails in
    # both sums alternate with decreasing terms starting at index 200.
    t = interval(t)
    z = t*t/2
    assert 0 <= z.l <= z.h < 26
    term, e, integral = I(1), I(0), I(0)
    for k in range(200):
        e += term
        integral += term/(2*k+1)
        term = -term*z/(k+1)
    tail = I(0, term.h)
    return NORMAL*(e+tail), F(1, 2) - NORMAL*t*(integral+tail/401)


def log_small(x):
    # log x = 2 atanh(z), z=(x-1)/(x+1), |z| <= 0.34.
    z = (x-1)/(x+1)
    assert -F(34, 100) <= z.l <= z.h <= F(34, 100)
    term, total = z, I(0)
    for k in range(80):
        total += term/(2*k+1)
        term = term*z*z
    err = 2*F(34, 100)**161/(1-F(34, 100)**2)
    return 2*total + I(-err, err)


L = log_small(I(2))


def log(x):
    x, k = interval(x), 0
    assert x.l > 0
    while x.l < 1:
        x, k = 2*x, k-1
    while x.h > 2:
        x, k = x/2, k+1
    return log_small(x) + k*L


def entropy(q):
    return -q*log(q) - (1-q)*log(1-q)


def thresholds():
    phi, q = gaussian(F(3, 2))
    assert phi.h < F(13, 100) and q.h < F(9, 100)
    assert entropy(q).l > F(22, 100)
    assert log((1-q)/q).l > F(23, 10)
    for n, upper in [(10, '0.014'), (12, '0.006')]:
        assert (2*entropy(gaussian(sqrt(n))[1])).h < F(upper)
    assert (-log(F('0.89'))).h < F('0.12')
    print("Threshold inequalities passed")


def check_example():
    # Trial signed margins (positive magnitudes), and power multiplier.
    a, b, c, d, lam = map(F, [
        '3.55188656666459505644328469757903', '7.10377426288865513407676235740160',
        '3.45241878828421573191462116783543', '4.04073304867884287569420415118410',
        '0.00087523365570864707612310872061557'])
    power = lambda s, x, y: x*x + (y-2*s*x)**2/16
    pp, pm = power(1, a, b), power(-1, c, d)
    w = (pm-16)/(pm-pp)
    assert F('0.5016888500791403282') < w < F('0.5016888500791403284')
    assert w*pp + (1-w)*pm == 16
    data = [(s, x, y, *gaussian(x), *gaussian(y))
            for s, x, y in [(1, a, b), (-1, c, d)]]
    correlations = [s*(1-2*q)*(1-2*t) for s, x, y, f, q, g, t in data]
    r = w*correlations[0] + (1-w)*correlations[1]
    beta = log((1+r)/(1-r))/2
    assert 0 < beta.l <= beta.h < F('0.12')
    lower, costs = [], []
    for (s, x, y, f, q, g, t), corr in zip(data, correlations):
        value = entropy(q)+entropy(t)+beta*corr+lam*power(s, x, y)
        dx = f*(2*s*beta*(1-2*t)-log((1-q)/q)) + lam*(10*x-s*y)/4
        dy = g*(2*s*beta*(1-2*q)-log((1-t)/t)) + lam*(y-2*s*x)/8
        # Hessian >= (2 lam / 21) Id in each deep orthant.
        lower.append((value - 21*(dx*dx+dy*dy)/(4*lam)).l)
        costs.append(value)
    base = 2*L-log(1-r*r)/2+16*lam
    trial = w*costs[0]+(1-w)*costs[1]
    gap = trial.h-min(lower)
    assert lam > F("0.0008")
    assert 0 <= gap < F(1, 10**30)
    assert 4*84*gap/lam < F(1, 10**24)
    assert ((base-trial)/L).l > F('1.99661178433298042075')
    assert ((base-min(lower))/L).h < F('1.99661178433298042077')
    print("P=16 capacity bracket and margin error < 1e-12 passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate checks")
    thresholds()
    check_example()
