"""Rational checks for 2026-12-14-codex-scheduled.md. Run with Python 3.9+."""
from fractions import Fraction as F
from math import comb, factorial, isqrt

Q = 10**40


class I:
    """Closed rational intervals, rounded outward after each operation."""

    def __init__(self, lo, hi=None):
        hi = lo if hi is None else hi
        self.lo = F(F(lo) * Q // 1, Q)
        self.hi = -F(-F(hi) * Q // 1, Q)
        assert self.lo <= self.hi

    def __add__(self, y):
        y = interval(y)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = interval(y)
        p = [u*v for u in (self.lo, self.hi) for v in (y.lo, y.hi)]
        return I(min(p), max(p))

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = interval(y)
        assert y.lo > 0
        return self * I(1/y.hi, 1/y.lo)

    def __pow__(self, n):
        assert n >= 0
        result = I(1)
        for _ in range(n):
            result = result * self
        return result

    def sqrt(self):
        return I(F(isqrt(self.lo * Q**2 // 1), Q),
                 F(isqrt(self.hi * Q**2 // 1) + 1, Q))

    def bounds(self, places):
        scale = 10**places
        return (self.lo*scale // 1, -(-self.hi*scale // 1))


def interval(x):
    return x if isinstance(x, I) else I(x)


def error(x):
    return I(-x, x)


def atan_inv(n):
    return I(sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(32))) + error(F(1, n**65))


def log_near_one(x):
    z = (x-1)/(x+1)
    assert 0 <= z.lo <= z.hi <= F(1, 3) + F(1, Q)
    # 2 atanh(z), with geometric majorant on the remainder
    p = I(0)
    for j in reversed(range(45)):
        p = F(2, 2*j+1) + p*z*z
    return p*z + error(F(3, 3**91))


def exp_lower(x):
    assert x >= 0
    return sum(F(x)**j/factorial(j) for j in range(100))


pi = 16*atan_inv(5) - 4*atan_inv(239)
c = (I(1)/(2*pi)).sqrt()
assert F(".3989") < c.lo < c.hi < F(".399")


def constants():
    # Worst endpoint of the estimates monotone for s >= 100.
    s, d, C = 100, 95, F(".4")
    e = F(1, s**4)
    assert F(".95")**2/4 - F(2, s*s) >= F(".22")
    assert (F(".22") - 2*F("1.05")/s)/8 - F("1.05")**2/128 > F(".016")
    assert 2*10**4*s**4 / exp_lower(160) < e/2
    assert 32 / exp_lower(480) < F(1, 2)
    assert 800*s / exp_lower(4500) < e/2
    assert 4*C/d + e < F(".02")
    assert 68*C/(6*d**2) + e < F(".001")
    assert 4*C/d**2 + F("2.01")*2*C*68/(3*d**3) + e < F(".001")
    assert 2*C + 2*(1+F(".02")+e)/d < F(".84")
    assert 2*(4*C+2+F(".04"))/d < F(".08")
    assert (14 + F(".84")*F("2.01"))/d < F(".17")
    assert F(".086")/c.lo < F(".22")
    assert F(".22") + F(1, s*s) + e < F(1, 4)
    assert exp_lower(3) > 19
    # Upper bound exp(x) for 0 <= x <= 3, tail ratio <= 3/21.
    def upper(x):
        return sum(x**j/factorial(j) for j in range(20)) + 2*x**20/factorial(20)

    assert F(".90")*c.lo/upper((2+F(5, d))**2/2) > F(".04")
    assert F(".04")*d - e - 1 > F(".025")*s
    assert F(".8")*c.lo/upper(F("1.9")**2/2) > F(".05")
    # Lower rectangles for the standard normal on [1,2].
    assert sum(c.lo/upper(F(j, 16)**2/2) for j in range(17, 33))/16 > F(".1")
    assert 40/(exp_lower(F("7.5"))-1) < F(".023")
    assert exp_lower(3) > F(".41")/F(".023")
    assert F(".41") - 4*F(".023") > F(1, 4)


def logistic_moments(n):
    # Invert sin(pi z)/(pi z) as a power series.
    coeff = [I(1)]
    for j in range(1, n+1):
        coeff.append(-sum(coeff[j-2*i]*(-1)**i*pi**(2*i)/factorial(2*i+1)
                          for i in range(1, j//2+1)))
    return [u*factorial(j) for j, u in enumerate(coeff)]


terms = 7
moments = logistic_moments(2*terms)
plus_exp = [sum(comb(j, i)*moments[i]*factorial(j-i) for i in range(j+1))
            for j in range(len(moments))]


def expectations(a, kappa, raw):
    """Return E Phi(T), E f(T) for T=(W with optional added Exp-kappa)/a."""
    assert a.lo >= 100 and -2 <= kappa.lo <= kappa.hi <= 2

    def moment(j):
        return sum(comb(j, i)*raw[i]*(-kappa)**(j-i) for i in range(j+1))/a**j

    prob = I(F(1, 2))
    pos = c + moment(1)/2
    for h in range(terms):
        j = 2*h+1
        coeff = (-1)**h*c/(2**h*factorial(h)*j)
        prob += coeff*moment(j)
        pos += coeff*moment(j+1)/(j+1)

    def remainder(j):
        # E(|W|+Exp+2)^j <= 2*j!*(j+1)*exp(2) < 16*(j+1)!
        return F(16*factorial(j+1), 100**j * 2**terms * factorial(terms) * (2*terms+1))

    return prob + error(remainder(2*terms+1)), pos + error(remainder(2*terms+2))


def capacity():
    # m = exp(-5000), k = 1. Tiny terms use absolute error bounds.
    tiny = F(1, 10**35)
    assert exp_lower(4500) > 100/tiny
    log_s = 7*log_near_one(I(2)) - log_near_one(I(F(32, 25)))
    b = kappa = v = I(0)
    steps = 28
    for _ in range(steps):
        a = (10000 + 2*log_s + 2*v).sqrt()
        prob, pos = expectations(a, kappa, moments)
        b = 2*(kappa + a*pos - I(0, tiny))/a
        kappa = (b/2 + a*(prob-F(1, 2)) + c*kappa)/c
        v = kappa + log_near_one(a/100) + I(-tiny, 0)

    pad = error(F(2, 4**steps))
    a = (10000 + 2*log_s + 2*(v+pad)).sqrt()
    eg, _ = expectations(a, kappa+pad, plus_exp)
    value = (a-(b+pad))/2 + (1-eg)/a + error(tiny)
    print("C_A(m)/m in nats, bounds in units of 10^-12:", value.bounds(12))
    assert F('49.628993061183') < value.lo <= value.hi < F('49.628993061184')


if __name__ == "__main__":
    constants()
    capacity()
