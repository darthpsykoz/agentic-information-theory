"""Exact checks for the BB84 low-noise bounds. Python 3, standard library."""
from fractions import Fraction as F
from math import isqrt
from itertools import product


def sqrt_up(x):
    scale = 10**10
    y = F(isqrt(x.numerator * scale**2 // x.denominator) + 1, scale)
    assert (y - F(1, scale))**2 <= x < y*y
    return y


def log_bounds(x):
    """Use ln x = k ln 2 + 2 atanh((y-1)/(y+1)), 1 <= y < 2."""
    assert x >= 1
    k = 0
    while x >= 2:
        k += 1
        x /= 2

    def series(y):
        z = (y - 1)/(y + 1)
        lo = 2 * sum(z**j/j for j in range(1, 25, 2))
        return lo, lo + 2*z**25/(25*(1-z*z))

    return tuple(k*a+b for a, b in zip(series(F(2)), series(x)))


def block(q, n, places, tail):
    c = sqrt_up(4*q*(1-q))
    r = c/(1-2*q)**2
    a = (1-c)**2/(8*q)
    # ln 2 > 2/3, so 2 ln(1+exp(-A))/ln 2 < 3 exp(-A).
    assert log_bounds(F(2))[0] > F(2, 3)
    assert log_bounds(F(3 * 10**places))[1] < a
    # Certify M*(1+r)^n < tail^2, then use the same ln 2 bound.
    assert (log_bounds(n*(1+q)/q**2)[1] + n*log_bounds(1+r)[1]
            + log_bounds(1/tail**2)[1] < a/(1+q))
    assert sqrt_up(4*r) + 3*tail/2 < 1
    print(f"q={q}: gap < 10^-{places} bits, unique maximizer through n={n}")


def kernels():
    """Check both Pauli multipliers, including complex modular phases.

    Ignore overall phases of Paulis. Label by two bits X,Z, so the sign
    for conjugation is given by the symplectic form. Set sqrt(q/(1-q))
    rational and give the phase ratio between weights an arbitrary unit
    complex value with rational real and imaginary parts.
    """
    for s, v in product((F(1, 8), F(1, 3), F(3, 4)),
                        (F(0), F(1, 2), F(1), F(2), F(5))):
        q = s*s/(1+s*s)
        c = 2*s/(1+s*s)
        x, y = (1-v*v)/(1+v*v), 2*v/(1+v*v)
        cos = [F(1), x, x*x-y*y]
        weight = [0, 1, 1, 2]
        root = [s**w/(1+s*s) for w in weight]
        for k, w in enumerate(weight):
            lags = [abs(weight[i]-weight[i ^ k]) for i in range(4)]
            terms = [root[i]*root[i ^ k] for i in range(4)]
            assert sum(terms) == c**w
            assert sum(t*cos[l] for t, l in zip(terms, lags)) == (c*x)**w
            for z in (c*x, 1-2*q):
                total = F(0)
                for i, j in enumerate(weight):
                    sign = (-1)**((i & 1)*(k >> 1)+(k & 1)*(i >> 1))
                    total += sign*(1+z)**(2-j)*(1-z)**j/4
                assert total == z**w
    print("60 Pauli multiplier cases passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions")
    kernels()
    block(F(1, 1000), 1400, 47, F(31, 100))
    block(F(1, 10000), 59000, 520, F(1, 3))
