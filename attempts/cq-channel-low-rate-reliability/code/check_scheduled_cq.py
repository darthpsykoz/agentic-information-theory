"""Exact arithmetic for the four-input example. Run with Python 3, no packages."""
from fractions import Fraction as F
from math import isqrt


def log_bounds(x):
    """Enclose ln(x) for rational x >= 1 via the atanh series."""
    assert x >= 1
    r = (x - 1) / (x + 1)
    n = 16
    lo = 2 * sum(r ** (2*k+1) / (2*k+1) for k in range(n))
    return lo, lo + 2 * r ** (2*n+1) / ((2*n+1) * (1-r*r))


def check():
    t = F(1, 4)
    f = 1 + 3*t**6
    c, b = F(99, 100), F(197, 200)
    eig = [(1+2*c+b)/4, (1-b)/4, (1-2*c+b)/4, (1-b)/4]
    assert min(eig) > 0 and sum(eig) == 1

    def affinity(x):
        z = 1 - (1-x*x)*(1-t**3)**2/f
        u = x*x*(1-t*t)**2 + 2*t*t
        y = u + 2*t*t
        scale = 10**16
        root_hi = F(isqrt(y.numerator * scale**2 // y.denominator)+1, scale)
        assert root_hi**2 >= y
        norm_cubed_hi = (root_hi*(u-t*t) + 2*t**6)/f
        assert norm_cubed_hi**20 < z**27  # gamma = 9/20
        return z

    z, w = affinity(c), affinity(b)
    assert 1 > z > w > z*z  # strict negative type on the zero-sum space
    m = (1 + 2*z + w)/4
    L = log_bounds(1/w)[1]
    B = (2*log_bounds(1/z)[1] + L)/4
    a = log_bounds(1/m)[0]
    assert F(169855, 10**7) < a < log_bounds(1/m)[1] < F(169856, 10**7)
    assert L < F(29255, 10**6) and B < F(17043, 10**6)
    g = L**2/4
    # Upper endpoints suffice since min(B,g)*(1+ln(B/min(B,g)))
    # is nondecreasing in both B and g.
    ln2_lo, ln2_hi = log_bounds(F(2))
    assert g < B < 128*g
    # Use a tighter bound by extracting six factors of 2.
    assert 64*g < B
    T = g*(1 + 6*ln2_hi + log_bounds(B/(64*g))[1])
    assert T < F(17, 10000)*ln2_lo
    assert a - F(13, 20)*B > F(85, 10000)*ln2_hi
    moment = sum((p + (1-p)*t*t)**3 for p in eig)/f
    assert log_bounds(m/moment)[0] > F(85, 10000)*ln2_hi
    print("PASS: full rank, squared Euclidean, gamma >= 9/20")
    print("PASS: 0.0169855 < a < 0.0169856 nats")
    print("PASS: [0.0017, 0.0085] bits strictly inside both rate tests")
    print("PASS: sphere packing at s=2 strictly above the line")


if __name__ == "__main__":
    check()
