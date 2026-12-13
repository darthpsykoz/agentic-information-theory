"""Exact scalar checks for the qubit one-copy proof. Run with python3, no -O."""
from fractions import Fraction as F
from math import isqrt


def root(x):
    """Enclose sqrt(x) using integer square roots."""
    scale = 10**16
    m = isqrt(x.numerator * scale**2 // x.denominator)
    return F(m, scale), F(m + 1, scale)


def log_pos(x):
    """Bound ln(x) for x >= 1 by the atanh series with geometric tail."""
    assert x >= 1
    z = (x - 1) / (x + 1)
    n = 100
    lo = 2 * sum(z**i / i for i in range(1, 2*n, 2))
    return lo, lo + 2*z**(2*n + 1) / ((2*n + 1) * (1 - z*z))


def entropy(x):
    assert 0 < x <= F(1, 2)
    a, b = log_pos(1/x)
    c, d = log_pos(1/(1-x))
    e, f = log_pos(F(2))
    return (x*a + (1-x)*c)/f, (x*b + (1-x)*d)/e


def check():
    # The three k choices for p >= 3/5.
    a = root(F(3, 5))[0]
    for s, k in [(F(1, 50), F(1)), (F(1, 20), F(4, 5))]:
        assert s < F(2, 5)*k*k/(1 + k*k)
        assert root(F(2, 5)-s)[1] + k*root(s)[1] < a
    assert (1 + F(141, 200)**2)*F(2, 5) < F(3, 5)
    assert 49 < 2**6 and 19**4 < 2**17
    for k, slope in [(F(4, 5), 6), (F(141, 200), F(17, 4))]:
        t = 1/k - 1
        assert slope*(t + t*t/4) < 2

    # Moderate distortion. Check the least margin in the dual condition.
    s = F(4, 25)
    q0 = s * (2 - F(1, 2)/(1-s))
    assert entropy(s)[0] > F(634, 1000)
    assert entropy(q0)[1] - entropy(s)[0] < s*F(17, 20)
    assert entropy(F(3, 10))[0] > F(87, 100)
    k, w = F(23, 50), F(83, 100)
    assert w*w < F(7, 10)
    assert F(2, 5)*(1 + k*(2*k-w)) > (3*k-w)*root(F(1, 2))[1]
    assert F(21, 4)**5 < 2**12
    assert log_pos(F(21, 4))[1] < 2
    assert F(12, 5)*(1/k-1) < F(29, 10)

    # Enclose both entropy values in the two-copy comparison.
    def mass_bounds(d):
        l, r = root(1-d)
        return 2*(l-F(1, 2))**2, 2*(r-F(1, 2))**2

    lo, hi = mass_bounds(F(3, 10))
    assert q0 < lo < hi < F(1, 2)
    assert F(772178, 10**6) < entropy(lo)[0]
    assert entropy(hi)[1] < F(772179, 10**6)
    lo, hi = mass_bounds(F(3, 5))
    assert F(609651, 10**6) < (1 + entropy(lo)[0])/2
    assert (1 + entropy(hi)[1])/2 < F(609652, 10**6)

    # Source bias at the convexity transition.
    l, r = F(915693, 10**6), F(915694, 10**6)
    assert l*l*log_pos(l/(1-l))[1] < 2 < r*r*log_pos(r/(1-r))[0]
    print("Passed dual and entropy constants, two-copy witness, bias threshold.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check()
