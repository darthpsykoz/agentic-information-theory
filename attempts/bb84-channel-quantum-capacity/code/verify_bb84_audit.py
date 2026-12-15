"""Independent scalar checks for the BB84 audit. Standard library, Python 3.

All bound decisions below are rational. The two input files are read only to
check their exact structure and channel parameters, not the entropy spectra.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json


def log_interval(x):
    """Enclose ln x by the positive series -ln(1-z) after binary reduction."""
    x = F(x)
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**k:
        k -= 1
    y = x / F(2)**k
    assert 1 <= y < 2

    def bounds(z):
        assert 0 <= z <= F(1, 2)
        partial = sum(z**i / i for i in range(1, 61))
        return partial, partial + z**61 / (61 * (1-z))

    a, b = bounds(F(1, 2))
    c, d = bounds(1-1/y)
    return min(k*a, k*b)+c, max(k*a, k*b)+d


def root_upper(x):
    s = 10**12
    return F(1+isqrt(x.numerator*s*s//x.denominator), s)


def constants():
    assert F(69, 100) < log_interval(2)[0] < log_interval(2)[1] < F(7, 10)
    assert F(69, 10) < log_interval(999)[0] < log_interval(999)[1] < 7
    assert log_interval(3000)[1] < 9
    # At y <= 3.7 the worst base argument is <= -3.2.
    assert log_interval(24)[1] < F(16, 5)
    ge = F(16, 5*23) + F(28, 1000)
    se = 2*(F(1, 24)+F(2, 1000))
    assert ge/2 + F(55, 100)*se < F(991, 1000)*F(15, 100)
    assert F(105, 100)*F(1028, 1000) < F(991, 1000)*(F(37, 20)-F(7, 10))
    assert 1 + F(28, 1000) + 4*F(55, 100) + 4*F(35, 100) < 5
    assert (1-F(1, 10**6))*(1-F(2, 1000))**4 > F(991, 1000)


def rates(q, old_n, old_digits, new_n, new_digits):
    c = root_upper(4*q*(1-q))
    r = c/(1-2*q)**2
    a = log_interval((1-q)/q)[0]
    d = 4*q + q*q
    y = (a-5)/d
    old = (1-c)**2/(8*q)
    for n, digits, prefactor, exponent, log_m in (
        (old_n, old_digits, F(2), old,
         log_interval(old_n*(1+q)/q**2)[1]-old/(1+q)),
        (new_n, new_digits, 4*d, y+1,
         log_interval(4*d*new_n/q**2)[1]-y-1),
    ):
        assert log_interval(prefactor/F(69, 100))[1] + digits*log_interval(10)[1] < exponent
        # sqrt(M*(1+r)^n) < tail, then test the uniqueness criterion.
        tail = F(69, 100)*(1-2*root_upper(r))
        assert tail > 0 and log_m+n*log_interval(1+r)[1] < 2*log_interval(tail)[0]
        print(f"q={q}  gap < 10^-{digits} bits  unique through n={n}")


def certificate_data():
    for name, q, v, size, cutoff in (
        ("q51_400", F(51, 400), F(17799, 44402), 601, 740),
        ("q629_5000", F(629, 5000), F(2749359, 7001282), 481, 600),
    ):
        data = json.loads(Path(__file__).with_name(f"cert_bb84_{name}.json").read_text())
        assert F(*data["p"]) == q and data["output_levels"] == cutoff
        rows = data["amplitudes"]
        assert len(rows) == 2 and all(len(row) == size for row in rows)
        for i, row in enumerate(rows):
            assert all(type(x) is int and z == 0 and (x == 0 or k % 3 == i)
                       for k, (x, z) in enumerate(row))
            assert sum(x*x for x, _ in row) > 0
        b = 1 - 4*q*(1-q)
        assert b == (1-2*q)**2 and (1-b)/(2*b) == v
        assert (1+v)*2*b/(1+b) == 1
        assert b > F(1, 2)
    assert (1-2*F(1464, 10000))**2 > F(1, 2) > (1-2*F(14645, 100000))**2
    assert (1-2*F(12680, 100000))**2 > F(200, 359)
    assert log_interval(7)[0] > F(27, 14)
    assert 4*F(51, 400)*F(349, 400) == F(17799, 40000)
    # Prior Lin rate and sharper rate from the rank-two 51/400 certificate.
    for n, cutoff, const, eps, bits, lower, rate in (
        (10**21, 840, 2048, F(15, 10**13), 41, F(106, 10**12), F(3, 10**32)),
        (8*10**15, 740, 1166, F(8, 10**8), 26, F(4379, 10**9), F(26, 10**23)),
    ):
        assert n >= 64*cutoff**2 and F(const*cutoff**2, n) < eps
        assert 3*(1+eps)/eps < 2**bits and (lower-(bits+2)*eps)/n > rate
    print("Exact certificate input, threshold and conditional rate checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    constants()
    rates(F(1, 1000), 1400, 47, 7200, 209)
    rates(F(1, 10000), 59000, 520, 525000, 4574)
    certificate_data()
