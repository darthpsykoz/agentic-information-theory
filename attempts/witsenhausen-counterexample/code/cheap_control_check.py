"""Check the cheap-control asymptotics. Run with Python 3, no dependencies.

Exact rational identities first. The finite-s comparisons are floating-point
diagnostics of the one-tail calculation, not bounds on the optimum.
"""
from fractions import Fraction as F
from math import exp, fsum, log, pi, sin, sqrt


def check_identities():
    for i in range(1, 100):
        r = F(i, 100)
        h, j = (1 - r) / 2, (1 + r) / 2
        c = 1 / h
        rate = r * c
        height = 1 / (j * rate)
        assert (c - 1)**2 == 1 + r * c**2
        assert h * (1 + c) - 1 / c == 1
        assert (1 + r) / (2 * c) == h * j
        # At stationarity the exponential cost equals 1/(h*j).
        assert c + 1 / r - 1 / (h * j) == height
        assert rate * height == 1 / j


def tail_series(x):
    # Q(x)/phi(x) = (1 - correction/x^2)/x. Also keep the
    # correction separately to avoid subtracting two large costs.
    assert x > 12
    term = correction = 1.
    for n in range(1, 12):
        term *= -(2 * n + 1) / x**2
        correction += term
    return 1 - correction / x**2, correction


def binary_integral(d, z, step):
    # Direct trapezoid integration of the two likelihoods' harmonic
    # weight relative to p*phi(z) on the rescaled observation axis.
    def value(u):
        left = -u * (1 - z / d) - (u / d)**2 / 2
        right = u * z / d - (u / d)**2 / 2
        return exp(min(left, right)) / (1 + exp(-abs(u)))

    n = int(48 / min(z / d, 1 - z / d) / step) + 1
    return step * (fsum(value(i * step) for i in range(1 - n, n))
                   + (value(-n * step) + value(n * step)) / 2)


def diagnostic(sigma, s):
    r = 1 / (4 * sigma**2)
    h, j = (1 - r) / 2, (1 + r) / 2
    c = 1 / h
    lam = r * c
    A = log(sqrt(2 * pi * r))
    B = sqrt(pi / 2) / sin(pi * h)
    H = 1 / (j * lam)
    w = c
    v = j * w + log(B * h * j) / h
    m = c * s + ((1 + c) * log(c * s) + A + v) / s
    d = m - w / m
    x = sqrt(r) * m
    factor, correction = tail_series(x)
    log_p = -x**2 / 2 + log(factor / (x * sqrt(2 * pi)))
    log_base = (-r * (c * s)**2 / 2 - (1 + (1 + c) * lam) * log(c * s)
                - (1 + lam) * A)
    z = d / 2 + log_p / d
    coarse = binary_integral(d, z, .2)
    fine = binary_integral(d, z, .1)
    assert abs(coarse - fine) < 1e-10
    price = d * exp((s - z) * (s + z) / 2) * fine / sqrt(2 * pi)
    # E[2dX - d^2 | X >= m/2], before the exponentially small
    # correction from replacing the cancellation baseline by affine.
    saving = d * (m - d) + d * m * correction / (x**2 * factor)
    return (exp(log_p - log_base + lam * v), price * h * j,
            exp(log_p - log_base + lam * v) * (saving - price) / H)


if __name__ == "__main__":
    check_identities()
    print("99 rational parameter checks passed")
    print("sigma     s    mass ratio   price ratio    gain ratio")
    for sigma in (.55, .75, 1., 5.):
        for s in (64, 256, 1024, 4096):
            ratios = diagnostic(sigma, s)
            print(f"{sigma:5.2f} {s:5d}", *(f"{x:13.8f}" for x in ratios))
        assert max(abs(x - 1) for x in ratios) < .001
