"""Exact finite identities in the sharp near-capacity support argument."""

from fractions import Fraction as F
from math import comb


def chebyshev(x, n):
    values = [F(1), x]
    for j in range(2, n + 1):
        values.append(2 * x * values[j - 1] - values[j - 2])
    return values


def check_quadrature(r, left, right):
    # The even nodes give a positive (r+1)-point law. The odd nodes
    # give its r-point Gaussian quadrature by finite differences.
    nodes = [left + (right - left) * F(i, 2*r) for i in range(2*r + 1)]
    weights = [F((-1)**i * comb(2*r, i), 2**(2*r - 1)) for i in range(2*r + 1)]
    pairs = list(zip(nodes, weights))
    assert sum(w for _, w in pairs if w > 0) == 1
    assert sum(w for _, w in pairs if w < 0) == -1
    maximum = 4*r + 2
    polys = [chebyshev(1 - 2*p, maximum) for p in nodes]
    moments = [sum(w*v[j] for v, w in zip(polys, weights))
               for j in range(maximum + 1)]
    assert not any(moments[:2*r])
    assert moments[2*r]
    for n in (2*r - 1, 2*r, 3*r, maximum):
        direct = F(0)
        for s in range(n + 1):
            delta = comb(n, s)*sum(w*p**s*(1-p)**(n-s) for p, w in pairs)
            reference = F(comb(2*s, s)*comb(2*n-2*s, n-s), 4**n)
            direct += delta**2 / reference
        spectral = 2*sum(F(comb(2*n, n+j), comb(2*n, n))*moments[j]**2
                         for j in range(2*r, n + 1))
        assert direct == spectral


def check_fejer(m, b):
    # Rational points on the unit circle with nonnegative weights.
    # Evaluate the translated kernel in real coordinates, avoiding floats.
    data = []
    for t in (F(1, 7), F(1, 3), F(1), F(2)):
        x, y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        w = (1-x*x)/8
        data.extend([(x, y, w), (x, -y, w)])
    values = [(chebyshev(x, b+m), w) for x, _, w in data]
    moments = [sum(v[j]*w for v, w in values) for j in range(b+m+1)]
    spectral = sum(F(m-abs(j), m)*moments[abs(b+j)]**2
                   for j in range(1-m, m))
    direct = F(0)
    for x, y, w in data:
        for u, v, z in data:
            dot = x*u + y*v
            poly = chebyshev(dot, max(m, b))
            kernel = F(m) if dot == 1 else (1-poly[m])/(m*(1-dot))
            assert kernel >= 0
            direct += w*z*poly[b]*kernel
    assert direct == spectral
    if b == 0:
        assert direct >= m*sum(w*w for _, _, w in data)
    return direct


if __name__ == "__main__":
    for r in range(1, 11):
        for a, b in [(F(0), F(1)), (F(1, 8), F(4, 5)), (F(1, 32), F(1, 8))]:
            check_quadrature(r, a, b)
    for m in range(1, 25):
        base = check_fejer(m, 0)
        for shift in (1, m, 2*m, 3*m):
            assert check_fejer(m, shift) <= base
    print("30 quadratures, 120 spectral comparisons, 120 Fejer sums passed")
