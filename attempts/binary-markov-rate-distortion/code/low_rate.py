"""Finite rational checks for the low-rate BSMS attempt. No dependencies."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod

P = F(1, 4)
RHO = 1 - 2*P


def words(n):
    return product((-1, 1), repeat=n)


def source(x):
    return F(1, 2)*prod(P if a != b else 1-P for a, b in zip(x, x[1:]))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def matrix(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def mul(a, b):
    return [[dot(row, col) for col in zip(*b)] for row in a]


def form(x, h):
    return sum(a*dot(row, x) for a, row in zip(x, h))


def trace_square(a):
    return sum(dot(row, col) for row, col in zip(a, zip(*a)))


def cumulant(i, j, k, l):
    a, b, c, d = sorted((i, j, k, l))
    return -2*RHO**(c-a+d-b)


def coefficients():
    n = 5
    r = matrix(n, lambda i, j: RHO**abs(i-j))
    h = matrix(n, lambda i, j: F([0, 2, -3, 1, 0][abs(i-j)], 4))
    hr = mul(h, r)
    rhr = mul(r, hr)
    mean = sum(source(x)*form(x, h) for x in words(n))
    for y in words(n):
        second = fourth = 0
        for x in words(n):
            s, w = dot(x, y), form(x, h) - mean
            second += source(x)*(s*s-w)/2
            fourth += source(x)*(s**4-6*s*s*w+3*w*w)/24
        assert second == form(y, r)/2
        residual = sum(
            cumulant(i, j, k, l)*(y[i]*y[j]*y[k]*y[l]
                                    - 6*y[i]*y[j]*h[k][l]+3*h[i][j]*h[k][l])
            for i, j, k, l in product(range(n), repeat=4)
        )/24
        assert fourth-second**2/2 == trace_square(hr)/4-form(y, rhr)/2+residual
    print("Log coefficients through degree four:", 2**n, "fields")


def join():
    # The joining identity holds for any positive block weights.
    lengths = (2, 3, 4)

    def weight(x):
        return prod(4+(-1)**i*a for i, a in enumerate(x))*(3+x[0]*x[-1])

    mass, last = 1, 0
    for n in lengths:
        tilted = {x: source(x)*weight(x) for x in words(n)}
        z = sum(tilted.values())
        f, g, d = (sum(v*fn(x) for x, v in tilted.items())/z for fn in
                   (lambda x: x[0], lambda x: x[-1], lambda x: x[0]*x[-1]))
        factor = 1+RHO*last*f
        mass *= z*factor
        last = (g+RHO*last*d)/factor
    full = {x: source(x)*weight(x[:2])*weight(x[2:5])*weight(x[5:])
            for x in words(sum(lengths))}
    assert mass == sum(full.values())
    assert mass*last == sum(x[-1]*v for x, v in full.items())
    print("Joined mass and endpoint mean:", mass, last)


def grid():
    n, length = 7, 3
    q = defaultdict(F)
    for shift in range(length):
        cells = [(i+shift)//length for i in range(n)]
        count = cells[-1]+1
        for signs in words(count):
            q[tuple(signs[j] for j in cells)] += F(1, length*2**count)
    assert sum(q.values()) == 1
    c = matrix(n, lambda i, j: max(0, 1-F(abs(i-j), length)))
    r = matrix(n, lambda i, j: RHO**abs(i-j))
    assert c == matrix(n, lambda i, j: sum(w*y[i]*y[j] for y, w in q.items()))
    lhs = 0
    for x in words(n):
        m2, m4 = (sum(w*dot(x, y)**a for y, w in q.items()) for a in (2, 4))
        assert m2 == form(x, c)
        lhs += source(x)*(m4-3*m2**2)
    mean = sum(w*form(y, r) for y, w in q.items())
    var = sum(w*(form(y, r)-mean)**2 for y, w in q.items())
    error = sum(cumulant(i, j, k, l)*(
        sum(w*y[i]*y[j]*y[k]*y[l] for y, w in q.items())-3*c[i][j]*c[k][l])
        for i, j, k, l in product(range(n), repeat=4))
    assert lhs == 3*var-6*trace_square(mul(c, r))+error
    print("Random grid fourth coefficient:", lhs/24)


def compression():
    for length in range(8, 81):
        for m in range(1, length//8+1):
            w = length//(8*m)
            blocks = [range(i, i+w) for i in range(w, 4*m*w, 2*w)]
            assert len(blocks) == 2*m and blocks[-1][-1]+w < length

            def ramp(i, j):
                return max(j-i, 0)

            for a, rows in enumerate(blocks):
                for b, cols in enumerate(blocks):
                    total = sum(ramp(i-w, j)-2*ramp(i, j)+ramp(i+w, j)
                                for i in rows for j in cols)
                    assert F(total, w*length) == (a == b)*F(2*w*w+1, 3*length)
    print("Compressed triangles: all lengths 8 through 80 and admissible ranks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    coefficients()
    join()
    grid()
    compression()
