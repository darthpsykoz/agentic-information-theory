"""Exact Bernstein certificate for the scalar inequality, Python 3 stdlib."""
from fractions import Fraction as Q
from math import comb


class Poly(dict):
    """Sparse bivariate polynomials with rational coefficients."""

    def __add__(self, other):
        result = Poly(self)
        for k, a in polynomial(other).items():
            result[k] = result.get(k, 0) + a
        return result

    __radd__ = __add__

    def __mul__(self, other):
        result = Poly()
        for (i, j), a in self.items():
            for (k, l), b in polynomial(other).items():
                key = i + k, j + l
                result[key] = result.get(key, 0) + a * b
        return result

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return other + (-1)*self


def polynomial(x):
    return x if isinstance(x, Poly) else Poly({(0, 0): Q(x)})


def numerator(y, x):
    r = 1 + y
    scale = 1 + Q(1, 3)*y
    d = 1 - Q(1, 9)*x*x
    c = (1 - x)*d
    a = r*r + d*d
    b = 2*scale*scale*d*d
    return ((3*a - b)*scale*(r + c)
            - (a + b)*(r*(r + c) + (1 - scale*scale)*c))


def check(name, y, x, order):
    p = numerator(y, x)
    assert all(i >= order or not a for (i, j), a in p.items())
    p = {(i-order, j): a for (i, j), a in p.items() if a}
    n = max(i for i, j in p)
    m = max(j for i, j in p)
    coefficients = [
        sum(a * Q(comb(k, i), comb(n, i)) * Q(comb(l, j), comb(m, j))
            for (i, j), a in p.items() if i <= k and j <= l)
        for k in range(n+1) for l in range(m+1)
    ]
    print(name, (n, m), len(coefficients), min(coefficients))
    assert min(coefficients) > Q(1, 100)


if __name__ == '__main__':
    u, v = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    h, end = Q(27, 100), Q(5, 4)
    check("x <= y <= h", h*u, h*u*v, 2)
    check("y <= x <= h", h*u*v, h*u, 2)
    check("h <= y", h + (end-h)*u, h*v, 0)
