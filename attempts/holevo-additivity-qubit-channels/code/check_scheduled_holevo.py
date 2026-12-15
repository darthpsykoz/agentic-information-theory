"""Exact checks for the 2026-12-15 qubit Holevo attempt. Standard library only."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import isqrt


def check_faces():
    # det G = sum_{ij in edges} x_i x_j, x = (r0,r1,y0,y1).
    # On a rank-one endpoint support E the logarithmic coefficient is
    # sum_{i in E,j active outside E} e_i x_j (1 - adjacency[i,j]).
    edges = {(0, 3), (1, 2), (2, 3)}
    edges |= {(j, i) for i, j in edges}
    count = 0
    for mask in (7, 11, 15):
        active = {i for i in range(4) if mask & (1 << i)}
        for sub in range(1, 16):
            end = {i for i in range(4) if sub & (1 << i)}
            if not end < active:
                continue
            count += 1
            if edges.isdisjoint(product(end, end)):
                assert any(pair not in edges for pair in product(end, active - end))
    return count


def check_constants():
    # Clear denominators in the local L estimate, in ascending powers of m.
    def mul(a, b):
        out = [Q(0)] * (len(a) + len(b) - 1)
        for i, u in enumerate(a):
            for j, v in enumerate(b):
                out[i+j] += u*v
        return out

    lhs = mul([1, Q(1, 8)], [1, -1]) + [0]
    rhs = mul([1, Q(-1, 2)], mul([1, Q(-1, 8)], [1, Q(-1, 8)]))
    diff = [a-b for a, b in zip(rhs, lhs)]
    assert diff[0] == 0 and diff[1] > 0 and diff[2] + diff[3] > 0 > diff[3]
    # Integral of w/(1+w)^4 after u = 1/(1+w).
    assert 2 * (Q(1, 2) - Q(1, 3)) == Q(1, 3)
    assert Q(1, 8 * 8 * 3**2 * 4**2) == Q(1, 9216)
    assert Q(1, 9216 * 32**2) > Q(1, 2**24)


def log_unit(x):
    """Enclose ln x on [1,2] by the atanh series and a geometric tail."""
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    total = sum(2*z**k/k for k in range(1, 32, 2))
    return total, total + 2*z**33/(33*(1-z*z))


LN2 = log_unit(Q(2))


@lru_cache(None)
def neglog(x):
    assert 0 < x <= 1
    n = 0
    while x < 1:
        n += 1
        x *= 2
    lo, hi = log_unit(x)
    return n*LN2[0]-hi, n*LN2[1]-lo


def entropy_term(lo, hi):
    if hi == 0:
        return Q(0), Q(0)
    return lo*neglog(hi)[0], hi*neglog(lo)[1]


@lru_cache(None)
def scalar(a, b, c):
    """Enclose f in nats at (a,b,c,0), with integer masses."""
    n = a+b+c
    if not n:
        return Q(0), Q(0)
    scale = 1 << 60
    disc = (n*n - 4*b*c)*scale**2
    root = isqrt(disc)
    low = Q(root, n*scale)
    high = Q(root + (root**2 < disc), n*scale)
    eig = [entropy_term((1-high)/2, (1-low)/2),
           entropy_term((1+low)/2, (1+high)/2)]
    diag = [entropy_term(Q(j, n), Q(j, n)) for j in (a, b, c)]
    return tuple(n*(sum(e[k] for e in eig)-sum(e[1-k] for e in diag))
                 for k in (0, 1))


def check_grid():
    count = 0
    for n in range(3, 17):
        for t in range(1, (n-1)//2+1):
            a = n-2*t
            # Largest determinant compatible with this diagonal.
            d = Q(2*t*a, n*n)
            for i, j, k in product(range(a+1), range(t+1), range(t+1)):
                distance = abs(Q(i, a)-Q(j, t))
                if not distance:
                    continue
                gap = (scalar(i, j, k)[0] + scalar(a-i, t-j, t-k)[0]
                       - scalar(a, t, t)[1]) / n
                assert gap > d**4 * distance**2 / 9216
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    check_constants()
    print("Endpoint support pairs:", check_faces())
    print("Nonproportional coherent trace splits:", check_grid())
    print("All exact checks passed.")
