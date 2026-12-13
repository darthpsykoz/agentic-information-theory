"""Finite fields GF(q) (q = p^m) and the projective plane PG(2,q).

Elements of GF(q) are integers 0..q-1 indexing coefficient tuples; arithmetic is
by lookup tables built from an explicit irreducible polynomial (checked: every
nonzero element gets an inverse, so the quotient ring is a field).
"""
import itertools

IRRED = {  # monic irreducible polynomials, coefficients low -> high
    (2, 2): [1, 1, 1], (2, 3): [1, 1, 0, 1], (2, 4): [1, 1, 0, 0, 1], (2, 5): [1, 0, 1, 0, 0, 1],
    (3, 2): [2, 2, 1], (3, 3): [1, 2, 0, 1], (5, 2): [2, 1, 1], (7, 2): [3, 1, 1],
}


def factor_pp(q):
    for p in range(2, q + 1):
        if q % p == 0:
            m, t = 0, q
            while t % p == 0:
                t //= p
                m += 1
            assert t == 1, "not a prime power"
            return p, m


class GF:
    def __init__(self, q):
        self.q = q
        p, m = factor_pp(q)
        self.p, self.m = p, m
        els = list(itertools.product(range(p), repeat=m))
        self.idx = {e: i for i, e in enumerate(els)}
        poly = IRRED[(p, m)] if m > 1 else None

        def mulpoly(a, b):
            if m == 1:
                return ((a[0] * b[0]) % p,)
            r = [0] * (2 * m - 1)
            for i in range(m):
                for j in range(m):
                    r[i + j] = (r[i + j] + a[i] * b[j]) % p
            for d in range(2 * m - 2, m - 1, -1):
                c = r[d]
                if c:
                    for k in range(m + 1):
                        r[d - m + k] = (r[d - m + k] - c * poly[k]) % p
            return tuple(r[:m])

        self.add = [[self.idx[tuple((x + y) % p for x, y in zip(a, b))] for b in els] for a in els]
        self.mul = [[self.idx[mulpoly(a, b)] for b in els] for a in els]
        self.zero = self.idx[tuple([0] * m)]
        self.one = self.idx[tuple([1] + [0] * (m - 1))]
        self.inv = [None] * q
        for a in range(q):
            for b in range(q):
                if self.mul[a][b] == self.one:
                    self.inv[a] = b
        assert all(self.inv[a] is not None for a in range(q) if a != self.zero), "not a field"


def pg2(F):
    """Points as normalized triples; lines as frozensets of point indices (dual coordinates)."""
    q, z, o = F.q, F.zero, F.one
    pts = [(a, b, o) for a in range(q) for b in range(q)] + [(a, o, z) for a in range(q)] + [(o, z, z)]
    pidx = {P: i for i, P in enumerate(pts)}

    def dot(u, v):
        s = z
        for x, y in zip(u, v):
            s = F.add[s][F.mul[x][y]]
        return s

    lines = [frozenset(i for i, P in enumerate(pts) if dot(L, P) == z) for L in pts]
    assert all(len(L) == q + 1 for L in lines)
    lines_of_point = [set() for _ in pts]
    for li, L in enumerate(lines):
        for i in L:
            lines_of_point[i].add(li)
    return pts, pidx, lines, lines_of_point
