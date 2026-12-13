# Projective plane PG(2,q) utilities for small q (prime, 4, 8).
import itertools


class GF:
    def __init__(self, q):
        self.q = q
        if q in (2, 3, 5, 7, 11, 13):
            self.add = lambda a, b: (a + b) % q
            self.mul = lambda a, b: (a * b) % q
            self.neg = lambda a: (-a) % q
            self.inv = lambda a: pow(a, q - 2, q)
        elif q == 4:
            # elements 0,1,2=w,3=w+1 with w^2=w+1
            T = [[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]]
            self.add = lambda a, b: a ^ b
            self.mul = lambda a, b: T[a][b]
            self.neg = lambda a: a
            self.inv = lambda a: {1: 1, 2: 3, 3: 2}[a]
        elif q == 8:
            def m(a, b):
                r = 0
                for i in range(3):
                    if b >> i & 1:
                        r ^= a << i
                for i in (4, 3):
                    if r >> i & 1:
                        r ^= 0b1011 << (i - 3)
                return r
            M = [[m(a, b) for b in range(8)] for a in range(8)]
            self.add = lambda a, b: a ^ b
            self.mul = lambda a, b: M[a][b]
            self.neg = lambda a: a
            I = {a: [b for b in range(1, 8) if M[a][b] == 1][0] for a in range(1, 8)}
            self.inv = lambda a: I[a]
        else:
            raise ValueError(q)
        self.els = list(range(q))


def proj_points(F):
    pts = []
    for v in itertools.product(F.els, repeat=3):
        if any(v):
            f = [x for x in v if x][0]
            if f == 1:
                pts.append(v)
    return pts


def det3(F, a, b, c):
    A, M = F.add, F.mul
    t1 = M(a[0], A(M(b[1], c[2]), F.neg(M(b[2], c[1]))))
    t2 = M(a[1], A(M(b[0], c[2]), F.neg(M(b[2], c[0]))))
    t3 = M(a[2], A(M(b[0], c[1]), F.neg(M(b[1], c[0]))))
    return A(A(t1, F.neg(t2)), t3)


class Plane:
    def __init__(self, q):
        F = GF(q)
        self.F, self.q = F, q
        self.pts = proj_points(F)
        n = self.n = len(self.pts)
        self.idx = {p: i for i, p in enumerate(self.pts)}
        self.col = [[[det3(F, self.pts[a], self.pts[b], self.pts[c]) == 0
                      for c in range(n)] for b in range(n)] for a in range(n)]
        self.line = {}
        for a in range(n):
            for b in range(n):
                if a != b:
                    self.line[(a, b)] = [c for c in range(n) if self.col[a][b][c]]
        self.e = [self.idx[(1, 0, 0)], self.idx[(0, 1, 0)], self.idx[(0, 0, 1)]]

    def span(self, ps):
        """Projective points in the span of the given projective points."""
        ps = sorted(set(ps))
        if len(ps) == 1:
            return ps
        a, b = ps[0], ps[1]
        L = self.line[(a, b)]
        if all(c in L for c in ps[2:]):
            return L
        return list(range(self.n))
