"""Exact regression checks for the derivative-minor construction. Python 3.9+."""
from functools import lru_cache
from itertools import combinations
from math import comb

from ternary_chowdhury import field


def binary_tables():
    # GF(8) in the basis 1,u,u^2 with u^3 = u+1.
    def product(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 0b1011
        return out

    add = [[a ^ b for b in range(8)] for a in range(8)]
    mul = [[product(a, b) for b in range(8)] for a in range(8)]
    return add, list(range(8)), mul, [None] + [row.index(1) for row in mul[1:]]


def tables(p, c):
    # Quadratic extension u^2=c. Table inversion checks the field choice.
    q = p*p
    add = [[(a+b) % p + p*((a//p+b//p) % p) for b in range(q)] for a in range(q)]
    neg = [row.index(0) for row in add]

    def product(x, y):
        b, a = divmod(x, p)
        d, e = divmod(y, p)
        return (a*e+b*d*c) % p + p*((a*d+b*e) % p)

    mul = [[product(x, y) for y in range(q)] for x in range(q)]
    return add, neg, mul, [None] + [row.index(1) for row in mul[1:]]


def matchings(X, r):
    if not r:
        yield ()
        return
    if len(X) > 2*r:
        yield from matchings(X[1:], r)
    for i in range(1, len(X)):
        for rest in matchings(X[1:i]+X[i+1:], r-1):
            yield ((X[0], X[i]),)+rest


def instance(p, ops, e, r, mode):
    add, neg, mul, inv = ops
    q = len(add)
    D = (p-1)*(e+1)
    m = 2*r-1+e if mode == "matrix" else 2*r+e+p-2
    X = tuple(range(m))
    assert m <= q and m-r >= D

    def prod(values):
        out = 1
        for x in values:
            out = mul[out][x]
        return out

    def power(x, j):
        return prod([x]*j)

    def minus(x, y):
        return add[x][neg[y]]

    def det(rows):
        # Row reduction, preserving sign and pivot factors.
        a = [list(row) for row in rows]
        z = 1
        for i in range(len(a)):
            k = next((j for j in range(i, len(a)) if a[j][i]), None)
            if k is None:
                return 0
            if k != i:
                a[i], a[k] = a[k], a[i]
                z = neg[z]
            z = mul[z][a[i][i]]
            for j in range(i+1, len(a)):
                b = mul[a[j][i]][inv[a[i][i]]]
                if b:
                    a[j] = [minus(x, mul[b][y]) for x, y in zip(a[j], a[i])]
        return z

    def vand(B):
        return prod(minus(y, x) for x, y in combinations(B, 2))

    exps = [i for i in range(D+e+1) if (i+1) % p]
    assert len(exps) == D
    W = [[power(x, i) for i in exps] for x in X]

    @lru_cache(None)
    def minor(C):
        return mul[det(W[x] for x in C)][inv[vand(C)]]

    if mode == "matrix":
        # j=0 or 1. Check the actual determinants in every matrix column.
        j = m-r-D
        assert j in (0, 1)
        V = [[power(x, i) for i in range(r+1)] for x in X]
        total = 0
        vectors = []
        for H in combinations(X, j):
            lam = {}
            for B in combinations(X, r):
                C = tuple(x for x in X if x not in B and x not in H)
                lam[B] = mul[minor(C)][inv[power(vand(B), e)]] if len(C) == D else 0
            vectors.append(list(lam.values()))
            for S in combinations(X, r-1):
                Y = tuple(x for x in X if x not in S)
                for U in combinations(Y, e):
                    s = 0
                    for b in Y:
                        if b in U:
                            continue
                        B = tuple(sorted(S+(b,)))
                        entry = prod(det(V[x] for x in (u,)+B) for u in U)
                        s = add[s][mul[lam[B]][entry]]
                    assert s == 0
                    total += 1
        pivots = {}
        for row in vectors:
            for i, a in enumerate(row):
                if not a:
                    continue
                if i not in pivots:
                    pivots[i] = [mul[inv[a]][x] for x in row]
                    break
                row[:] = [minus(x, mul[a][y]) for x, y in zip(row, pivots[i])]
        assert len(pivots) == (m-e-1 if j else 1)
        print("matrix", q, r+1, e, "column checks", total, "span", len(pivots))
        return

    assert m-r == D
    if mode == "matching":
        count = support = 0
        values = {}
        for B in combinations(X, r):
            values[B] = minor(tuple(x for x in X if x not in B))
            support += bool(values[B])
        assert support
        for U in combinations(X, e):
            Y = tuple(x for x in X if x not in U)
            f = {B: mul[v][prod(minus(u, x) for u in U for x in B)]
                 for B, v in values.items() if not set(U).intersection(B)}
            for pairs in matchings(Y, r):
                s = 0
                for mask in range(1 << r):
                    B = tuple(sorted(pair[mask >> i & 1] for i, pair in enumerate(pairs)))
                    x = f[B]
                    s = add[s][neg[x] if bin(mask).count("1") % 2 else x]
                assert s == 0
                count += 1
        print("matching", q, r, e, "equations", count, "support", support)
    else:
        # One (D+1)-set at the 81-point projection. Check every moment.
        T = X[:D+1]
        v = [minor(tuple(x for x in T if x != b)) for b in T]
        assert any(v)
        for i in range(e+1):
            s = 0
            for b, a in zip(T, v):
                s = add[s][mul[a][power(b, i)]]
            assert s == 0
        print("moments", q, r, e, "equations", e+1, "nonzero", sum(map(bool, v)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    instance(2, binary_tables(), 3, 3, "matrix")
    instance(3, tables(3, 2), 1, 4, "matrix")
    instance(3, field(3, 4), 2, 5, "matrix")
    instance(3, field(3, 4), 1, 5, "matrix")
    instance(3, tables(3, 2), 2, 3, "matching")
    instance(5, tables(5, 2), 1, 4, "matching")
    instance(3, field(4, 7), 26, 27, "moments")
    for p, q, k in [(3, 81, 30), (11, 121, 61), (5, 125, 57), (13, 169, 84)]:
        assert k == 1 + ((p-2)*q+6*p-10)//(2*p-3)
        bounds = []
        for e in range(q-2*k+5):
            m = 2*k-3+e
            j = m-(k-1)-(e+1)*(p-1)
            assert j >= p-2
            bounds.append(m-e-1 if j == 1 else comb(k-1+j, j))
        print("bounds", q, k, len(bounds), min(bounds))
