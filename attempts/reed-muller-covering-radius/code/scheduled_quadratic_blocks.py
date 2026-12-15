"""Exact checks for the integral hyperplane argument. Standard library only."""
from itertools import combinations, product
from random import Random

from scheduled_ternary import walsh


def dot(x, y):
    return (x & y).bit_count() % 2


def support(r):
    return {x for x in range(1 << r)
            if sum((x >> i) & (x >> (i + 1)) & 1 for i in range(0, r, 2)) % 2}


def scalar_bounds():
    # |b| <= 64 and |a| <= 2.
    for a, b in product(range(-2, 3), range(-64, 65)):
        g = b - 2*a
        assert 2*a*g <= g*g + g%2 + 4*(abs(a) == 2)
        if g % 2:
            assert 4*(abs(g)-1) <= g*g-1
        else:
            assert 2*abs(g) <= g*g
    weights = {512} | {512 + s*(512 >> j)
                       for j in range(6) for s in (-1, 1)}
    cases = [(m, w) for m in range(0, 40, 4) for w in weights
             if 508-8*m <= w <= 256+6*m]
    assert {w for m, w in cases} == {256, 384, 448}
    for m, w in cases:
        excess = 256+6*m-w
        if w == 256:
            assert excess < 4*64 and 576-m//2 > 259
        elif w == 384:
            assert m > 0 and excess <= 88
        else:
            assert m > 16 and excess <= 24
    print(len(cases), "candidate (m, weight) pairs before block exclusions")


def partial_inversion():
    rng = Random(110040)
    for r in (2, 4, 6):
        size = 1 << (10-r)
        for _ in range(10):
            g = [rng.randint(-68, 68) for _ in range(1024)]
            hg = walsh(g)
            rows = [walsh(g[i:i+size]) for i in range(0, 1024, size)]
            for y in range(size):
                assert walsh(hg[y::size]) == [row[y] << r for row in rows]
    print("30 partial inversions passed")


def geometry():
    for r in (2, 4, 6):
        p = support(r)
        assert len(p) == {2: 1, 4: 6, 6: 28}[r]
        assert max(sum(dot(x, y) == b for x in p)
                   for y in range(1, 1 << r) for b in (0, 1)) == 1 << (r-2)

    p = support(4)
    assert len({x ^ y for x, y in combinations(p, 2)}) == 15
    for t in set(range(16)) - p:
        q = {x ^ t for x in p}
        triples = [set(v) for v in combinations(q, 3) if v[0] ^ v[1] ^ v[2] == 0]
        assert len(triples) == 2 and triples[0] | triples[1] == q

    # Enumerate arrays via first column and first row, including constants.
    # Orthogonality makes 7*16^2 the cap on squared transform norm.
    alphabet = (-5, -1, 1, 5)
    count = 0
    for entries in product(alphabet, repeat=7):
        col, row = entries[:4], entries[:1]+entries[4:]
        z = [i+j-entries[0] for i in col for j in row]
        if not set(z).issubset(alphabet):
            continue
        count += 1
        c = walsh(z)
        assert sum(v != 0 for v in c) <= 7
        if max(map(abs, c)) <= 16:
            assert max(map(abs, z)) == 1
    print(count, "admissible additive arrays checked")


def rank_six():
    # Truth tables as 64-bit masks, Gray code over all ANF coefficients.
    p = sum(1 << x for x in support(6))
    linear = [sum(dot(1 << i, x) << x for x in range(64)) for i in range(6)]
    basis = [(1 << 64)-1] + linear + [a & b for a, b in combinations(linear, 2)]
    assert len(basis) == 22
    q = 0
    kept = {0}
    for i in range(1, 1 << len(basis)):
        q ^= basis[(i & -i).bit_length()-1]
        if (q & ~p).bit_count() <= 1:
            kept.add(q)
    assert kept == {0, p}
    print(1 << len(basis), "quadratics checked, only 0 and P survive")


def incidence():
    for ell in range(8):
        good = {k for k in range(1, 8) if not dot(k, ell)}
        assert len(good) == (3 if ell else 7)
        for i, j in combinations(good, 2):
            plane = {i, j, i ^ j}
            assert plane <= good
            for x in range(8):
                assert sum(dot(x, k) for k in plane) in (0, 2)
                if not ell and x:
                    assert sum(dot(x, k) for k in good) == 4
    print("All quotient incidence checks passed")


if __name__ == "__main__":
    scalar_bounds()
    partial_inversion()
    geometry()
    rank_six()
    incidence()
