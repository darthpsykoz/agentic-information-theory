"""Finite regression checks for the Boolean lift, using only exact arithmetic.

Run with python3 (without -O). No GKR lower bound or global level theorem
is assumed by these tests, and neither theorem is established here.
"""

from fractions import Fraction
from itertools import product


def sign(s, t):
    return (-1) ** ((s ^ t ^ ((s >> 1) & (t >> 1)).bit_count()) & 1)


def check_gadget(q):
    # Raw sign matrix A. (A A^t)^2 = 2^{-q} M^2 (A A^t).
    m = 2 ** (q + 1)
    rows = [[sign(s, t) for t in range(m)] for s in range(m)]
    assert all(sum(row) == 0 for row in rows)
    assert rows == [list(col) for col in zip(*rows)]
    gram = [[sum(a * b for a, b in zip(r, s)) for r in rows] for s in rows]
    for i, j in product(range(m), repeat=2):
        assert gram[i][i] == m
        assert (1 << q) * sum(a * b for a, b in zip(gram[i], gram[j])) == m*m*gram[i][j]


def check_slices():
    # Two coordinates, four symbols each. Enumerate every nonempty side.
    # A cylinder fixing j positions has size 4^(2-j), so its maximizing
    # score times 16 is the number of compatible points times 2^j.
    tables = list(product(range(4), repeat=2))
    cylinders = []
    for pattern in product(range(-1, 4), repeat=2):
        mask = sum(1 << i for i, u in enumerate(tables)
                   if all(a == -1 or a == b for a, b in zip(pattern, u)))
        cylinders.append((mask, 2 - pattern.count(-1)))
    count = 0
    for side in range(1, 1 << 16):
        remainder = side
        while remainder:
            score, mask, j = max(
                ((remainder & m).bit_count() << d, m, d) for m, d in cylinders
            )
            piece = remainder & mask
            size = piece.bit_count()
            assert size > 0 and score >= remainder.bit_count()
            assert (remainder.bit_count() << j) <= 16
            # Check globalness of the free part on every further cylinder.
            for other, d in cylinders:
                if (other & mask) == other:
                    assert ((piece & other).bit_count() << (d - j)) <= size
            remainder ^= piece
            count += 1
    return count


def check_expansion():
    # q=2 and n=2. Use every pair of point masses, a basis for
    # densities on the two sides. Projection values use counting measure
    # normalized by m^2. The products below cancel this normalization.
    m = 8
    tables = list(product(range(m), repeat=2))
    projections = {}
    for u in tables:
        for subset in range(4):
            projections[u, subset] = [
                ((m * (s == u[0]) - 1) if subset & 1 else 1)
                * ((m * (t == u[1]) - 1) if subset & 2 else 1)
                for s, t in tables
            ]
        for i, v in enumerate(tables):
            assert sum(projections[u, a][i] for a in range(4)) == m*m*(u == v)
    # Apply tensor operator for each term, including averaging off subset.
    transformed = {}
    for subset in range(4):
        matrix = [[(sign(s, r) if subset & 1 else 1)
                   * (sign(t, w) if subset & 2 else 1)
                   for r, w in tables] for s, t in tables]
        for v in tables:
            transformed[v, subset] = [
                sum(a*b for a, b in zip(row, projections[v, subset])) for row in matrix
            ]
    cases = 0
    for u, v in product(tables, repeat=2):
        terms = []
        for subset in range(4):
            f, g = projections[u, subset], projections[v, subset]
            raw = sum(a*b for a, b in zip(f, transformed[v, subset]))
            # lambda = 1/2. Check the squared tensor estimate.
            assert raw**2 * 4**subset.bit_count() <= (
                m**4 * sum(a*a for a in f) * sum(b*b for b in g)
            )
            terms.append(raw)
        for valid, bit in product(range(1, 4), range(2)):
            planted = all(sign(u[i], v[i]) == (-1)**bit
                          for i in range(2) if valid & (1 << i))
            expected = m**4 * (1 << valid.bit_count()) * planted
            expansion = sum(t * (-1)**(bit * a.bit_count())
                            for a, t in enumerate(terms) if a & valid == a)
            assert expansion == expected
            cases += 1
    return cases


def check_constants():
    assert Fraction(15, 32) * (1 - Fraction(3, 256) - Fraction(1, 4)) > Fraction(1, 3)
    assert Fraction(1, 63) + Fraction(2 * 16, 2**64) < Fraction(1, 16)
    for k in range(16, 513):
        q = 4*k
        d = (1 << k) // (32*k)
        b = d + 16
        h = (q + 2) * b
        assert d + 4*h + 2 <= 1 << k
        assert 3 * (1 << k) > 32*b
        # Tests the implication if C_0 <= 2^k, not an estimate of C_0.
        assert 64 * (1 << k) * b <= 1 << (q // 2)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for q in range(1, 6):
        check_gadget(q)
    print("Balanced gadget and Gram identity passed for q=1,...,5")
    print("Slices checked across 65535 nonempty sides:", check_slices())
    print("Point-mass expansion cases:", check_expansion())
    check_constants()
    print("Scalar checks passed for k=16,...,512")
