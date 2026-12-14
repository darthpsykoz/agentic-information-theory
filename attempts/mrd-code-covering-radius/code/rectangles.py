"""Exact binary Moore parity checks. Run with Python 3.10+ and assertions on."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, prod
from random import Random

from check_four_column_deep_holes import multiply, polynomial_remainder


class Field:
    def __init__(self, degree):
        self.size = size = 1 << degree
        # Choose the first degree-m irreducible polynomial, in bit-mask order.
        self.modulus = next(
            f for f in range(size + 1, 2 * size, 2)
            if all(polynomial_remainder(f, d)
                   for d in range(2, 1 << (1 + degree // 2))))
        for generator in range(2, size):
            powers = [1]
            while True:
                term = multiply(powers[-1], generator, self.modulus)
                if term == 1:
                    break
                powers.append(term)
            if len(powers) == size - 1:
                break
        assert len(powers) == size - 1
        self.powers = powers
        self.logs = {x: i for i, x in enumerate(powers)}

    def mul(self, a, b):
        if not (a and b):
            return 0
        return self.powers[(self.logs[a] + self.logs[b]) % (self.size - 1)]

    def normalize(self, vector):
        leading = next(x for x in vector if x)
        inv = self.powers[-self.logs[leading]]
        return tuple(self.mul(x, inv) for x in vector)

    def cross(self, a, b):
        return self.normalize(tuple(self.mul(a[i], b[j]) ^ self.mul(a[j], b[i])
                                    for i, j in ((1, 2), (2, 0), (0, 1))))

    def moore(self, a):
        a2 = self.mul(a, a)
        return a, a2, self.mul(a2, a2)


def random_space(n, size):
    rng = Random(1729 + size)
    space = {0}
    while len(space) < 2**n:
        x = rng.randrange(size)
        space |= {x ^ y for y in space}
    return sorted(space - {0})


def profile(field, points, subfield):
    """Count projective syndromes on exactly j secants, then correct rank one."""
    size = field.size
    moore = {x: field.moore(x) for x in points}
    lines = [field.cross(moore[a], moore[b])
             for a, b in combinations(points, 2) if b < (a ^ b)]
    count = len(lines)
    assert count == len(set(lines)) == len(points) * (len(points) - 1) // 6
    # Stream by line so the storage is linear in the number of lines.
    incident = Counter()
    rank_one = {field.normalize(v) for v in moore.values()}
    pencil = (len(points) - 1) // 2
    for a in lines:
        others = Counter(field.cross(a, b) for b in lines if a != b)
        assert len(rank_one.intersection(others)) == 3
        for point, multiplicity in others.items():
            if point in rank_one:
                assert multiplicity + 1 == pencil
            incident[multiplicity + 1] += 1
    assert all(v % j == 0 for j, v in incident.items())
    hist = Counter({j: v // j for j, v in incident.items()})
    hist[1] = count * (size + 1) - sum(j * v for j, v in hist.items())
    total = size**2 + size + 1
    hist[0] = total - sum(hist.values())
    assert min(hist.values()) >= 0
    if subfield:
        # Independently mark the lines in the small plane. Outside it, they
        # are disjoint, contributing size - sqrt(size) points apiece.
        small = [0, *points]
        s = len(small)
        assert s * s == size
        marked = set()
        for a, b, c in lines:
            assert c in points  # normalized, nonzero last minor
            for x, y in [(1, t) for t in small] + [(0, 1)]:
                z = field.mul(a, x) ^ field.mul(b, y)
                marked.add((x, y, field.mul(z, field.powers[-field.logs[c]])))
        assert total - hist[0] == len(marked) + (size - s) * count

    # Each rank-one syndrome occurs in all planes containing its support.
    hist[pencil] -= len(points)
    hist[1] += len(points)
    lists = Counter({j: v * (size - 1) for j, v in hist.items()})
    lists[1] += 1  # zero syndrome
    assert sum(lists.values()) == size**3
    assert sum(j * v for j, v in lists.items()) == (
        1 + len(points) * (size - 1) + count * (size - 1) * (size - 2))
    assert sum(comb(j, 2) * v for j, v in lists.items()) == (
        count * (count - 1 - 3 * (pencil - 1)) // 2 * (size - 1))
    return count, lists


def check_kernel_count(r, s):
    """All possible ranks of an r-by-(r+1) syndrome over the subfield."""
    rows = prod(s**r - s**i for i in range(r))
    counts = []
    for j in range(r + 1):
        image_spaces = Fraction(prod(s**r - s**i for i in range(j)),
                                prod(s**j - s**i for i in range(j)))
        counts.append(image_spaces * prod(s**(r + 1) - s**i for i in range(j)))
    total = s**(r * (r + 1))
    assert sum(counts) == total
    assert counts[r] == rows * (s**(r + 1) - 1) // (s - 1)
    assert counts[r] / total == prod(1 - Fraction(1, s**j) for j in range(2, r + 2))


def main():
    for r in range(2, 9):
        for s in (16, 27, 64, 125, 256):
            check_kernel_count(r, s)
    # Pin the empty-list counts reported in the companion attempt.
    expected = {
        4: (14566110, 14577330),
        5: (915367101, 920313306),
        6: (57953758590, 58522451715),
        7: (3687495125757, 3733970059731),
    }
    for n, (subfield_count, seeded_count) in expected.items():
        s = 1 << n
        field = Field(2 * n)
        subspace = sorted(field.powers[::s + 1])
        for label, points in (("subfield", subspace),
                              ("seeded", random_space(n, s * s))):
            count, lists = profile(field, points, label == "subfield")
            assert lists[0] == (subfield_count if label == "subfield" else seeded_count)
            holes = Fraction(lists[0], field.size**3)
            lam = Fraction(count, field.size)
            assert holes >= 1 - lam
            print(f"n={n} {label:8} holes={lists[0]}/{field.size**3} "
                  f"excess={float(holes + lam - 1):.9f} max_list={max(+lists)}",
                  flush=True)


if __name__ == "__main__":
    main()
