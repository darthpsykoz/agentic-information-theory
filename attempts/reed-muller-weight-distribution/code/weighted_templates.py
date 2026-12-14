"""Exact finite checks for the fixed-degree weight argument. Standard library only."""

from fractions import Fraction
from itertools import product


def evaluate(variables, monomial):
    return int(variables & monomial == monomial)


def polynomials(costs, degree):
    """Truth tables as bitsets, generated in Gray code order."""
    size = 1 << len(costs)
    basis = []
    for mask in range(size):
        if sum(c for j, c in enumerate(costs) if mask >> j & 1) <= degree:
            basis.append(sum(evaluate(i, mask) << i for i in range(size)))
    table = 0
    yield table
    for i in range(1, 1 << len(basis)):
        table ^= basis[(i & -i).bit_length() - 1]
        yield table


def rank_of_translations(table, even, low_pair):
    """Orbit under flipping either of the two least significant input bits."""
    flip0 = (table & even) << 1 | (table >> 1 & even)
    flip1 = (table & low_pair) << 2 | (table >> 2 & low_pair)
    if flip0 == flip1 == table:
        return 0
    return 1 if flip0 == table or flip1 == table or flip0 == flip1 else 2


def check_threshold(d, s, ny, nz):
    """z comes first in the bit order. Test both linear and nonlinear dependence."""
    ell = d - s
    scale = 1 << (ny + nz)
    assert nz == 2
    even = ((1 << scale) - 1) // 3
    low_pair = ((1 << scale) - 1) // 5
    minima = {}
    count = 0
    for table in polynomials([s] * nz + [1] * ny, d):
        count += 1
        e = rank_of_translations(table, even, low_pair)
        x = table.bit_count()
        assert x << (ell + e) >= scale * ((1 << e) - 1)
        minima[e] = min(x, minima.get(e, scale))
    minima = {e: Fraction(x, scale) for e, x in minima.items()}
    for e in range(1, nz + 1):
        assert minima[e] == Fraction((1 << e) - 1, 1 << (ell + e))
    print(f"d={d} s={s} templates={count} minima={minima}")


def check_masks():
    # Four y,z bits, two degree-two masks on two more inputs.
    masks = list(polynomials([1, 1], 2))
    words = set()
    for a, b in product(masks, repeat=2):
        table = 0
        for i in range(64):
            y, z, u = i & 3, i >> 2 & 3, i >> 4
            shift = (a >> u & 1) + 2 * (b >> u & 1)
            table |= ((y & (z ^ shift)).bit_count() % 2) << i
        assert table.bit_count() == 24
        words.add(table)
    assert len(words) == 256
    print(f"distinct weight-24 words of RM(3,6) from masks={len(words)}")


def check_digits():
    # Confirm that truncation sees only the specified coefficient and a carry.
    count = 0
    for depth in range(5):
        for sums in product(range(5), repeat=depth + 1):
            numerator = sum(v << (depth - j) for j, v in enumerate(sums))
            for j, v in enumerate(sums):
                tail = sum(sums[h] << (depth - h) for h in range(j + 1, depth + 1))
                bit = numerator >> (depth - j) & 1
                assert bit == ((v & 1) ^ (tail >> (depth - j) & 1))
                count += 1
    print(f"digit checks={count}")


def check_cubic():
    table = [sum(evaluate(i, 7 << j) for j in range(0, 12, 3)) % 2
             for i in range(4096)]
    assert Fraction(sum(table), len(table)) == Fraction(175, 512)
    # Even a unit vector in one triple changes the function. More generally,
    # each nonzero shift on that triple gives a nonconstant difference.
    for shift in range(1, 8):
        assert {table[i] ^ table[i ^ shift] for i in range(8)} == {0, 1}
    p = Fraction(47, 256)
    assert 2 * p < Fraction(3, 8) and 2 * p * (1 - p) > Fraction(1, 4)
    print("cubic example weight=175/512, doubled bias requires weight=47/256")


if __name__ == "__main__":
    check_threshold(3, 2, 2, 2)
    check_threshold(4, 2, 3, 2)
    check_masks()
    check_digits()
    check_cubic()
