"""Independent exact tests for the Fourier argument. Run with python3 -B."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def span(basis):
    points = {0}
    for v in basis:
        points |= {x ^ v for x in points}
    return points


def square_example():
    # Byrne--Ravagnani, UCD copy Example 38, row-major, first entry high.
    code = span([0x8124, 0x431C, 0x27A9, 0x1E57])
    assert len(code) == 16
    ranks = [len(span((a >> j) & 15 for j in (0, 4, 8, 12))).bit_length() - 1
             for a in range(65536)]
    assert all(ranks[c] == 4 for c in code if c)
    hist = Counter(min(ranks[a ^ c] for c in code) for a in range(65536))
    assert hist == {0: 16, 1: 16 * 225, 2: 61920}
    print("square distances", sorted(hist.items()))


def times_x(x):
    return (x << 1) ^ (0b1000011 if x & 32 else 0)


def switched_code():
    # Verify x generates GF(64)* in this polynomial representation.
    powers = [1]
    for _ in range(62):
        powers.append(times_x(powers[-1]))
    assert times_x(powers[-1]) == 1 and set(powers) == set(range(1, 64))
    # For a cube c use c z^4, otherwise c z, restricted to <1,x,x^2,x^3>.
    matrices = [(0, 0, 0, 0)] + [
        tuple(powers[(i + (4 if i % 3 == 0 else 1) * j) % 63] for j in range(4))
        for i in range(63)]
    assert all(len(span(a ^ b for a, b in zip(u, v))) == 16
               for u, v in combinations(matrices, 2))
    assert any(tuple(a ^ b for a, b in zip(u, v)) not in matrices
               for u, v in combinations(matrices, 2))
    return matrices


def walsh(counts):
    values = counts.copy()
    step = 1
    while step < len(values):
        for base in range(0, len(values), 2 * step):
            for i in range(base, base + step):
                a, b = values[i], values[i + step]
                values[i], values[i + step] = a + b, a - b
        step *= 2
    return values


def check_fourier(code):
    # PB is encoded by the two rows of four bits each.
    rows = [[sum(((p & a).bit_count() % 2) << i for i, a in enumerate(B))
             for B in code] for p in range(64)]
    injective = [x for x in range(256) if 0 < x >> 4 != x % 16 > 0]
    assert len(injective) == 210
    energy = [0] * 256
    collisions = Counter()
    for p, h in product(range(64), repeat=2):
        counts = [0] * 256
        for x, y in zip(rows[p], rows[h]):
            counts[x + 16 * y] += 1
        bias = walsh(counts)
        pairs = sum(v * v for v in counts)
        assert sum(b * b for b in bias) == 256 * pairs
        if p and h and p != h:
            assert pairs * 16 <= 64**2
            assert sum(bias[i]**2 for i in injective) == 256 * pairs - 64**2
            collisions[F(pairs, 64**2)] += 1
        elif p or h:
            assert not any(bias[i] for i in injective)
        for i in injective:
            energy[i] += bias[i]**2
    assert all(energy[i] == 64**3 for i in injective)
    print("projected collision probabilities", sorted(collisions.items()))


def check_graphs(code):
    # Sample every ordered complementary pair U,V and graph isomorphism
    # U -> V once. Compare conditional hit probability with the Fourier bound.
    evaluated = [[0] * len(code) for _ in range(16)]
    for x in range(1, 16):
        j = x.bit_length() - 1
        evaluated[x] = [b ^ B[j] for b, B in zip(evaluated[x ^ (1 << j)], code)]
    pairs = {(u, v): [a * 64 + b for a, b in zip(evaluated[u], evaluated[v])]
             for u in range(1, 16) for v in range(1, 16) if u != v}
    planes = [(u, v) for u, v in pairs if u < v < u ^ v]
    hits = tests = 0
    for u, v in planes:
        for a, b in pairs:
            if len(span([u, v, a, b])) != 16:
                continue
            target = set(pairs[u ^ a, v ^ b])
            hits += sum((c ^ d) in target for c in pairs[u, v] for d in pairs[a, b])
            tests += 64**2
    assert tests == 35 * 16 * 6 * 64**2
    # Use actual injection probability (n=4 lies outside the asymptotic range).
    direct = F(15 * 14 * 12 * 8, 16**4)
    observed = F(hits, tests)
    assert abs(observed - F(1, 64)) * direct <= F(1, 4)
    print("graph tests", tests, "conditional probability", observed)


def check_constants():
    # Rational upper bound on exp(x) by a geometric tail starting at term 10.
    def exp_upper(x):
        terms = [F(1)]
        for i in range(1, 11):
            terms.append(terms[-1] * x / i)
        return sum(terms[:-1]) + terms[-1] / (1 - x / 11)
    assert exp_upper(F(9, 8)) < F(16, 5)
    assert exp_upper(F(3, 8)) < F(3, 2)
    bound = 3 * F(4, 5)**12 + (3 * 12 + 128 * 12**2) * F(3, 8)**12
    assert bound < 1 and F(13, 12)**2 * F(3, 8) < 1
    print("relative error majorant at R=12", bound)
    q, n, t = 2, 4096, 64
    m = t * (n - t)
    lam = prod(F(1 - F(1, q**(n - i)), 1 - F(1, q**(t - i))) for i in range(t))
    assert 3 < lam < F(7, 2) < F(n // (2 * t), 8)
    assert n // (2 * t**2) == 0
    print("binary window", (n, m, t - 1), "3 < lambda < 7/2")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    square_example()
    matrices = switched_code()
    check_fourier(matrices)
    check_graphs(matrices)
    check_constants()
