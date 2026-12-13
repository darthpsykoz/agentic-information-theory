"""Exact finite sanity checks for the dicode high-SNR and bridge arguments."""

from fractions import Fraction as F
from itertools import combinations, product


def check_geometry(n):
    """Enumerate all pairs with common endpoints and check nearest ties."""
    for x in product((-1, 1), repeat=n + 2):
        nearest = []
        for middle in product((-1, 1), repeat=n):
            y = (x[0], *middle, x[-1])
            if x == y:
                continue
            v = [b - a for a, b in zip(x, y)]
            d = tuple(b - a for a, b in zip(v, v[1:]))
            w = sum(a * a for a in d)
            pieces = sum(a == 0 and b != 0 for a, b in zip(v, v[1:]))
            turns = sum(a * b < 0 for a, b in zip(v, v[1:]))
            assert w == 8 * pieces + 16 * turns
            if w == 8:
                nearest.append(d)
        expected = sum(
            len(set(x[1:j+1])) == 1 for j in range(1, n+1)
        )
        assert sum(d[0] != 0 for d in nearest) == expected
        for d, e in combinations(nearest, 2):
            assert sum(a * b for a, b in zip(d, e)) <= 4


def age(x):
    return next((i for i, v in enumerate(reversed(x)) if v != x[-1]), len(x))


def check_projection(r, length):
    # Conditional means over every past, including the geometric tail.
    sums = {}
    for x in product((-1, 1), repeat=length):
        b = age(x) + int(age(x) == length)
        sums[x[-r:]] = sums.get(x[-r:], 0) + b
    moment = 0
    for x, total in sums.items():
        b = age(x) + int(age(x) == r)
        assert total == b * 2 ** (length - r)
        moment += b * b
    assert F(moment, 2**r) == 6 - F(4, 2**r)


def check_posterior():
    """Test exact covariance signs with rational transfer weights and fields."""
    for transfer in (((3, 1), (1, 4)), ((1, 1), (2, 2)), ((1, 3), (2, 1)),
                     ((0, 1), (1, 1)), ((1, 1), (1, 0))):
        states = list(product((0, 1), repeat=7))
        positive = transfer[0][0] * transfer[1][1] > transfer[0][1] * transfer[1][0]
        for fields in product((1, 3), repeat=7):
            weights = []
            for x in states:
                w = fields[0] ** x[0]
                for j in range(1, len(x)):
                    w *= transfer[x[j-1]][x[j]] * fields[j] ** x[j]
                weights.append(w)
            if positive:
                pairs = [(x[3]-x[2], x[4]-x[3]) for x in states]
                sign = -1
            else:
                pairs = [(2*x[2]-x[1]-x[3], 2*x[4]-x[3]-x[5]) for x in states]
                sign = 1
            a, b, ab = (
                sum(w * f(c, d) for w, (c, d) in zip(weights, pairs))
                for f in (lambda c, d: c, lambda c, d: d, lambda c, d: c*d)
            )
            assert sign * (sum(weights)*ab - a*b) > 0


if __name__ == "__main__":
    for n in range(1, 8):
        check_geometry(n)
    for r in range(1, 13):
        check_projection(r, 14)
    check_posterior()
    print("Passed: interval geometry n=1..7, run projections r=1..12, 640 posterior tests.")
