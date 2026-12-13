"""Finite checks for the bounds at a fixed large atom. Run with Python 3."""

from collections import Counter
from fractions import Fraction
from itertools import product

from scheduled_ratios import entropy, large_sum, ratio


def reflect(counts):
    return Counter({-i: w for i, w in counts.items()})


def convolve(left, right):
    out = Counter()
    for i, a in left.items():
        for j, b in right.items():
            out[i + j] += a * b
    return out


def check(tail, inverse_q):
    total = sum(tail.values())
    law = tail + Counter({0: (inverse_q - 1) * total})
    sums = convolve(law, law)
    diffs = convolve(law, reflect(law))
    residual = tail - reflect(tail)
    asym_sums = convolve(residual, residual)
    asym_diffs = convolve(residual, reflect(residual))
    for i in sums.keys() | diffs.keys() | asym_sums.keys() | asym_diffs.keys():
        assert sums[i] + sums[-i] - 2 * diffs[i] == (
            asym_sums[i] + asym_sums[-i] - 2 * asym_diffs[i]
        )

    # The proof needs only a ceiling for the residual ratio and C >= 32/31.
    local_c = Fraction(32, 31)
    if len(residual) > 1:
        low_x, high_x = entropy(residual.values())
        _, high_plus = entropy(asym_sums.values())
        low_minus, _ = entropy(asym_diffs.values())
        assert low_minus > high_x
        local_c = max(local_c, Fraction(high_plus - low_x, low_minus - high_x))
    bound = 1 / (1 - (1 - 1 / local_c) / inverse_q)
    low_x, high_x = entropy(law.values())
    _, high_plus = entropy(sums.values())
    low_minus, _ = entropy(diffs.values())
    assert low_minus > high_x
    assert Fraction(high_plus - low_x, low_minus - high_x) < bound


if __name__ == "__main__":
    witness = large_sum()
    assert 31 * ratio(witness)[0] > 32 * 10**9
    tails = [
        Counter({i: w for i, w in zip((-2, -1, 1, 2), weights) if w})
        for weights in product(range(3), repeat=4) if any(weights)
    ]
    tails.append(Counter({i + 1: w for i, w in enumerate(witness) if w}))
    for inverse_q in (1000, 2000, 5000):
        for tail in tails:
            check(tail, inverse_q)
    print(f"Checked the convolution identity and ratio bound for {3 * len(tails)} laws.")
