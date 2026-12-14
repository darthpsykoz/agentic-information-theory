"""Exact checks for the alternating-cell construction and its constants."""

from collections import Counter
from fractions import Fraction
from itertools import product


def make_block(length, extra, phases):
    cells = [
        tuple((phase + i) % 2 for i in range(length + extension))
        for phase, extension in zip(phases, (0,) * (len(phases) - 1) + (extra,))
    ]
    data = list(cells[0])
    for cell in cells[1:]:
        data.extend((0,) + cell[1:] if data[-1] == cell[0] == 1 else cell)
    word = (0, 0, 0, 0, 1, 0) + tuple(data) + (0, 1)
    # Each guard or marker position has a separate independent fair raw sign.
    raw = (None,) * 6 + sum(cells, ()) + (None,) * 2
    return word, raw


def check_blocks():
    block_cases = boundary_cases = pair_cases = 0
    for cells, length in product(range(1, 5), range(4, 9)):
        blocks = [
            make_block(length, extra, phases)
            for extra in range(length + 1)
            for phases in product((0, 1), repeat=cells)
        ]
        defect_count = 0
        raw_moments = Counter()
        for word, raw in blocks:
            assert word[:6] == (0, 0, 0, 0, 1, 0)
            assert word[-2:] == (0, 1)
            assert all(pair != (1, 1) for pair in zip(word, word[1:]))
            assert [i for i in range(len(word)) if word[i:i + 4] == (0,) * 4] == [0]
            defect_count += sum(pair == (0, 0) for pair in zip(word, word[1:]))
            for lag in range(1, 2 * length + 1):
                raw_moments[lag] += sum(
                    (-1) ** (left + right)
                    for left, right in zip(raw, raw[lag:])
                    if left is not None and right is not None
                )
            block_cases += 1

        assert Fraction(defect_count, len(blocks)) == Fraction(cells + 7, 2)
        for lag in range(1, 2 * length + 1):
            shared = Fraction(
                sum(max(0, length + extra - lag) for extra in range(length + 1)),
                length + 1,
            )
            shared += (cells - 1) * max(0, length - lag)
            # Cross-block raw pairs have conditional mean zero. Length bias
            # divides both sides by the same expected block length.
            assert Fraction(raw_moments[lag], len(blocks)) == (-1) ** lag * shared
            pair_cases += 1

        # The preceding 1 and the following 1 isolate each marker. Check all
        # pairs of realizable block suffixes and prefixes at the clean join.
        suffixes = {word[-4:] for word, _ in blocks}
        prefixes = {word[:5] for word, _ in blocks}
        for suffix, prefix in product(suffixes, prefixes):
            joined = suffix + prefix
            assert all(pair != (1, 1) for pair in zip(joined, joined[1:]))
            locations = [i for i in range(len(joined)) if joined[i:i + 4] == (0,) * 4]
            assert locations == [len(suffix)]
            boundary_cases += 1
    return block_cases, boundary_cases, pair_cases


def uniform_sum_counts(length, draws):
    counts = [1]
    for _ in range(draws):
        next_counts = []
        subtotal = 0
        for i in range(len(counts) + length):
            if i < len(counts):
                subtotal += counts[i]
            if i - length - 1 >= 0:
                subtotal -= counts[i - length - 1]
            next_counts.append(subtotal)
        counts = next_counts
    assert sum(counts) == (length + 1) ** draws
    return counts


def check_renewal():
    cases = 0
    for cells, length in product((1, 2, 5, 32), (4, 5, 8, 16, 31)):
        draws = 16 * (cells + 10)
        maximum = (cells + 1) * length + 8
        center = (draws * length + maximum) // 2
        counts = uniform_sum_counts(length, draws)
        # Conservative version of the counting lower bound in the proof.
        numerator_scale = 2 * length * (16 * draws) ** (draws - 1)
        denominator = (length + 1) ** draws
        for age, residual in product(range(length // 2 + 1), range(1, maximum + 1)):
            target = center - age - residual
            assert draws * length <= 4 * target <= 3 * draws * length
            assert numerator_scale * counts[target] >= denominator
            cases += 1
    return cases


def check_constants():
    z = Fraction(1, 3)
    terms = 6
    log2_upper = (
        2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
        + 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z ** 2))
    )
    assert log2_upper < Fraction(694, 1000)
    bias_cost = Fraction(39, 65) ** 2 / 2
    assert bias_cost + log2_upper - Fraction(1, 2) + Fraction(1, 65) < Fraction(390, 1000)
    assert bias_cost + Fraction(1, 6) + Fraction(1, 65) < Fraction(363, 1000)
    short_bec = sum(Fraction(1, (2 * j) ** 2 * (2 * j - 1)) for j in range(1, 9))
    assert short_bec > Fraction(278, 1000)
    assert (short_bec / 2) ** 2 > (Fraction(400, 1000) * Fraction(2, 3)) ** 3
    assert (Fraction(1, 4) / 2) ** 2 == (Fraction(3, 8) * Fraction(2, 3)) ** 3


if __name__ == "__main__":
    blocks, boundaries, pairs = check_blocks()
    renewals = check_renewal()
    check_constants()
    print(f"{blocks} blocks, {boundaries} boundary cases, {pairs} pair moments")
    print(f"{renewals} renewal cases and 6 rational constant checks")
