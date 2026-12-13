"""Exact checks for the scalar and overlap inequalities in the 2026-12-13 attempt."""

from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def check_scalar_inequalities():
    mixed_checks = 0
    overlap_checks = 0
    for length in range(1, 129):
        failure = Fraction(1, 2**length)
        success = 1 - failure
        for private_bits in range(1, length):
            private_failure = Fraction(1, 2**private_bits)
            at_least_one_failure = 1 - (1 - private_failure)**length
            if (private_bits, length) == (2, 3):
                mixed_power = 1 - at_least_one_failure / 2
                assert mixed_power**3 <= success**7
            else:
                exponent = 1 + private_bits - Fraction(private_bits, length)
                assert at_least_one_failure / private_failure >= exponent
            mixed_checks += 1

        for shared_bits in range(length + 1):
            ratio = 1 + (2**shared_bits - 1) * (failure / success)**2
            assert ratio**length * success**shared_bits <= 1
            overlap_checks += 1
    return mixed_checks, overlap_checks


def edge_index(vertex_count):
    return {
        pair: position
        for position, pair in enumerate(combinations(range(vertex_count), 2))
    }


def pair_masks(columns, split_alphabets):
    """Encode each all-edge event as a bit mask."""
    edges = edge_index(4)
    masks = []
    for first, second in combinations(range(3), 2):
        mask = 0
        for index, column in enumerate(columns):
            pair = tuple(sorted((column[first], column[second])))
            position = edges[pair] + (index * len(edges) if split_alphabets else 0)
            mask |= 1 << position
        masks.append(mask)
    return masks


def count_successes(masks, bit_count):
    """Inclusion-exclusion over all-edge events, with integer counts."""
    signed_unions = [(0, 1)]
    for event_mask in masks:
        signed_unions += [(union | event_mask, -sign) for union, sign in signed_unions]
    return sum(sign * (1 << (bit_count - union.bit_count())) for union, sign in signed_unions)


def check_arrays():
    alphabet_size = 4
    columns = list(permutations(range(alphabet_size), 3))
    fixed_column = (0, 1, 2)
    edges_per_alphabet = comb(alphabet_size, 2)
    word_pairs = comb(3, 2)
    mixed_checks = 0
    overlap_checks = 0
    for length in range(1, 4):
        success = Fraction(2**length - 1, 2**length)
        for other_columns in product(columns, repeat=length - 1):
            masks = pair_masks((fixed_column, *other_columns), split_alphabets=False)
            union = masks[0] | masks[1] | masks[2]
            numerator = count_successes(masks, edges_per_alphabet)
            probability = Fraction(numerator, 1 << edges_per_alphabet)
            assert probability**length <= success**union.bit_count()
            mixed_checks += 1

        fixed_masks = pair_masks((fixed_column,) * length, split_alphabets=True)
        for other_columns in product(columns, repeat=length):
            masks = pair_masks(other_columns, split_alphabets=True)
            shared_edges = sum(
                comb(len(set(fixed_column).intersection(column)), 2)
                for column in other_columns
            )
            numerator = count_successes(fixed_masks + masks, length * edges_per_alphabet)
            probability = Fraction(numerator, 1 << (length * edges_per_alphabet))
            assert probability**length <= success ** (
                2 * length * word_pairs - shared_edges
            )
            overlap_checks += 1
    return mixed_checks, overlap_checks


if __name__ == "__main__":
    mixed, overlap = check_scalar_inequalities()
    print(f"{mixed} mixed-norm and {overlap} overlap scalar comparisons passed.")
    mixed, overlap = check_arrays()
    print(f"{mixed} full graph arrays and {overlap} pairs of partitioned arrays passed.")
