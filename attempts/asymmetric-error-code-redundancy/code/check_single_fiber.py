#!/usr/bin/env python3
"""Check the local obstruction and cyclic examples using exact integers."""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import isqrt


def collisions(labels, modulus):
    short_sums = defaultdict(list)
    short_sums[0].append(0)
    for i, label in enumerate(labels):
        short_sums[label].append(1 << i)
    for i, j in combinations(range(len(labels)), 2):
        short_sums[(labels[i] + labels[j]) % modulus].append((1 << i) | (1 << j))
    return sorted({
        tuple(sorted((a & ~b, b & ~a)))
        for bucket in short_sums.values()
        for a, b in combinations(bucket, 2)
    })


def syndrome_buckets(labels, modulus):
    buckets = defaultdict(list)
    for word in range(1 << len(labels)):
        syndrome = sum(label for i, label in enumerate(labels) if word >> i & 1) % modulus
        buckets[syndrome].append(word)
    return buckets


def is_valid(words):
    return all(
        max((a & ~b).bit_count(), (b & ~a).bit_count()) >= 3
        for a, b in combinations(words, 2)
    )


def check_small_groups():
    tuples = valid_classes = 0
    for modulus in range(1, 10):
        for length in range(1, 7):
            for labels in combinations_with_replacement(range(modulus), length):
                tuples += 1
                relations = collisions(labels, modulus)
                deleted = 0
                numerator = 1
                for a, b in relations:
                    support = a | b
                    if not (deleted & support):
                        deleted |= support
                        numerator *= (1 << support.bit_count()) - 2

                remaining = tuple(label for i, label in enumerate(labels) if not (deleted >> i & 1))
                assert not collisions(remaining, modulus)
                peak_count = max(map(len, syndrome_buckets(remaining, modulus).values()))
                for words in syndrome_buckets(labels, modulus).values():
                    valid = is_valid(words)
                    avoids_collisions = all(
                        (word & (a | b)) not in (a, b)
                        for word in words
                        for a, b in relations
                    )
                    assert valid == avoids_collisions
                    if valid:
                        valid_classes += 1
                        # Multiplying both densities by 2**length gives this count bound.
                        assert len(words) <= numerator * peak_count
    print(f"Checked {tuples:,} label tuples and {valid_classes:,} valid nonempty classes.")


def cyclic_labels(prime, length):
    primitive = next(
        g for g in range(2, prime)
        if len({pow(g, i, prime) for i in range(prime - 1)}) == prime - 1
    )
    squares = {i * i % prime for i in range(prime)}
    inputs = [i for i in range(prime) if (i * i - 4 * primitive) % prime not in squares]
    assert len(inputs) == (prime + 1) // 2 and 0 in inputs
    d, e = [i for i in inputs if 0 < i < prime - i][:2]
    half = pow(2, -1, prime)
    x, y = (d + e) * half, (d - e) * half

    even_modulus = 2 * (prime - 1)
    inverse = pow(prime, -1, even_modulus)

    def crt(a, b):
        b %= prime
        return b + prime * ((a - b) * inverse % even_modulus)

    old = [crt(2 * i, pow(primitive, i, prime) - 1) for i in range(1, length - 3)]
    new = [crt(1, b) for b in (-1 + x, -1 - x, -1 + y, -1 - y)]
    return tuple(new + old), prime * even_modulus


def check_cyclic_examples():
    examples = 0
    for prime in range(13, 110, 4):
        if any(prime % divisor == 0 for divisor in range(2, isqrt(prime) + 1)):
            continue
        for length in (4, (prime + 3) // 2, prime + 2):
            examples += 1
            labels, modulus = cyclic_labels(prime, length)
            assert len(labels) == length
            assert collisions(labels, modulus) == [(0b0011, 0b1100)]
            assert all(label % 2 == (i < 4) for i, label in enumerate(labels))

            counts = [1] + [0] * (modulus - 1)
            for label in labels:
                counts = [
                    count + counts[(s - label) % modulus]
                    for s, count in enumerate(counts)
                ]
            assert sum(counts[1::2]) == 1 << (length - 1)
            assert max(counts[1::2]) * (modulus // 2) >= 1 << (length - 1)
            if length <= 15:
                buckets = syndrome_buckets(labels, modulus)
                assert counts == [len(buckets.get(s, ())) for s in range(modulus)]
                assert all(is_valid(words) for s, words in buckets.items() if s % 2)
                collision_syndrome = (labels[0] + labels[1]) % modulus
                assert not is_valid(buckets[collision_syndrome])
    print(f"Checked {examples} cyclic constructions, up through length 111.")


if __name__ == "__main__":
    check_small_groups()
    check_cyclic_examples()
