"""Exact finite tests for the all-p gap and the high-p block perturbation."""

from collections import Counter, defaultdict
from itertools import combinations, product
from math import comb


def starts(lengths):
    pos = 0
    result = []
    for length in lengths:
        result.append(pos)
        pos += length
    return tuple(result)


def check_compression(n):
    # At fixed insertion count every (mask, inserted bits) has equal weight.
    tests = 0
    for k in range(n + 1):
        size = n + k
        patterns = []
        for doubles in combinations(range(n), k):
            pos = starts([1 + (i in doubles) for i in range(n)])
            free = [j for j in range(size) if j not in pos]
            noise = [sum(1 << j for j in sub)
                     for r in range(k + 1) for sub in combinations(free, r)]
            patterns.append((pos, noise))
        for x in range(1 << n):
            counts = defaultdict(lambda: [0, 0])
            for pos, noise in patterns:
                # Only genuine coordinates j need counting. Earlier ones
                # have already been forced to zero when j is processed.
                later = 0
                for i in reversed(range(n)):
                    j = pos[i]
                    bit = (x >> i) & 1
                    for z in noise:
                        counts[j, later | z][bit] += 1
                    later |= bit << j
            matched = sum(min(a, b) for a, b in counts.values())
            good = sum(((x >> (i + 2)) ^ (x >> (i + 3))) & 1
                       for i in range(0, n - 3, 4))
            bound = (good * comb(n - 4, k - 2) * 2 ** (k - 1)
                     if 2 <= k <= n - 2 else 0)
            assert matched >= bound
            tests += 1
    return tests


def check_histories(k):
    # Every possible second history up to bit k. The other mask is
    # arbitrary. Test that all outward flips preserve the comparisons.
    masks = list(product((1, 2), repeat=k))
    positions = {a: starts(a + (1,)) for a in masks}
    tests = 0
    for first in masks:
        for second in masks:
            left, right = positions[first], positions[second]
            if any(u == v for u, v in zip(left[1:], right[1:])):
                continue
            # Number of independent fair-bit comparisons via components.
            labels = list(range(2 * k + 1))
            for u, v in zip(left[1:k], right[1:k]):
                a, b = labels[u], labels[v]
                assert a != b
                labels = [a if t == b else t for t in labels]
            ahead = right[1] > left[1]
            pair = (1, 2) if ahead else (2, 1)
            eligible = [i for i in range(0, k - 1, 2) if second[i:i+2] == pair]
            # Enforce all eligible matches. Subsets with fewer eligible
            # matches use the same local coordinate identities.
            for subset in range(1 << len(eligible)):
                changed = list(second)
                for b, i in enumerate(eligible):
                    if (subset >> b) & 1:
                        changed[i:i+2] = pair[::-1]
                updated = positions[tuple(changed)]
                assert updated[-1] == right[-1]
                for i in range(1, k + 1):
                    assert (updated[i] > left[i] if ahead else updated[i] < left[i])
                    if updated[i] != right[i]:
                        assert i - 1 in eligible and {right[i], updated[i]} == {
                            right[i - 1] + 1, right[i - 1] + 2}
                tests += 1
    return tests


def dot(a, b):
    return sum(value * b.get(key, 0) for key, value in a.items())


def check_projection(n, t, r):
    # Nontrivial centered local score with integer Walsh coefficients.
    # Use orthogonality under fair output to compute all second moments.
    coeff = {subset: (-1) ** subset * (subset % 5 + 1)
             for subset in range(1, 1 << r)}
    norm = sum(map(abs, coeff.values()))

    def score(pos):
        terms = Counter()
        for i in range(t, n - t - r + 1):
            for subset, value in coeff.items():
                key = sum(1 << pos[i+j] for j in range(r) if subset >> j & 1)
                terms[key] += value
        return terms

    base = score(range(n))
    var = dot(base, base)
    tests = 0
    for k in range(n + 1):
        projected = Counter()
        paired_norm = 0
        no_swap = 0
        for singles in combinations(range(n), k):
            mask = [2 - (i in singles) for i in range(n)]
            pos = starts(mask)
            first = score(pos)
            assert dot(first, first) == var
            projected.update(first)
            for i in range(t):
                j = n - t + i
                if mask[i] != mask[j]:
                    mask[i], mask[j] = mask[j], mask[i]
                    break
            else:
                no_swap += 1
            second = score(starts(mask))
            cross = dot(first, second)
            if starts(mask) != pos:
                assert abs(cross) <= k * r * r * norm ** 2
            paired_norm += 2 * (var + cross)
            tests += 1
        count = comb(n, k)
        assert 4 * dot(projected, projected) <= count * paired_norm
        assert paired_norm <= 2 * ((count + no_swap) * var + count * k * r*r * norm**2)
    return tests


if __name__ == "__main__":
    print("compression bounds:", sum(check_compression(n) for n in range(4, 8)))
    print("history comparisons:", sum(check_histories(k) for k in range(2, 10)))
    print("projection masks:", sum(check_projection(n, 2, 3) for n in range(7, 13)))
