"""Exact finite checks for 2026-12-12-codex-scheduled.md. Run without -O."""

from collections import Counter
from itertools import product
from math import comb, isqrt


def check_offsets():
    for b in range(1, 513):
        mass = [comb(b, j) for j in range(b + 1)]
        assert max(mass) ** 2 * (b + 1) <= 4**b
        for h in range(1, isqrt((b - 1) // 64) + 2):
            overlap = sum(map(min, mass[h:], mass))
            assert 4 * overlap >= 2**b


def check_words():
    for n in range(1, 13):
        for x in product(range(2), repeat=n):
            changes = [0]
            for i in range(1, n):
                changes.append(changes[-1] + (x[i] != x[i - 1]))
            v = [sum(i != j for i, j in zip(x, x[h:])) for h in range(n)]
            for h in range(1, n):
                for j in range(1, n):
                    assert v[j] <= ((j + h - 1) // h) * max(v[1:h+1])
            for a in range(1, n + 1):
                windows = [x[i:i+a] for i in range(0, n-a+1, a)]
                squares = sum((2 * sum(w) - a)**2 for w in windows)
                assert squares >= len(windows) * a*a - 4 * sum(v[1:a])
                sites = a * sum(len(set(w)) == 1 for w in windows)
                for s in range(1, n // (4*a) + 1):
                    bins = Counter(j // s for j in changes)
                    assert sum(k for k in bins.values() if k >= 4*s*a) <= 2 * sites


def check_walks(n, bad, good):
    """p = bad / (good + bad). Compare joint integer weights of likelihood
    ratio increments in spatial order, evaluating ratios by direct deletion.
    For each true deletion, all candidates have the same output length.
    """
    targets = Counter({(): 2})
    for _ in range(n - 1):
        targets = Counter({prefix + (step,): weight * multiplicity
                           for prefix, weight in targets.items()
                           for step, multiplicity in
                           [(0, good + bad), (-1, good), (1, bad)]})
    laws = [Counter() for _ in range(n)]
    for x in product(range(2), repeat=n):
        traces = [x[:j] + x[j+1:] for j in range(n)]
        for y in product(range(2), repeat=n - 1):
            errors = [sum(i != j for i, j in zip(t, y)) for t in traces]
            for pos, e in enumerate(errors):
                # Exponents of good / bad as we walk away from pos.
                left = tuple(errors[j+1] - errors[j] for j in range(pos))
                right = tuple(errors[j] - errors[j+1] for j in range(pos, n-1))
                laws[pos][left + right] += good**(n-1-e) * bad**e
    assert all(law == targets for law in laws)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    check_offsets()
    check_words()
    for length in range(1, 8):
        for weights in [(1, 9), (1, 3), (4, 5)]:
            check_walks(length, *weights)
    print("PASS: offset overlap, shift chaining, squared sums, bin coverage, likelihood laws")
