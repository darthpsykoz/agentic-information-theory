"""Exact finite checks for 2026-12-13-codex-scheduled.md. Run with Python 3.10+.

These examples are outside the theorem's very small noise interval.
All noise probabilities have denominator q, with q a power of two.
"""
from functools import cache
from itertools import combinations

SCALE = 1 << 90


def log_unit(num, den):
    """Enclose SCALE * ln(num/den) for 1 <= num/den <= 2."""
    assert den <= num <= 2 * den
    a, b = num - den, num + den
    x, y = a, b
    lo = 0
    for j in range(32):
        lo += (2 * SCALE * x) // ((2 * j + 1) * y)
        x *= a * a
        y *= b * b
    # Remaining series <= 2*(1/3)^65/(65*(1-1/9)) < 1/SCALE.
    return lo, lo + 33


LN2 = log_unit(2, 1)


@cache
def surprise(num, den):
    """Bounds on -num * SCALE * ln(num/den), integers."""
    if num == 0 or num == den:
        return 0, 0
    shift = den.bit_length() - num.bit_length()
    a, b = log_unit(num << shift, den)
    return num * (shift * LN2[0] - b), num * (shift * LN2[1] - a)


def noise(values, start, stop, q):
    """Apply integer BSC matrices. Divide by q per bit afterwards."""
    out = values.copy()
    for i in range(start, stop):
        bit = 1 << i
        for x in range(len(out)):
            if not x & bit:
                a, b = out[x], out[x | bit]
                out[x], out[x | bit] = (q - 1) * a + b, a + (q - 1) * b
    return out


def check_cell(n, k, cell, q, extra):
    f = [int(x in cell) for x in range(1 << n)]
    head = noise(f, 0, k, q)
    out = noise(head, k, n, q)
    assert sum(out) == len(cell) * q**n
    # Check the squared-norm comparison behind (2), clearing denominators.
    tail = noise(f, k, n, q)
    loss = len(cell) * q**(2 * n) - sum(x*x for x in tail) * q**(2 * k)
    mixed = sum(x*x for x in head) * q**(2 * (n-k)) - sum(x*x for x in out)
    assert mixed * q**(2*k) >= loss * (q-2)**(2*k)
    # The entropy comparison, multiplied by SCALE * 2^n * q^n.
    lower = sum(surprise(x, q**n)[0] for x in out)
    h_upper = (surprise(1, q)[1] + surprise(q-1, q)[1]) * q**(n-1)
    assert lower > (k * len(cell) + extra) * h_upper


def exhaustive():
    count = 0
    for k in range(1, 5):
        for cell in combinations(range(16), 1 << (4-k)):
            # Exactly k common coordinates implies equality by independence.
            varying = sum(len({(x >> i) & 1 for x in cell}) > 1 for i in range(4))
            if varying > 4-k:
                check_cell(4, k, set(cell), 16, 0)
                count += 1
    return count


def swaps():
    count = 0
    for k in (2, 3, 4):
        base = {x << k for x in range(64)}
        for w in range(1, 1 << k):
            for distance in range(7):
                added = (((1 << distance) - 1) << k) | w
                for q in (16, 64):
                    check_cell(k+6, k, (base - {0}) | {added}, q, 2)
                    count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("Non-subcube cells:", exhaustive())
    print("Single swaps:", swaps())
