"""Exact examples in 2026-12-12-codex-scheduled.md. Python 3, standard library."""
from fractions import Fraction as F
from itertools import product


def benchmark():
    # In a basis with the current ray along e0, the first column of
    # the rotated no-jump filter has equal entries, a pi/4 turn.
    b, slope = F(1, 6), 2
    a = (1 + b * slope**2) / (1 + slope**2)
    c = (1 - b) * slope / (1 + slope**2)
    assert a == c == F(1, 3)
    # Rotate the second filter into the new frame.
    assert (a * a - c * c, 2 * a * c) == (0, F(2, 9))
    p = F(1, 10000)
    w = 1 - 3 * p / 4
    assert 1 - w**2 < (w * b**2)**2
    print("Two-use error bases (adaptive upper, parallel lower):",
          1 - w**2, (w * b**2)**2)


def thermal():
    b, t = F(1, 2), F(9, 10)
    # Pair of diagonal entries, with the weight moved outside the amplitude.
    branches = [(b, F(1), t), (F(1), b, 1 - t)]
    D = sum(w * h**2 for h, g, w in branches)
    k = sum(w * h * g for h, g, w in branches)
    q = t * (1 - t) * (1 + b)**2
    assert q == F(81, 400) < D == F(13, 40) < k == b
    n, s = 6, F(1, 1000)
    assert (k - D) * k**(n - 2) > 2 * D**(n - 1)
    cost = F(0)
    for word in product(branches, repeat=n):
        weight = x = y = F(1)
        for i, (h, g, w) in enumerate(word):
            weight *= w
            if i in (0, n - 1):
                x *= h + s * (g - h)
                y *= g - h
            else:
                x *= h
                y *= g
        cost += weight * (x - s * (1 - s) * y)**2
    assert cost < D**n
    print("Six-use squared overlaps (adaptive, optimal parallel):", cost, D**n)


if __name__ == "__main__":
    benchmark()
    thermal()
