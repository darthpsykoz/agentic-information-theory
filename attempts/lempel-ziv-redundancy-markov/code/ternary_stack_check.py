"""Exact finite checks for the ternary example in 2026-12-14-codex-scheduled.md."""

from fractions import Fraction as F
from math import comb

R = (1, 3, 5)
K = ((1, 4, 4), (2, 1, 2), (-2, 3, 3))
P = (
    (F(1, 2), F(3, 16), F(5, 16)),
    (F(1, 12), F(1, 2), F(5, 12)),
    (F(4, 5), F(3, 40), F(1, 8)),
)
STATES = range(3)
OUTPUTS = range(4)  # depth, then counts of the three successive marks


def check_matrix():
    for i in STATES:
        assert sum(P[i]) == 1 and min(P[i]) > 0
        for j in STATES:
            assert P[i][j] == F(2) ** (-K[i][j]) * R[j] / R[i]
    assert K[0][0] == 1
    a, b, c = P
    det = sum(a[i] * (b[i - 2]*c[i - 1] - b[i - 1]*c[i - 2]) for i in STATES)
    assert det == F(-3, 64)


def fixed_means(limit):
    """One string fills the root, the remaining n-1 split by next letter."""
    means = [[(F(0),) * 4] for _ in STATES]
    for n in range(1, limit + 1):
        for i, (p, q, r) in enumerate(P):
            result = [F(n), p, q, r]
            mass = F(0)
            for a in range(n):
                for b in range(n - a):
                    c = n - 1 - a - b
                    weight = comb(n-1, a)*comb(n-1-a, b)*p**a*q**b*r**c
                    mass += weight
                    for col in OUTPUTS:
                        result[col] += weight * sum(
                            means[j][count][col] for j, count in enumerate((a, b, c))
                        )
            assert mass == 1 and sum(result[1:]) == n
            means[i].append(tuple(result))
    return means


def check_derivatives(max_order=10):
    means = fixed_means(max_order + 2)
    # V_k = (-1)^k times the kth derivative of the Poisson second derivative.
    v = [[F(1)] + [sum(P[i][j]*P[j][c] for j in STATES) - P[i][c]
                   for c in STATES] for i in STATES]
    checks = 0
    for k in range(max_order + 1):
        m = k + 2
        for i in STATES:
            for col in OUTPUTS:
                direct = sum((-1)**(m-n)*comb(m, n)*means[i][n][col]
                             for n in range(m+1))
                assert (-1)**k * direct == v[i][col], (k, i, col)
                checks += 1
        v = [[v[i][c] - sum(P[i][j]**m * v[j][c] for j in STATES)
              for c in OUTPUTS] for i in STATES]
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_matrix()
    print("Ternary matrix checks passed,", check_derivatives(), "exact derivative checks passed")
