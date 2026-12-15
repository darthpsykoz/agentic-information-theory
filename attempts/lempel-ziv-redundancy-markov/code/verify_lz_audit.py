"""Finite exact checks for the LZ78 audit. Run with python3 -B and assertions."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import comb, prod

R = (1, 3, 5, 7)
K = ((1, 7, 7, 4), (-1, 6, 6, 3), (-1, 1, 3, 3), (-1, 2, 1, 2))
I = range(4)
P = tuple(tuple(Q(2)**(-K[i][j])*R[j]/R[i] for j in I) for i in I)


def determinant():
    return sum((-1)**sum(p[i] > p[j] for j in I for i in range(j))
               * prod(P[i][p[i]] for i in I) for p in permutations(I))


def fixed_means(start, limit):
    """Grow whole tries by their frontier probabilities. No count splitting."""
    def frontier(tree, prefix, mass):
        if prefix not in tree:
            yield prefix, mass
            return
        for nxt in I:
            yield from frontier(tree, prefix+(nxt,), mass*P[prefix[-1]][nxt])

    law = {frozenset(): Q(1)}
    result = [[Q(0)]*5]
    for size in range(1, limit+1):
        updated = defaultdict(Q)
        for tree, prob in law.items():
            for word, mass in frontier(tree, (start,), prob):
                updated[tree | {word}] += mass
        law = updated
        assert sum(law.values()) == 1
        # Each node's expected next mark is the row at its final symbol.
        means = [Q(0)]*5
        for tree, prob in law.items():
            assert len(tree) == size
            for word in tree:
                for k, value in enumerate((len(word),)+P[word[-1]]):
                    means[k] += prob*value
        assert sum(means[1:]) == size
        result.append(means)
    return result


def check_derivatives(limit):
    means = [fixed_means(i, limit) for i in I]
    v = [[Q(1)] + [sum(P[i][j]*P[j][k] for j in I)-P[i][k] for k in I]
         for i in I]
    checks = 0
    for m in range(2, limit+1):
        for i in I:
            for k in range(5):
                assert sum((-1)**j*comb(m, j)*means[i][j][k]
                           for j in range(m+1)) == v[i][k]
                checks += 1
        v = [[v[i][k]-sum(P[i][j]**m*v[j][k] for j in I)
              for k in range(5)] for i in I]
    return checks


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert all(sum(row) == 1 and min(row) > 0 for row in P)
    assert K[0][0] == 1 and determinant() == Q(-13, 1024)
    assert len(set(R)) == 4 and all(r > 0 and r % 2 for r in R)
    print("Four states, determinant", determinant(), "derivative checks", check_derivatives(6))
