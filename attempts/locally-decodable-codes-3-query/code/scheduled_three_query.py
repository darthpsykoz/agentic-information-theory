"""Exact four-message cancellation certificate. Run with Python 3.10+."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import lcm, prod

# Mask of opposite targets, then flip numerators in disagreement-mask order.
# Denominator 100. The last component simply returns the original bit.
RULES = (
    (2, (0, 0, 92, 97, 0, 0, 0, 0)),
    (3, (0, 78, 0, 0, 0, 17, 0, 94)),
    (3, (0, 79, 0, 0, 0, 16, 0, 94)),
    (3, (0, 79, 0, 0, 0, 17, 0, 93)),
    (0, (0, 81, 81, 27, 0, 0, 0, 0)),
    (3, (0, 82, 0, 0, 0, 7, 100, 0)),
    (2, (0, 100, 0, 0, 0, 12, 77, 0)),
    (1, (19, 70, 0, 0, 0, 0, 100, 0)),
    (0, (0,) * 8),
)


def output_mean(word, p):
    mask = sum(1 << j for j in range(3) if word[j+1] != word[0])
    return word[0] * (100 - 2*p[mask])  # scaled by 100


def coefficients(opposite, p):
    """All labeled monomials, scaled by 1600^3. No permutation pooling."""
    fourier = {}
    for mask in range(16):
        value = sum(output_mean(w, p) * prod(w[j] for j in range(4) if mask >> j & 1)
                    for w in product((-1, 1), repeat=4))
        if value:
            fourier[mask] = value
    poly = defaultdict(int)
    for masks in product(fourier, repeat=3):
        coeff = prod(fourier[m] for m in masks)
        # Bit j of the subset denotes queried position j. The moment for
        # a full subset in copy l is m_7 + z * sign_l * t. Index 8 denotes t.
        factors = []
        for ell in range(4):
            subset = sum(((m >> ell) & 1) << j for j, m in enumerate(masks))
            sign = -1 if (opposite << 1) >> ell & 1 else 1
            terms = [(subset, 1)]
            if subset == 7:
                terms.append((8, sign))
            factors.append(terms)
        for choices in product(*factors):
            key = tuple(sorted(i for i, _ in choices if i))
            if key.count(8) % 2:
                poly[key] += coeff * prod(s for _, s in choices)
    return {k: v for k, v in poly.items() if v}


def solve(rows):
    """Solve the possibly overdetermined system over Q. Check every row."""
    n = len(RULES)
    a = [list(map(Fraction, row)) for row in rows]
    for i in range(n):
        pivot = next(j for j in range(i, len(a)) if a[j][i])
        a[i], a[pivot] = a[pivot], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(len(a)):
            if i != j:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    weights = [row[-1] for row in a[:n]]
    assert min(weights) > 0
    for row in rows:
        assert sum(x*y for x, y in zip(weights, row)) == row[-1]
    return weights


def direct_check(weights):
    """Cross-check on biased triples in the probability domain, without Walsh sums."""
    words = list(product((-1, 1), repeat=3))
    for base, t in [((1,)*8, 1), ((4, 9, 6, 3, 8, 2, 5, 7), 2)]:
        # Denominator sum(base) in each copy. Both signs have the same total.
        totals = [0]*8
        for (opp, p), weight in zip(RULES, weights):
            values = [0]*8
            for indices in product(range(8), repeat=4):
                mass = 0
                for z in (-1, 1):
                    labels = [z] + [-z if opp >> j & 1 else z for j in range(3)]
                    mass += z * prod(base[i] + label*t*prod(words[i])
                                     for label, i in zip(labels, indices))
                means = [output_mean(w, p) for w in zip(*(words[i] for i in indices))]
                for mask in range(8):
                    values[mask] += mass*prod(v for j, v in enumerate(means) if mask >> j & 1)
            totals = [x + weight*y for x, y in zip(totals, values)]
        assert totals == [0]*8


def main():
    for _, p in RULES[:-1]:
        assert min(p) >= 0 and max(p) <= 100 and sum(p) == 189
        assert p[3] + p[5] + p[6] - 3*p[0] >= 16
        assert 8*p[0] <= 189 - 32
    polys = [coefficients(*r) for r in RULES]
    assert polys[-1] == {(8,): 1600**3}
    keys = sorted(set().union(*polys))
    rows = [[1]*len(RULES) + [1]] + [[p.get(k, 0) for p in polys] + [0] for k in keys]
    weights = solve(rows)
    assert len(keys) == 16
    direct_check(weights)
    den = lcm(*(w.denominator for w in weights))
    print(len(keys), "monomials, common denominator", den)
    print("numerators", [int(w*den) for w in weights])
    print("exact cancellation and component budgets verified")


if __name__ == "__main__":
    main()
