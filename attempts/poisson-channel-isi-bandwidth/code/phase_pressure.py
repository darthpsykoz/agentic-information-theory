"""Check the three-tap pressure separation using Python integers only.

Run with python3 phase_pressure.py. Each row represents the transition
(i, j) -> (j, k). Tap order is current, previous, oldest.
"""
from math import isqrt

N = 64
X = [i**3 for i in range(N + 1)]
D = N**3  # mesh denominators
S = 10**15  # fixed-point scale for both roots and matrix entries
M = 10**6  # denominator of published bounds


def lower_row(a, base):
    # All midpoint numerators have denominator 2*D.
    row = []
    for l, r in zip(X, X[1:]):
        arg = base + a * (l + r)
        row.append(isqrt(2 * S**2 * (r - l)**2 // (D * arg)))
    return row


def upper_row(a, base):
    # Integrate each linear hat against the inverse square root.
    roots = [isqrt(S**2 * (base + a*x) // D) for x in X]
    row = [0] * (N + 1)
    for k, (l, r) in enumerate(zip(roots, roots[1:])):
        den = 3 * D * (l + r)**2
        num = 2 * (X[k+1] - X[k]) * S**2
        row[k] += (num * (l + 2*r + 3) + den - 1) // den
        row[k+1] += (num * (2*l + r + 3) + den - 1) // den
    return row


def check(taps, upper, bound):
    a, b, c = taps
    coords = X if upper else [l+r for l, r in zip(X, X[1:])]
    make = upper_row if upper else lower_row
    rows = [[make(a, c*x + b*y) for y in coords] for x in coords]
    n = len(coords)
    f = [[S] * n for _ in coords]
    # Power iteration only supplies a positive test vector.
    for step in range(31):
        g = [[sum(w*v for w, v in zip(row, f[j])) for j, row in enumerate(block)]
             for block in rows]
        if step == 30:
            for i in range(n):
                for j in range(n):
                    delta = M * g[i][j] - bound * S * f[i][j]
                    if f[i][j] <= 0 or (delta >= 0 if upper else delta <= 0):
                        raise ArithmeticError((taps, upper, i, j, delta))
            print(taps, 'upper' if upper else 'lower', bound, '/', M, n*n, 'rows OK')
        else:
            norm = max(map(max, g))
            f = [[S * v // norm for v in line] for line in g]


if __name__ == '__main__':
    check((2, 5, 2), False, 532315)
    check((2, 5, 2), True, 532441)
    check((4, 4, 1), False, 533460)
    check((4, 4, 1), True, 533562)
    # (r-1)/r < log r < r-1 for r > 1.
    if not ((533460-532441)*M > 1910*533460 and
            (533562-532315)*M < 2343*532315):
        raise ArithmeticError('log bounds')
    print('1910/10^6 < limiting gap in nats < 2343/10^6')
