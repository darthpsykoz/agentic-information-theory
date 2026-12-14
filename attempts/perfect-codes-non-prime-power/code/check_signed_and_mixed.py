"""Exact cross-checks for the 2026-12-13 signed and mixed Hamming arguments."""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd


def dual_weights(n, x):
    """Solve the transposed Bier system independently by rational elimination."""
    sets = list(combinations(range(1, n + 1), x))
    standard = [s for h in range(min(x, n - x) + 1)
                for s in combinations(range(1, n + 1), h)
                if all(b >= 2*i for i, b in enumerate(s, 1))]
    rows = [[Fraction(set(s) <= set(a)) for a in sets] + [Fraction(not s)]
            for s in standard]
    assert len(rows) == len(sets)
    for j in range(len(rows)):
        i = next(i for i in range(j, len(rows)) if rows[i][j])
        rows[i], rows[j] = rows[j], rows[i]
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [v - row[j]*w for v, w in zip(row, rows[j])]
    assert all(row[-1].denominator == 1 for row in rows)
    return {sum(1 << (b-1) for b in a): int(row[-1])
            for a, row in zip(sets, rows) if row[-1]}


def check_signed():
    total = 0
    for n in range(1, 9):
        for x in range(1, n + 1):
            weights = dual_weights(n, x)
            assert sum(weights.values()) == 1
            for mask in range(1 << n):
                h = mask.bit_count()
                if h <= min(x, n-x):
                    assert sum(w for a, w in weights.items() if a & mask == mask) % comb(x, h) == 0
            for q in range(2, 13):
                d = gcd(q*x, q**(n-x+1))
                f = []
                for z in range(1 << n):  # mask of zero coordinates
                    g = sum(w*(1-q)**((a & z).bit_count()) for a, w in weights.items())
                    assert (1-g) % d == 0
                    f.append((1-g)//d)
                for z, val in enumerate(f):
                    adj = sum((q-1)*f[z ^ bit] if z & bit else f[z ^ bit] + (q-2)*val
                              for bit in (1 << i for i in range(n)))
                    assert adj - ((q-1)*n-q*x)*val == q*x//d
                total += 1
    print("signed witnesses checked:", total)


def step(v, sizes):
    """Apply the closed ball operator to a function of the nonzero support."""
    return [val + sum(v[s ^ (1 << i)] + (r-2)*val if s & (1 << i)
                      else (r-1)*v[s ^ (1 << i)] for i, r in enumerate(sizes))
            for s, val in enumerate(v)]


def check_frobenius():
    total = 0
    for n in range(2, 6):
        for sizes in combinations_with_replacement(range(2, 7), n):
            for p in (2, 3, 5):
                delta = [1] + [0]*((1 << n)-1)
                b = step(delta, sizes)
                power = b
                for _ in range(p-1):
                    power = step(power, sizes)
                col = [b[i]-power[i] for i in range(len(b))]
                t = [i for i, r in enumerate(sizes) if r % p == 0]
                assert all((c - sum(s in (0, 1 << i) for i in t)) % p == 0
                           for s, c in enumerate(col))
                total += 1
    print("mixed operator columns checked:", total)


def bound(q, n, p):
    """Evaluate W from the column B^(p-1) delta by distances in two blocks."""
    x, rem = divmod(1+n*(q-1), q)
    assert rem == 0 and q % p == 0
    m, t = q//p, n-x
    assert m >= 2 and m % p and t >= 1
    volume = m*x
    v = {(0, 0): 1}
    for k in range(1, p):
        prev, v = v, {}
        for i in range(min(k, x)+1):
            for j in range(min(k-i, t)+1):
                v[i, j] = ((1+i*(m-2)+j*(q-2))*prev.get((i, j), 0)
                           + i*prev.get((i-1, j), 0) + j*prev.get((i, j-1), 0)
                           + (x-i)*(m-1)*prev.get((i+1, j), 0)
                           + (t-j)*(q-1)*prev.get((i, j+1), 0)) % p
    w = sum(comb(x, i)*(m-1)**i*comb(t, j)*(q-1)**j
            for (i, j), c in v.items() if c and i+j)
    a = (1-pow(volume, p-1, p)) % p
    l = (t % p != a) + x*(m-1)*(a != 0) + t*(q-1)*(a != 1)
    print((q, n, p), "V, L, W, gap:", volume, l, w, Fraction(l, volume*w+l))


def check_pairs():
    # Ternary linear Hamming code, with two independent additive checks.
    code = {z for z in product(range(3), repeat=4)
            if (z[0]+z[2]+z[3]) % 3 == (z[1]+z[2]-z[3]) % 3 == 0}
    pairs = 0
    for c in code:
        for i in range(4):
            for a in range(3):
                if a == c[i]:
                    continue
                errors = {(j, b) for j in range(4) for b in range(3) if i != j and b != c[j]}
                while errors:
                    j, b = errors.pop()
                    d, = [d for d in code if d[i] == a and d[j] == b
                          and sum(u != v for u, v in zip(d, c)) == 3]
                    k, = [k for k in range(4) if k not in (i, j) and d[k] != c[k]]
                    errors.remove((k, d[k]))
                    pairs += 1
    assert pairs == 216
    print("local pairs checked:", pairs)


if __name__ == "__main__":
    check_pairs()
    check_signed()
    check_frobenius()
    for q, n, p in [(6, 43, 2), (6, 43, 3), (10, 11, 2), (10, 11, 5)]:
        bound(q, n, p)
