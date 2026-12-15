"""Certificate for overlapping adaptive OR tests. Run without -O, Python 3.10+.

A state is a tuple of bit masks for minimal known-positive sets.
An action (s, j) pools mask s with j additional fresh items.
Intervals are in units of 1/100000 and the last parameter is in thousandths.
Only the guess of a potential uses floating point. All checks use integers.
"""
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import factorial

from verify_group_audit import Box, LN2, S, log2, point

if not __debug__:
    raise RuntimeError("assertions required")

POLICIES = [
    (6800, 7619, 8, {
        (): (0, 9),
        (3,): (1, 0),
        (7,): (1, 3),
        (15,): (1, 5),
        (31,): (3, 2),
        (63,): (3, 3),
        (511,): (15, 0),
        (9, 14): (7, 5),
        (17, 30): (7, 4),
        (65, 126): (62, 1),
        (19, 28): (7, 4),
        (35, 60): (7, 3),
        (67, 124): (7, 2),
        (97, 126): (34, 0),
        (263, 504): (27, 0),
        (99, 124): (31, 2),
        (391, 504): (129, 0),
        (125, 126): (13, 0),
        (18, 35, 60): (16, 0),
        (5, 25, 30): (4, 0),
        (65, 385, 510): (30, 0),
        (9, 78, 112): (64, 0),
        (66, 387, 508): (140, 0),
        (3, 28): (1, 0),
        (3, 60): (1, 0),
        (3, 250, 252): (1, 0),
        (11, 76, 112): (3, 0),
        (67, 386, 508): (140, 0),
        (71, 388, 504): (4, 0),
        (11, 396, 496): (144, 0),
        (7, 57, 62): (1, 0),
        (35, 316, 448): (32, 0),
        (79, 392, 496): (112, 0),
        (71, 390, 504): (384, 0),
        (51, 451, 508): (28, 0),
        (3, 36, 56): (1, 0),
        (9, 14, 240): (48, 0),
        (3, 76, 112): (1, 0),
        (3, 140, 240): (1, 0),
    }),
    (7619, 8965, 8, {
        (): (0, 8),
        (3,): (1, 0),
        (7,): (1, 3),
        (15,): (1, 4),
        (31,): (3, 1),
        (255,): (7, 1),
        (5, 6): (3, 6),
        (9, 14): (3, 5),
        (17, 30): (3, 4),
        (19, 28): (3, 3),
        (35, 60): (7, 1),
        (25, 30): (8, 0),
        (49, 62): (16, 0),
        (135, 248): (56, 1),
        (57, 62): (9, 1),
        (449, 510): (67, 0),
        (3, 18, 28): (16, 0),
        (129, 257, 510): (134, 0),
        (7, 36, 56): (3, 0),
        (5, 38, 56): (32, 0),
        (130, 259, 508): (132, 0),
        (5, 25, 30): (4, 0),
        (9, 49, 62): (8, 0),
        (132, 263, 504): (128, 0),
        (3, 28): (1, 0),
        (5, 118, 120): (1, 0),
        (11, 76, 112): (3, 0),
        (7, 196, 248): (72, 0),
        (97, 385, 510): (38, 0),
        (23, 100, 120): (3, 0),
        (67, 114, 124): (60, 0),
        (7, 102, 120): (24, 0),
        (289, 449, 510): (193, 0),
        (23, 472, 480): (3, 0),
        (3, 20, 24): (1, 0),
        (3, 36, 56): (1, 0),
        (3, 76, 112): (1, 0),
        (3, 100, 120): (1, 0),
        (3, 228, 248): (1, 0),
    }),
    (8965, 10239, 8, {
        (): (0, 7),
        (3,): (1, 0),
        (7,): (1, 2),
        (15,): (1, 3),
        (127,): (7, 0),
        (17, 30): (1, 4),
        (19, 28): (3, 2),
        (71, 120): (3, 2),
        (3, 12): (1, 0),
        (15, 264, 496): (256, 0),
        (3, 28): (1, 0),
        (7, 100, 120): (4, 0),
        (23, 408, 480): (24, 0),
        (3, 68, 120): (1, 0),
        (15, 272, 480): (3, 0),
    }),
    (10239, 11516, 8, {
        (): (0, 6),
        (3,): (1, 0),
        (7,): (1, 2),
        (15,): (1, 3),
        (31,): (1, 4),
        (63,): (3, 1),
        (9, 14): (1, 4),
        (19, 28): (1, 4),
        (35, 60): (5, 2),
        (67, 124): (3, 0),
        (25, 30): (8, 0),
        (97, 126): (7, 2),
        (71, 120): (11, 0),
        (271, 496): (19, 0),
        (7, 132, 248): (128, 0),
        (3, 12): (1, 0),
        (5, 25, 30): (4, 0),
        (9, 78, 112): (64, 0),
        (3, 28): (1, 0),
        (3, 60): (1, 0),
        (3, 124): (1, 0),
        (11, 268, 496): (3, 0),
        (7, 100, 120): (4, 0),
        (73, 142, 240): (8, 0),
        (23, 100, 120): (3, 0),
        (35, 316, 448): (32, 0),
        (79, 392, 496): (112, 0),
        (76, 399, 496): (384, 0),
        (3, 36, 56): (1, 0),
        (3, 140, 240): (1, 0),
        (3, 268, 496): (1, 0),
        (3, 100, 120): (1, 0),
    }),
    (11516, 11879, 8, {
        (): (0, 6),
        (3,): (1, 0),
        (7,): (1, 2),
        (15,): (1, 3),
        (63,): (3, 1),
        (9, 14): (1, 3),
        (17, 30): (14, 1),
        (19, 28): (1, 3),
        (35, 60): (5, 2),
        (25, 30): (8, 0),
        (97, 126): (3, 2),
        (71, 120): (3, 1),
        (29, 30): (1, 4),
        (7, 68, 120): (3, 0),
        (9, 78, 112): (64, 0),
        (5, 54, 56): (1, 0),
        (3, 28): (1, 0),
        (3, 58, 60): (1, 0),
        (11, 140, 240): (3, 0),
        (73, 142, 240): (8, 0),
        (71, 388, 504): (4, 0),
        (7, 56): (1, 2),
        (13, 142, 240): (48, 0),
        (15, 270, 496): (272, 0),
        (3, 36, 56): (1, 0),
        (3, 68, 120): (1, 0),
        (3, 140, 240): (1, 0),
        (3, 100, 120): (1, 0),
        (3, 28, 224): (1, 0),
        (7, 152, 224): (24, 0),
    }),
    (11879, 12500, 8, {
        (): (0, 5),
        (3,): (1, 0),
        (7,): (1, 2),
        (15,): (1, 3),
        (31,): (1, 3),
        (9, 14): (1, 3),
        (17, 30): (14, 1),
        (19, 28): (1, 3),
        (35, 60): (5, 2),
        (25, 30): (8, 0),
        (71, 120): (3, 1),
        (135, 248): (25, 0),
        (29, 30): (1, 4),
        (7, 68, 120): (3, 0),
        (3, 12): (1, 0),
        (9, 78, 112): (64, 0),
        (5, 54, 56): (1, 0),
        (3, 28): (4, 2),
        (3, 58, 60): (1, 0),
        (11, 140, 240): (3, 0),
        (73, 142, 240): (8, 0),
        (39, 196, 248): (4, 0),
        (7, 56): (1, 2),
        (13, 142, 240): (48, 0),
        (15, 270, 496): (272, 0),
        (3, 36, 56): (1, 0),
        (3, 68, 120): (1, 0),
        (3, 76, 112): (1, 0),
        (3, 140, 240): (1, 0),
        (3, 100, 120): (1, 0),
        (3, 28, 224): (1, 0),
        (7, 152, 224): (24, 0),
    }),
    (12500, 13200, 8, {
        (): (0, 5),
        (3,): (1, 0),
        (7,): (1, 2),
        (31,): (3, 0),
        (19, 28): (3, 1),
        (3, 18, 28): (16, 0),
        (7, 38, 56): (2, 0),
    }),
    (13200, 15093, 20, {
        (): (0, 5),
        (3,): (1, 0),
        (7,): (1, 1),
        (15,): (1, 2),
        (31,): (1, 3),
        (5, 6): (1, 3),
        (9, 14): (6, 1),
        (17, 30): (1, 2),
        (19, 28): (1, 3),
        (35, 60): (4, 3),
        (13, 14): (4, 0),
        (135, 248): (9, 1),
        (3, 34, 60): (32, 0),
        (7, 68, 120): (3, 0),
        (5, 38, 56): (32, 0),
        (3, 26, 28): (1, 0),
        (9, 78, 112): (64, 0),
        (17, 158, 224): (128, 0),
        (11, 140, 240): (48, 0),
        (19, 284, 480): (96, 0),
        (137, 270, 496): (8, 0),
        (3, 20, 24): (1, 0),
        (3, 36, 56): (1, 0),
        (3, 68, 120): (1, 0),
        (3, 76, 112): (1, 0),
        (3, 140, 240): (1, 0),
    }),
    (15093, 18124, 20, {
        (): (0, 4),
        (3,): (1, 0),
        (7,): (1, 1),
        (15,): (1, 2),
        (5, 6): (1, 2),
        (9, 14): (2, 2),
        (35, 60): (12, 0),
        (3, 18, 28): (16, 0),
        (5, 38, 56): (32, 0),
        (3, 28): (1, 0),
        (3, 20, 24): (1, 0),
    }),
    (18124, 20727, 20, {
        (): (0, 3),
        (3,): (1, 0),
        (7,): (1, 1),
        (5, 6): (1, 2),
        (9, 14): (2, 2),
        (3, 18, 28): (16, 0),
        (5, 38, 56): (32, 0),
        (3, 20, 24): (1, 0),
    }),
    (20727, 21800, 20, {
        (): (0, 3),
        (3,): (1, 0),
        (7,): (1, 1),
        (5, 6): (1, 1),
        (9, 14): (2, 1),
        (3, 10, 12): (1, 0),
        (5, 22, 24): (1, 0),
    }),
]


def canonical(clauses):
    """Order coordinates by their membership vectors under each clause order."""
    def renumber(order):
        n = max(order, default=0).bit_length()
        cols = sorted(sum(((c >> i) & 1) << j for j, c in enumerate(order))
                      for i in range(n))
        cols = [col for col in cols if col]
        return tuple(sorted(sum(((col >> j) & 1) << i for i, col in enumerate(cols))
                            for j in range(len(order))))

    return min(renumber(order) for order in permutations(clauses))


def reduce_state(clauses, zeros):
    left = {c & ~zeros for c in clauses}
    assert 0 not in left
    forced = sum(c for c in left if c.bit_count() == 1)
    minimal = [c for c in left if not c & forced
               and not any(d != c and d & c == d for d in left)]
    return canonical(minimal), forced.bit_count()


def transitions(policy):
    index = {s: i for i, s in enumerate(policy)}
    assert index[()] == 0
    rows = []
    for state, (mask, fresh) in policy.items():
        k = max(state, default=0).bit_length()
        assert all(any((c >> i) & 1 for c in state) for i in range(k))
        assert 0 <= mask < 1 << k and 0 <= fresh <= 9-k
        assert reduce_state(state, 0) == (state, 0)
        query = mask | (((1 << fresh)-1) << k)
        assert query
        n = k+fresh
        counts = [[0]*(n+1) for _ in range(2)]
        for x in range(1 << n):
            if all(x & c for c in state):
                counts[bool(x & query)][x.bit_count()] += 1
        row = []
        for yes, histogram in enumerate(counts):
            assert sum(histogram) > 0
            nxt, d = (reduce_state(state+(query,), 0) if yes
                      else reduce_state(state, query))
            row.append((index[nxt], d, tuple(histogram)))
        rows.append(row)
    return rows


def guess(rows, a, price):
    """Solve h_i + gain = E[1 - price*d + h_next], h_0 = 0."""
    p = a / 100000
    m = len(rows)
    matrix = []
    for i, row in enumerate(rows):
        def weight(h):
            return sum(v*p**j*(1-p)**(len(h)-1-j) for j, v in enumerate(h))

        w = [weight(h) for _, _, h in row]
        r = [0.0]*m + [1.0]
        r[i] = 1.0
        for mass, (j, d, _) in zip(w, row):
            r[j] -= mass/sum(w)
            r[-1] -= mass/sum(w)*d*(price/S)
        r[0] = 1.0  # gain in place of h_0
        matrix.append(r)
    for i in range(m):
        j = max(range(i, m), key=lambda k: abs(matrix[k][i]))
        matrix[i], matrix[j] = matrix[j], matrix[i]
        pivot = matrix[i][i]
        v = matrix[i] = [x/pivot for x in matrix[i]]
        for j, r in enumerate(matrix):
            if j != i and r[i]:
                matrix[j] = [x-r[i]*y for x, y in zip(r, v)]
    return [0] + [round(S*r[-1]) for r in matrix[1:]]


@cache
def masses(a, b, n, j):
    # Homogeneous expansion in (1-u),u. Omit common divisor 100000**n.
    poly = [1]
    for i in range(n):
        x, y = (a, b) if i < j else (100000-a, 100000-b)
        poly = [x*l+y*r for l, r in zip(poly+[0], [0]+poly)]
    return poly


def check_box(rows, a, b, extra):
    # F(p) = log2(e/(-ln(1-p))) + extra/1000 is convex here.
    center = point(a+b)/200000
    s = -log2(1-center)*LN2
    value = point(1)/LN2-log2(s)+point(extra)/1000
    slope = -point(1)/(LN2*(1-center)*s)
    prices = [(value+slope*(point(t)/100000-center)).l for t in (a, b)]
    potentials = [guess(rows, t, f) for t, f in zip((a, b), prices)]
    for i, row in enumerate(rows):
        n = len(row[0][2])-1
        total = [0]*(n+2)
        for j, d, hist in row:
            residual = [S-d*f+h[j]-h[i] for f, h in zip(prices, potentials)]
            for k, count in enumerate(hist):
                if count:
                    for l, mass in enumerate(masses(a, b, n, k)):
                        total[l] += count*mass*residual[0]
                        total[l+1] += count*mass*residual[1]
        if max(total) >= 0:
            return False
    return True


def certify(rows, a, b, extra):
    if check_box(rows, a, b, extra):
        return 1
    mid = (a+b)//2
    assert a < mid < b, (a, b)
    return certify(rows, a, mid, extra) + certify(rows, mid, b, extra)


def nested(a, b):
    # Enclose log2(y/e)+4 exp(-y) on [a,b]/1000000 from below.
    y = point(b)/1000000
    exp_lower = sum((-1)**i * (y**i) / factorial(i) for i in range(18))
    bound = 1+log2(point(a)/2000000)-point(1)/LN2+4*exp_lower
    if bound.l > S//40:
        return 1
    mid = (a+b)//2
    assert a < mid < b
    return nested(a, mid) + nested(mid, b)


def verify_last_policy():
    """Rational interpolation check for tests per positive in the seven-state policy."""
    rows = transitions(POLICIES[-1][-1])
    assert len(rows) == 7 and max(len(h) for row in rows for _, _, h in row) <= 6
    for start in range(7):
        reached = {start}
        for _ in range(6):
            reached |= {j for i in reached for j, _, _ in rows[i]}
        assert len(reached) == 7
    for t in range(1, 42):
        q = Fraction(t, 42)
        p = 1-q
        # Column zero prices resolved positives. The remaining columns are
        # state potentials normalized to vanish in the empty state.
        matrix = []
        for i, row in enumerate(rows):
            r = [Fraction(0)]*8
            for j, d, hist in row:
                mass = sum(v*p**k*q**(len(hist)-1-k) for k, v in enumerate(hist))
                r[0] += d*mass
                if i:
                    r[i] += mass
                if j:
                    r[j] -= mass
                r[-1] += mass
            matrix.append(r)
        for i in range(7):
            j = next(j for j in range(i, 7) if matrix[j][i])
            matrix[i], matrix[j] = matrix[j], matrix[i]
            v = matrix[i] = [x/matrix[i][i] for x in matrix[i]]
            for j, r in enumerate(matrix):
                if j != i:
                    matrix[j] = [x-r[i]*y for x, y in zip(r, v)]
        num = 2+5*q-3*q**2-8*q**3+6*q**4-q**5
        den = 1+3*q+q**2-3*q**3+q**4
        assert matrix[0][-1]*p*den == num
    print("seven-state policy: strongly connected, 41 rational identities")


if __name__ == "__main__":
    assert 693000*S < 1000000*LN2.l < 1000000*LN2.h < 693500*S
    print("nested boxes", nested(693000, 1387000))
    def quartic(q):
        return 2*q**4-3*q**3-2*q**2+q+1

    assert quartic(Fraction(74787890802, 10**11)) > 0 > quartic(Fraction(74787890803, 10**11))
    verify_last_policy()
    end = 6800
    boxes = states = 0
    for a, b, extra, policy in POLICIES:
        assert a == end < b
        assert (b <= 13200 and extra == 8) or (a >= 13200 and extra == 20)
        rows = transitions(policy)
        count = certify(rows, a, b, extra)
        print(a, b, extra, len(rows), count)
        boxes += count
        states += len(rows)
        end = b
    assert end == 21800 and 100000**2-93200**2 < 13200*100000
    print("policy states", states, "boxes", boxes)
