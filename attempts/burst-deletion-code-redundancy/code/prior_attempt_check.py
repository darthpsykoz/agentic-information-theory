from collections import defaultdict
from itertools import product, combinations

for q, n, b in [(2, 10, 4), (3, 7, 3)]:
    groups = defaultdict(list)
    for x in product(range(q), repeat=n):
        sums = tuple(sum(x[j::b]) % q for j in range(b))
        for s in range(1, b + 1):
            ball = set()
            for p in range(n - s + 1):
                y = x[:p] + x[p+s:]
                groups[y, sums].append((p, x))
                ball.add(y)
            assert len(ball) == 1 + sum(a != c for a, c in zip(x, x[s:]))
    seen = {}
    for (y, sums), records in groups.items():
        s = n - len(y)
        for (p, x), (r, z) in combinations(sorted(records), 2):
            if x == z:
                continue
            diff = [i for i in range(n) if x[i] != z[i]]
            l, u = diff[0], diff[-1]
            assert p <= l <= u < r + s
            assert all(z[i] == x[i+s] for i in range(l, u-s+1))
            for a, c, sign in [(x, z, 1), (z, x, -1)]:
                assert seen.setdefault((a, l, u, s, sign), c) == c
    print(q, n, b, len(seen))
