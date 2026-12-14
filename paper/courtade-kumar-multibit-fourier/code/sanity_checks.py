"""Exact-arithmetic sanity checks (evidence only; not used in any proof).

(a) Exhaustive check of  W1[1_A] <= a^2 + a/4  (equivalently mu*||c(A)||^2 <= mu + 1/4)
    over all nonempty A in {-1,1}^n, n <= 4, and count of the equality cases
    (codimension-2 and codimension-3 subcubes).
(b) Randomized hill climbing in n = 5..8 maximizing mu*(||c||^2 - 1); the maximum found
    must not exceed 1/4.
(c) The per-cell bound J(A) <= (a+1/4) C fails at the noiseless endpoint: for a = 3/16,
    a ln(1/a) > (a + 1/4) ln 2 (exact comparison via exponentials of rationals).
"""
from fractions import Fraction as Fr
from itertools import product
from math import comb
import random

def stats(A, n):
    s = [0] * n
    for x in A:
        for i in range(n):
            s[i] += 1 if (x >> i) & 1 else -1
    N = 1 << n
    a = Fr(len(A), N)
    W = sum(Fr(si, N) ** 2 for si in s)
    return a, W

# (a)
for n in range(1, 5):
    N = 1 << n
    worst, eq = Fr(-1), 0
    for mask in range(1, 1 << N):
        A = [x for x in range(N) if (mask >> x) & 1]
        a, W = stats(A, n)
        gap = a * a + a / 4 - W
        assert gap >= 0, (n, A)
        if gap == 0:
            eq += 1
        worst = gap if worst == Fr(-1) else min(worst, gap)
    n2 = comb(n, 2) * 4 if n >= 2 else 0
    n3 = comb(n, 3) * 8 if n >= 3 else 0
    print(f"n={n}: all {2**N - 1} nonempty subsets satisfy W1 <= a^2+a/4; equality cases {eq} "
          f"(codim-2 subcubes {n2} + codim-3 subcubes {n3} = {n2 + n3})")
    assert eq == n2 + n3

# (b)
rng = random.Random(20261214)
def objective(A, n):
    a, W = stats(A, n)
    return (W - a * a) / a          # = mu(v - 1)
best_overall = Fr(0)
for n in range(5, 9):
    N = 1 << n
    best_n = Fr(-10)
    for trial in range(60 if n <= 6 else 25):
        size = rng.randint(1, N // 2)
        S = set(rng.sample(range(N), size))
        val = objective(S, n)
        improved = True
        while improved:
            improved = False
            for x in rng.sample(range(N), N):
                T = S ^ {x}
                if not T:
                    continue
                vt = objective(T, n)
                if vt > val:
                    S, val, improved = T, vt, True
        best_n = max(best_n, val)
    print(f"n={n}: hill-climbing max of mu(||c||^2-1) = {best_n} ({float(best_n):.6f})")
    assert best_n <= Fr(1, 4)
    best_overall = max(best_overall, best_n)

# (c)  a ln(1/a) > (a+1/4) ln 2 at a = 3/16  <=>  (16/3)^(3/16) > 2^(7/16)  <=>  (16/3)^3 > 2^7
a = Fr(3, 16)
lhs, rhs = Fr(16, 3) ** 3, Fr(2) ** 7
print(f"noiseless endpoint, a=3/16: (16/3)^3 = {float(lhs):.4f} > 2^7 = {rhs}: per-cell bound fails at rho = 1")
assert lhs > rhs
print("all sanity checks passed")
