"""Checks for the embedding lemma (Lemma 3) used in the spherical bound on R_k.

(1) Exact symbolic identity (sympy), n = 3..7 variables:
    2(n-1) e_{n-1} e_{n-2} - n * sum_a f_a (d_a e_{n-1})^2
        = (prod f)^2 * [ (n-2) * sum_{a!=b} y_a^2 y_b - 6 e_3(y) ],   y = 1/f.
(2) Exact symbolic identity: the Hansel-averaged weight
        g_ab = sum over ordered (k-4)-tuples T of distinct symbols outside {a,b}
               of prod_{c in T} f_c * (1 - f_a - f_b - sum_{c in T} f_c)
    equals (k-3)! * e_{k-3}(f without a,b) on the simplex, k = 4..7.
(3) Floating-point sanity check of the explicit Euclidean distance matrix
        D_ab = g_ab + (v_a - v_b)^2 / 2,  v = sqrt((k-3)!(k-2)/(k-1)) * grad e_{k-1} / sqrt(e_{k-1}),
    (conditionally negative definite, dominates g, and (1/2) f^T D f <= FK/2) at random points.
"""
import itertools, math, random
import sympy as sp

def esym(xs, r):
    return sp.Add(*[sp.Mul(*c) for c in itertools.combinations(xs, r)]) if r > 0 else sp.Integer(1)

for n in range(3, 8):
    f = sp.symbols(f"f0:{n}", positive=True)
    E1 = esym(f, n - 1); E2 = esym(f, n - 2)
    lhs = 2 * (n - 1) * E1 * E2 - n * sum(f[a] * sp.diff(E1, f[a]) ** 2 for a in range(n))
    y = [1 / fi for fi in f]
    T = sum(y[a] ** 2 * y[b] for a in range(n) for b in range(n) if a != b)
    rhs = sp.Mul(*f) ** 2 * ((n - 2) * T - 6 * esym(y, 3))
    assert sp.simplify(sp.expand(lhs - rhs)) == 0, n
    print(f"identity (1) verified for n={n}")

for k in range(4, 8):
    f = sp.symbols(f"f0:{k}", positive=True)
    sub = {f[k - 1]: 1 - sum(f[:k - 1])}
    for a, b in [(0, 1), (0, k - 1)]:
        others = [c for c in range(k) if c not in (a, b)]
        g = 0
        for T in itertools.permutations(others, k - 4):
            g += sp.Mul(*[f[c] for c in T]) * (1 - f[a] - f[b] - sum(f[c] for c in T))
        target = math.factorial(k - 3) * esym([f[c] for c in others], k - 3)
        assert sp.expand((g - target).subs(sub)) == 0
    print(f"identity (2) verified for k={k}")

import numpy as np
def e_num(x, r):
    e = np.zeros(r + 1); e[0] = 1
    for xi in x: e[1:] = e[1:] + xi * e[:-1]
    return e[r]
rng = np.random.default_rng(2026)
for k in range(4, 11):
    FK = math.factorial(k) / k ** (k - 1); worst_eig = -1; worst_cost = 0; worst_dom = 0
    for _ in range(2000):
        x = rng.dirichlet(np.ones(k) * rng.choice([0.2, 0.5, 1, 3, 20]))
        E = e_num(x, k - 1)
        G = np.array([[0 if a == b else math.factorial(k - 3) * e_num(np.delete(x, [a, b]), k - 3)
                       for b in range(k)] for a in range(k)])
        d = np.array([e_num(np.delete(x, a), k - 2) for a in range(k)])
        v = math.sqrt(math.factorial(k - 3) * (k - 2) / (k - 1)) * d / math.sqrt(E)
        D = G + 0.5 * (v[:, None] - v[None, :]) ** 2; np.fill_diagonal(D, 0)
        P = np.eye(k) - np.ones((k, k)) / k
        worst_eig = max(worst_eig, np.linalg.eigvalsh(P @ D @ P).max() / np.abs(D).max())
        worst_cost = max(worst_cost, 0.5 * x @ D @ x / (FK / 2))
        worst_dom = min(worst_dom, (D - G).min())
    print(f"k={k}: max eig(PDP)/|D| = {worst_eig:.2e} (<=0 up to rounding), min(D-G) = {worst_dom:.1e}, max cost/(FK/2) = {worst_cost:.6f}")
