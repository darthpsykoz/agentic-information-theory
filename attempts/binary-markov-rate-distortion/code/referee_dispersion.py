"""Referee checks (independent code) for the single-path dispersion attempt.

 (1) Exact: the two-state backward construction (4) is nonnegative for d <= c and its
     BSC(d) output equals the Markov law P_n, at p = 8/25 (sqrt(rho)=3/5, c = 1/17
     rational), d in {1/34, 1/17}, all words n <= 9, by transfer matrices in Fractions.
     Also: hidden-flip emissions are fair; observed edge matrix is rank one.
 (2) Numeric: joint atom bound (2): n * max_{f,j} Pr(F(X)=f, d_H(X,y)=j) stays bounded
     for X ~ BSC(d) centred at y (constant, alternating, random y).
 (3) Numeric: posterior shell bound (7) at d = c: quantiles of sqrt(n) Pr(K=k | X=x),
     k = floor(n c), x ~ P_n.
 (4) Heuristic: Monte Carlo random-coding code size ln M_rc(n) for the codebook law
     Q_{n,d}, residual ln M_rc - n[h(p)-h(D)] - sqrt(nV) Phi^{-1}(1-eps), compared with
     (1/2) ln n.  This is a consistency check only; it proves nothing.
"""

import math
from fractions import Fraction as Fr
from itertools import product
import numpy as np
from statistics import NormalDist

# ---------------- (1) exact identities ----------------
p = Fr(8, 25); sr = Fr(3, 5); rho = sr * sr
assert rho == 1 - 2 * p
c = (1 - Fr(15, 17)) / 2
assert c == Fr(1, 17) and (1 - 2 * c) == 2 * sr / (1 + rho)

def A(y, d):
    z = 1 - 2 * d
    return [[(1 + rho + 2 * y * sr / z) / 4, (1 - rho) / 4],
            [(1 - rho) / 4, (1 + rho - 2 * y * sr / z) / 4]]

def matmul(u, M):
    return [sum(u[i] * M[i][j] for i in range(2)) for j in range(2)]

for d in (Fr(1, 34), Fr(1, 17)):
    for y in (1, -1):
        Ay = A(y, d)
        assert all(e >= 0 for row in Ay for e in row)
        assert Ay[0][1] == Ay[1][0] == p / 2  # fair emission on hidden flips: p/2 each
    T = [[A(1, d)[i][j] + A(-1, d)[i][j] for j in range(2)] for i in range(2)]
    assert T == [[1 - p, p], [p, 1 - p]]
    # observed edge matrix (1-d)A_x(d) + d A_{-x}(d) for x=+1: rank one
    O = [[(1 - d) * A(1, d)[i][j] + d * A(-1, d)[i][j] for j in range(2)] for i in range(2)]
    assert O[0][0] * O[1][1] - O[0][1] * O[1][0] == 0
    for n in range(1, 10):
        for x in product((1, -1), repeat=n):
            # observed law via transfer matrices with observed edge matrices
            u = [Fr(1, 2), Fr(1, 2)]
            for xi in x:
                Ox = [[(1 - d) * A(xi, d)[i][j] + d * A(-xi, d)[i][j] for j in range(2)] for i in range(2)]
                u = matmul(u, Ox)
            flips = sum(a != b for a, b in zip(x, x[1:]))
            assert sum(u) == Fr(1, 2) * p ** flips * (1 - p) ** (n - 1 - flips)
print("(1) exact: nonnegative construction, fair flip emissions, BSC output = P_n (n<=9): OK")
# and failure of nonnegativity just above c
d_above = Fr(1, 17) + Fr(1, 1000)
assert min(e for y in (1, -1) for row in A(y, d_above) for e in row) < 0
print("    diagonal entry negative just above c: OK")

# ---------------- (2) joint atom bound ----------------
rng = np.random.default_rng(1)

def joint_atom_max(y, d):
    n = len(y)
    # state arrays over (last spin s in {0,1}, F, K)
    P = np.zeros((2, n, n + 1))
    for s in (0, 1):
        P[s, 0, int(s != y[0])] = d if s != y[0] else 1 - d
    for i in range(1, n):
        Q = np.zeros_like(P)
        for s in (0, 1):
            e = int(s != y[i]); w = d if e else 1 - d
            for prev in (0, 1):
                fl = int(s != prev)
                src = P[prev]
                Q[s, fl:, e:] += w * src[:n - fl, :n + 1 - e]
        P = Q
    return (P.sum(axis=0)).max()

print("(2) n * max_{f,j} Pr(F=f, K_y=j), d=0.05")
for n in (50, 100, 200, 400):
    ys = {"const": np.zeros(n, int), "alt": np.arange(n) % 2, "rand": rng.integers(0, 2, n)}
    print(f"  n={n}: " + ", ".join(f"{k}={n * joint_atom_max(v, 0.05):.3f}" for k, v in ys.items()))

# ---------------- (3)/(4) posterior shells under the construction ----------------
pf = 0.25
rhof = 1 - 2 * pf; srf = math.sqrt(rhof)
cf = 0.5 * (1 - math.sqrt(1 - (pf / (1 - pf)) ** 2))

def Amat(y, d):
    z = 1 - 2 * d
    return np.array([[(1 + rhof + 2 * y * srf / z) / 4, (1 - rhof) / 4],
                     [(1 - rhof) / 4, (1 + rhof - 2 * y * srf / z) / 4]])

def sample_x(N, n):
    x = np.empty((N, n), int)
    x[:, 0] = rng.choice([1, -1], N)
    flips = rng.random((N, n - 1)) < pf
    for i in range(1, n):
        x[:, i] = np.where(flips[:, i - 1], -x[:, i - 1], x[:, i - 1])
    return x

def log_joint_shells(x, d):
    """log Pr(X=x, K=j) for all j, vectorised over samples. returns (N, n+1)."""
    N, n = x.shape
    Ap, Am = Amat(1, d), Amat(-1, d)
    al = np.zeros((N, 2, n + 1)); al[:, :, 0] = 0.5
    logZ = np.zeros(N)
    for i in range(n):
        xp = (x[:, i] == 1)[:, None, None]
        # no error: y = x_i ; error: y = -x_i (shift distance by one)
        M_same = np.where(xp, Ap[None], Am[None])  # (N,2,2) emission matrix for y=x_i
        M_err = np.where(xp, Am[None], Ap[None])
        new = (1 - d) * np.einsum('nhj,nhk->nkj', al, M_same)
        new[:, :, 1:] += d * np.einsum('nhj,nhk->nkj', al[:, :, :-1], M_err)
        s = new.sum(axis=(1, 2)); al = new / s[:, None, None]; logZ += np.log(s)
    with np.errstate(divide='ignore'):
        return np.log(al.sum(axis=1)) + logZ[:, None]

def logP(x):
    F = (x[:, 1:] != x[:, :-1]).sum(axis=1)
    n = x.shape[1]
    return math.log(0.5) + F * math.log(pf) + (n - 1 - F) * math.log(1 - pf)

print("(3) quantiles of sqrt(n) Pr(K = floor(n c) | X = x) at d = c, p = 1/4")
for n in (50, 100, 200, 400, 800):
    x = sample_x(1000, n)
    lj = log_joint_shells(x, cf)
    k = int(math.floor(n * cf))
    post = np.exp(lj[:, k] - logP(x))
    q = np.quantile(math.sqrt(n) * post, [0.01, 0.1, 0.5])
    tot = np.exp(lj - logP(x)[:, None]).sum(axis=1)
    assert np.allclose(tot, 1, atol=1e-8)
    print(f"  n={n}: 1%/10%/50% quantiles = {q[0]:.3f} / {q[1]:.3f} / {q[2]:.3f}")

h = lambda q: -q * math.log(q) - (1 - q) * math.log(1 - q)
V = pf * (1 - pf) * math.log((1 - pf) / pf) ** 2
eps = 0.1
print("(4) heuristic random-coding residual (eps=0.1, p=1/4)")
for D in (0.02, cf):
    d = D
    for n in (50, 100, 200, 400, 800):
        x = sample_x(4000, n)
        lj = log_joint_shells(x, d)
        k = int(math.floor(n * D))
        j = np.arange(n + 1)
        lw = (n - j) * math.log(1 - d) + j * math.log(d)
        terms = lj[:, :k + 1] - lw[None, :k + 1]
        mx = terms.max(axis=1)
        lQB = mx + np.log(np.exp(terms - mx[:, None]).sum(axis=1))  # log Q(B_k(x))
        lo, hi = 0.0, 3.0 * n
        for _ in range(100):
            mid = 0.5 * (lo + hi)
            fail = np.exp(-np.exp(np.minimum(mid + lQB, 700))).mean()
            lo, hi = (mid, hi) if fail > eps else (lo, mid)
        lnM = 0.5 * (lo + hi)
        base = n * (h(pf) - h(D)) + math.sqrt(n * V) * NormalDist().inv_cdf(1 - eps)
        lat = n * h(pf) + (n - k) * math.log(1 - D) + k * math.log(D) + math.sqrt(n * V) * NormalDist().inv_cdf(1 - eps)
        print(f"  D={D:.4f} n={n}: lnM_rc - base = {lnM - base:7.3f}; with exact ln w_D(k): {lnM - lat:7.3f};"
              f" minus 0.5 ln n: {lnM - lat - 0.5 * math.log(n):7.3f}")
