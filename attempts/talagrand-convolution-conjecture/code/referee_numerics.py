"""Independent referee checks for 2026-12-13-codex-scheduled.md.

Usage:  python3 referee_numerics.py            (numpy + scipy; about 2-4 minutes)

Sections
  A  sqrt(t) * D_{K_t}  ->  D_*  (claim 2, upper coefficient)            [floating point]
  B  exhaustive LP check of claim 1 at fixed small n, all sets A          [LP, float]
  C  independent re-implementation of the stopped-martingale objects of
     claim 1 (M, routed flows, S) on a 4-state sparse nonreversible chain,
     checking every intermediate inequality                                [exact enumeration, float]
  D  point-mass lower bound of claim 2 at small t, and its consistency with
     the claim-1 upper bound at the same (t, n, s)                         [float]
  E  random sparse chains: lower coefficient <= upper coefficient          [float]
  F  large n (50-400), permutation-symmetric inputs on two-state chains, all
     thresholds: tests the non-Markov branch of claim 1                    [float]

Nothing here is a proof; it can only refute.  Tolerances are 1e-9 relative.
"""
import itertools
import math
import sys

import numpy as np
from scipy.linalg import expm, null_space
from scipy.optimize import linprog

rng = np.random.default_rng(20261213)
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)


# ---------------------------------------------------------------- chains
def generator(n_states, rates):
    """rates: dict (x,y)->rate for x!=y."""
    Q = np.zeros((n_states, n_states))
    for (x, y), r in rates.items():
        Q[x, y] = r
    Q -= np.diag(Q.sum(axis=1))
    return Q


def stationary(Q):
    v = null_space(Q.T)[:, 0]
    v = v / v.sum()
    assert (v > 0).all()
    return v


def adjoint(Q, pi):
    return np.diag(1 / pi) @ Q.T @ np.diag(pi)


CHAINS = {
    "two-state a=1,b=3": generator(2, {(0, 1): 1.0, (1, 0): 3.0}),
    "cube coordinate (rate 1/2)": generator(2, {(0, 1): 0.5, (1, 0): 0.5}),
    "3-cycle rates 1,2,3 (nonrev)": generator(3, {(0, 1): 1.0, (1, 2): 2.0, (2, 0): 3.0}),
    "4-state cycle+chord (nonrev)": generator(4, {(0, 1): 1.0, (1, 2): 0.7, (2, 3): 2.0,
                                                  (3, 0): 1.3, (0, 2): 0.4}),
    "3-path birth-death (rev)": generator(3, {(0, 1): 1.0, (1, 0): 2.0, (1, 2): 0.5, (2, 1): 1.5}),
}


def floyd(W):
    n = W.shape[0]
    D = W.copy()
    nxt = np.array([[j if np.isfinite(W[i, j]) else -1 for j in range(n)] for i in range(n)])
    for i in range(n):
        D[i, i] = 0.0
        nxt[i, i] = i
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if D[i, k] + D[k, j] < D[i, j]:
                    D[i, j] = D[i, k] + D[k, j]
                    nxt[i, j] = nxt[i, k]
    return D, nxt


def edges_of(Qs):
    n = Qs.shape[0]
    return [(x, y) for x in range(n) for y in range(n) if x != y and Qs[x, y] > 0]


def b_lengths(K, pi, edges):
    n = K.shape[0]
    W = np.full((n, n), np.inf)
    for (x, y) in edges:
        W[x, y] = max(math.sqrt(K[z, x] * (1 + K[z, x] / K[z, y])) for z in range(n)) / pi[x]
    return W


def D_K(K, pi, edges):
    W = b_lengths(K, pi, edges)
    D, nxt = floyd(W)
    return D.max(), W, nxt


def D_star(Q, pi):
    Qs = adjoint(Q, pi)
    edges = edges_of(Qs)
    n = Q.shape[0]
    W = np.full((n, n), np.inf)
    for (x, y) in edges:
        W[x, y] = 1 / (pi[x] * math.sqrt(Qs[x, y]))
    D, _ = floyd(W)
    return D.max()


def lower_coef(Q, pi):
    return max(math.sqrt(math.log(1 / pi[z]) / (2 * math.e * (-Q[z, z]))) for z in range(len(pi)))


def kernel(Q, pi, t):
    P = expm(t * Q)
    return P, np.diag(1 / pi) @ P.T @ np.diag(pi)  # K_t = P_t^*


def claim1_bound(Dk, L, ell0):
    return min(1.0, Dk * math.sqrt(L + ell0) / (2 * math.sqrt(2) * L))


# ---------------------------------------------------------------- A
print("== A: sqrt(t) D_{K_t} vs D_* ==")
for name, Q in CHAINS.items():
    pi = stationary(Q)
    Ds = D_star(Q, pi)
    edges = edges_of(adjoint(Q, pi))
    vals = []
    for t in [1e-1, 1e-2, 1e-3, 1e-4, 1e-5]:
        _, K = kernel(Q, pi, t)
        check((K > 0).all(), f"K_t not positive {name} t={t}")
        check(np.allclose(K.sum(1), 1), f"K_t not stochastic {name}")
        vals.append(math.sqrt(t) * D_K(K, pi, edges)[0])
    print(f"{name:32s} D_*={Ds:.6f}  sqrt(t)D_Kt:", " ".join(f"{v:.6f}" for v in vals),
          f" lower={lower_coef(Q, pi):.4f} upper={Ds / (2 * math.sqrt(2)):.4f}")
    check(abs(vals[-1] - Ds) / Ds < 1e-2, f"A: no convergence for {name}")


# ---------------------------------------------------------------- B
def tensor(M, n):
    out = np.ones((1, 1))
    for _ in range(n):
        out = np.kron(out, M)
    return out


def exhaustive_lp(Q, n, t, max_subsets=None):
    pi = stationary(Q)
    P, K = kernel(Q, pi, t)
    edges = edges_of(adjoint(Q, pi))
    Dk = D_K(K, pi, edges)[0]
    ell0 = math.log(1 / pi.min())
    Pn = tensor(P, n)
    mun = tensor(pi[None, :], n)[0]
    N = len(mun)
    worst_ratio = 0.0
    worst_branch2 = 0.0
    best_C = 0.0
    count = 0
    for r in range(1, N):
        for A in itertools.combinations(range(N), r):
            # maximize s : Pn[A] f >= s, mu.f = 1, f >= 0  ;  variables (f, s)
            c = np.zeros(N + 1)
            c[-1] = -1.0
            A_ub = np.hstack([-Pn[list(A)], np.ones((r, 1))])
            b_ub = np.zeros(r)
            A_eq = np.hstack([mun[None, :], np.zeros((1, 1))])
            res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=[1.0],
                          bounds=[(0, None)] * N + [(None, None)], method="highs")
            assert res.status == 0
            s = res.x[-1]
            count += 1
            if s <= 1 + 1e-12:
                continue
            muA = mun[list(A)].sum()
            L = math.log(s)
            val = s * muA
            bnd = claim1_bound(Dk, L, ell0)
            worst_ratio = max(worst_ratio, val / bnd)
            if bnd < 1:  # second (non-Markov) branch of claim 1 is the active one
                worst_branch2 = max(worst_branch2, val / bnd)
            best_C = max(best_C, val * math.sqrt(L))
    return count, worst_ratio, worst_branch2, best_C, Dk


print("\n== B: exhaustive LP over all sets A (exact sup over f at fixed n) ==")
cases = [("cube coordinate (rate 1/2)", 3), ("two-state a=1,b=3", 3),
         ("3-cycle rates 1,2,3 (nonrev)", 2), ("3-path birth-death (rev)", 2),
         ("cube coordinate (rate 1/2)", 4)]
for name, n in cases:
    for t in [0.05, 0.3, 1.0]:
        cnt, ratio, ratio2, Cn, Dk = exhaustive_lp(CHAINS[name], n, t)
        print(f"{name:32s} n={n} t={t:<5} LPs={cnt:6d}  max (s mu(A))/claim1_bound = {ratio:.4f}"
              f" [non-Markov branch: {ratio2:.4f}]"
              f"   C_n(t)={Cn:.4f}  sqrt(t)C_n={math.sqrt(t) * Cn:.4f}")
        check(ratio <= 1 + 1e-9, f"B: claim 1 violated {name} n={n} t={t}")


# ---------------------------------------------------------------- C
def martingale_check(Q, n, t, f, s):
    """Independent implementation of the claim-1 objects. Returns dict of checks."""
    pi = stationary(Q)
    P, K = kernel(Q, pi, t)
    E = len(pi)
    edges = edges_of(adjoint(Q, pi))
    Dk, W, nxt = D_K(K, pi, edges)
    ell0 = math.log(1 / pi.min())
    words = list(itertools.product(range(E), repeat=n))
    mu = {w: float(np.prod([pi[v] for v in w])) for w in words}
    fmass = {z: f[z] * mu[z] for z in words}  # input law of Z
    tot = sum(fmass.values())
    fmass = {z: v / tot for z, v in fmass.items()}
    joint = {(z, x): fmass[z] * float(np.prod([K[zi, xi] for zi, xi in zip(z, x)]))
             for z in words for x in words}
    # prefix marginals and densities
    marg = {}
    for (z, x), p in joint.items():
        for i in range(n + 1):
            marg[x[:i]] = marg.get(x[:i], 0.0) + p
    dens = {p: m / float(np.prod([pi[v] for v in p])) for p, m in marg.items()}
    # cross-check: F = P_t^{(n)} f
    Pn = tensor(P, n)
    fvec = np.array([f[w] / tot for w in words])
    Fvec = Pn @ fvec
    for k, w in enumerate(words):
        assert abs(Fvec[k] - dens[w]) < 1e-10 * max(1, Fvec[k])

    def active(prefix):  # i <= tau  iff no earlier prefix density >= s
        return all(dens[prefix[:j]] < s for j in range(1, len(prefix) + 1))

    flows = {}

    def flow(prefix):
        if prefix in flows:
            return flows[prefix]
        a = np.array([marg[prefix + (x,)] / marg[prefix] for x in range(E)])
        d = a - pi
        c = np.zeros((E, E))
        m = 0.5 * np.abs(d).sum()
        if active(prefix) and m > 1e-15:
            for x in range(E):
                for y in range(E):
                    amt = max(d[x], 0) * max(-d[y], 0) / m
                    if amt == 0:
                        continue
                    u = x
                    while u != y:  # follow shortest path in the b-length metric
                        v = nxt[u, y]
                        c[u, v] += amt
                        u = v
            # divergence identity: out - in = d
            div = c.sum(1) - c.sum(0)
            assert np.allclose(div, d, atol=1e-13)
            cost = sum(W[u, v] * c[u, v] for (u, v) in edges if c[u, v] > 0)
            assert cost <= Dk * m * (1 + 1e-12)
        flows[prefix] = (a, c, m)
        return flows[prefix]

    A = {x for x in words if dens[x] >= s}
    # M under mu and S under Q
    EmuAM = 0.0
    for x in words:
        Mx = 0.0
        for i in range(n):
            a, c, m = flow(x[:i])
            if active(x[:i]):
                Mx += a[x[i]] / pi[x[i]] - 1
        if x in A:
            check(Mx >= math.log(s) - 1e-12, "C: M >= L fails on A")
            EmuAM += mu[x] * Mx
    ES = ES2 = EAS = 0.0
    ElogFtau = 0.0
    maxlogFtau = -1e9
    for (z, x), p in joint.items():
        Sv = 0.0
        for i in range(n):
            a, c, m = flow(x[:i])
            k = K[z[i]]
            for (u, v) in edges:
                if c[u, v] > 0:
                    Sv += c[u, v] / pi[u] * ((x[i] == u) - k[u] / k[v] * (x[i] == v))
        ES += p * Sv
        ES2 += p * Sv * Sv
        if x in A:
            EAS += p * Sv
        tau = next((i for i in range(1, n + 1) if dens[x[:i]] >= s), n)
        lf = math.log(dens[x[:tau]])
        ElogFtau += p * lf
        maxlogFtau = max(maxlogFtau, lf)
    L = math.log(s)
    muA = sum(mu[x] for x in A)
    tol = 1e-9
    check(abs(ES) < 1e-10, f"C: E_Q S != 0 ({ES})")
    check(EAS >= s * EmuAM - tol, f"C: comparison s E_mu[1_A M] <= E_Q[1_A S] fails ({s * EmuAM} vs {EAS})")
    check(ES2 <= Dk ** 2 / 2 * ElogFtau + tol, "C: variance/Pinsker step fails")
    check(maxlogFtau <= L + ell0 + tol, "C: overshoot bound fails")
    check(s * L * muA <= 0.5 * math.sqrt(ES2) + tol, "C: final chain fails")
    check(s * muA <= claim1_bound(Dk, L, ell0) + tol, "C: claim 1 fails")
    return s * muA / claim1_bound(Dk, L, ell0)


print("\n== C: independent martingale re-implementation, 4-state sparse nonreversible, n=3 ==")
Q4 = CHAINS["4-state cycle+chord (nonrev)"]
words4 = list(itertools.product(range(4), repeat=3))
ntests = 0
worst = 0.0
for t in [0.1, 0.5]:
    pi4 = stationary(Q4)
    fs = []
    for z in [words4[0], words4[37], words4[63]]:
        fs.append({w: float(w == z) for w in words4})  # point masses
    for _ in range(3):
        fs.append({w: float(v) for w, v in zip(words4, rng.dirichlet(0.1 * np.ones(64)))})
    fs.append({w: float(len(set(w)) == 1) for w in words4})  # diagonal
    for f in fs:
        tot = sum(f[w] * np.prod([pi4[v] for v in w]) for w in words4)
        P, _ = kernel(Q4, pi4, t)
        Fv = tensor(P, 3) @ np.array([f[w] / tot for w in words4])
        levels = sorted({round(v, 12) for v in Fv if v > 1 + 1e-9})
        for s in levels[-6:]:  # top levels (largest L)
            worst = max(worst, martingale_check(Q4, 3, t, f, s - 1e-12))
            ntests += 1
print(f"{ntests} (f, s) instances checked; max ratio to claim-1 bound = {worst:.4f}")

# ---------------------------------------------------------------- D
print("\n== D: point-mass lower bound at small t ==")
for name, Q in CHAINS.items():
    pi = stationary(Q)
    edges = edges_of(adjoint(Q, pi))
    ell0 = math.log(1 / pi.min())
    z = max(range(len(pi)), key=lambda z: math.log(1 / pi[z]) / (-Q[z, z]))
    lam = -Q[z, z]
    row = []
    for t in [1e-2, 1e-3, 1e-4]:
        P, K = kernel(Q, pi, t)
        n = int(math.floor(1 / (2 * t * lam)))
        L = n * math.log(P[z, z] / pi[z])
        # closed tail at s=F(z^n): exactly the all-z word when z is the column argmax
        colratio = P[:, z] / pi[z]
        assert colratio.argmax() == z
        smu = P[z, z] ** n
        row.append(math.sqrt(t * L) * smu)
        Dk = D_K(K, pi, edges)[0]
        check(smu <= claim1_bound(Dk, L, ell0) + 1e-12, f"D: lower-bound instance violates claim 1 {name}")
    print(f"{name:32s} z={z}  sqrt(t)*s*sqrt(log s)*mu:", " ".join(f"{v:.5f}" for v in row),
          f"  predicted limit {math.sqrt(math.log(1 / pi[z]) / (2 * math.e * lam)):.5f}")

# ---------------------------------------------------------------- E
print("\n== E: random sparse irreducible chains: lower coef <= upper coef ==")
ratios = []
for trial in range(300):
    E = int(rng.integers(2, 7))
    perm = rng.permutation(E)
    rates = {(int(perm[i]), int(perm[(i + 1) % E])): float(rng.exponential()) for i in range(E)}
    for _ in range(int(rng.integers(0, E))):
        x, y = rng.choice(E, 2, replace=False)
        rates[(int(x), int(y))] = float(rng.exponential())
    Q = generator(E, rates)
    pi = stationary(Q)
    lo, up = lower_coef(Q, pi), D_star(Q, pi) / (2 * math.sqrt(2))
    check(lo <= up * (1 + 1e-12), f"E: lower > upper in trial {trial}")
    ratios.append(up / lo)
print(f"300 chains: upper/lower ratio min={min(ratios):.3f} median={np.median(ratios):.3f} max={max(ratios):.1f}")
for a in [1e-1, 1e-2, 1e-3, 1e-4]:
    Q = generator(2, {(0, 1): a, (1, 0): 1.0})
    pi = stationary(Q)
    print(f"two-state a={a:g}, b=1: lower={lower_coef(Q, pi):.4f}  upper={D_star(Q, pi) / (2 * math.sqrt(2)):.4f}")

# ---------------------------------------------------------------- F
print("\n== F: large-n, permutation-symmetric inputs on two-state chains (non-Markov branch) ==")
from scipy.stats import binom


def symmetric_tail_check(Q, n, t, g):
    """f(y) = g(#ones in y), normalized to pi^n-mean one. Returns max over thresholds of
    (s mu(F>=s)) / claim1_bound and the number of thresholds where the bound is < 1."""
    pi = stationary(Q)
    P, K = kernel(Q, pi, t)
    edges = edges_of(adjoint(Q, pi))
    Dk = D_K(K, pi, edges)[0]
    ell0 = math.log(1 / pi.min())
    ks = np.arange(n + 1)
    muk = binom.pmf(ks, n, pi[1])                      # law of #ones under pi^n
    g = np.asarray(g, float)
    g = g / (muk @ g)                                  # f has mean one
    F = np.empty(n + 1)
    for k in range(n + 1):                             # x has k ones
        a = binom.pmf(np.arange(k + 1), k, P[1, 1])
        b = binom.pmf(np.arange(n - k + 1), n - k, P[0, 1])
        F[k] = np.convolve(a, b) @ g
    order = np.argsort(-F)  # ties: the last tied index sees the full closed tail
    worst, worst2, active = 0.0, 0.0, 0
    cum = 0.0
    for idx in order:
        cum += muk[idx]
        s = F[idx]
        if s <= 1 + 1e-12:
            break
        bnd = claim1_bound(Dk, math.log(s), ell0)
        worst = max(worst, s * cum / bnd)
        if bnd < 1:
            active += 1
            worst2 = max(worst2, s * cum / bnd)
    return worst, worst2, active


cnt = 0
glob_worst = 0.0
glob_active = 0
glob_worst2 = 0.0
for name in ["cube coordinate (rate 1/2)", "two-state a=1,b=3"]:
    Q = CHAINS[name]
    for n in [50, 200, 400]:
        for t in [0.05, 0.3, 1.0, 3.0]:
            fams = [np.eye(n + 1)[j] for j in range(0, n + 1, max(1, n // 25))]
            fams += [(np.arange(n + 1) >= j).astype(float) for j in range(0, n + 1, max(1, n // 25))]
            fams += [np.exp(-c * np.arange(n + 1)) for c in (0.5, 2.0)]
            fams += [np.exp(c * np.arange(n + 1) - c * n) for c in (0.5, 2.0)]
            for g in fams:
                w, w2, a = symmetric_tail_check(Q, n, t, g)
                glob_worst2 = max(glob_worst2, w2)
                cnt += 1
                glob_active += a
                check(w <= 1 + 1e-9, f"F: claim 1 violated {name} n={n} t={t}")
                glob_worst = max(glob_worst, w)
print(f"{cnt} symmetric inputs; thresholds with non-trivial bound: {glob_active}; max ratio = {glob_worst:.4f}; max ratio on those = {glob_worst2:.4f}")

print("\nFAILURES:", len(FAIL))
sys.exit(1 if FAIL else 0)
