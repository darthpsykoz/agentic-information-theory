"""Two-letter test of the Heegard-Berger (HB) Lagrangian dual at the benchmark
X ~ Bern(1/2), Z1 = BEC(0.45)(X), Z2 = BSC(0.11)(X), Hamming, D1 = D2 = 0.05.

The n-letter HB inner bound applied to the super-source X^n (product side information,
per-letter average Hamming distortion) is achievable, and its value R_HB^(n)/n tends to the
operational R* (take U0 = the message).  Weak duality (Claim 1 of
2026-12-08-claude-opus-5-5-hb-dual-certificate.md) holds verbatim for a source on any finite
alphabet: for lambda in [0,1], mu >= 0,

  R_HB^(n) >= V_n := lam*H1^(n)(pi^n) + (1-lam)*H2^(n)(pi^n) - n*(mu1 D1 + mu2 D2)
                     + conv[ (1-lam) H1^(n) + lam H2^(n) + conv G1^(n) + conv G2^(n) ](pi^n),
  G_j^(n)(r) = -H(X^n | Z_j^n) + mu_j * (sum over letters of the Bayes Hamming error),

with all functions of the prior r on {0,1}^n.  This script evaluates V_1 and V_2 on finite
grids (NOT rigorous: a grid restricts the splittings, so grid envelopes are >= true ones).
It answers: does the two-letter dual at the single-letter optimal multipliers fall below
2*V_1, i.e. can a non-product common description help?

The 2-letter grid is the uniform simplex grid of step 1/N together with all product points
r (x) s, r, s on a 1-D grid of step 1/M, so that V_2(grid) <= 2*V_1(1-D grid of step 1/M).

Usage: python3 hb_two_letter_dual.py [N] [M]
"""
import itertools
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull

E, P, D1, D2 = 0.45, 0.11, 0.05, 0.05
W1 = np.array([[1 - E, 0, E], [0, 1 - E, E]])
W2 = np.array([[1 - P, P], [P, 1 - P]])


def kron_pow(W, n):
    out = W
    for _ in range(n - 1):
        out = np.kron(out, W)
    return out


def funcs(Q, n, Wn):
    """Q: (m, 2^n) priors. Returns H(X^n|Z^n) and the summed per-letter Bayes error."""
    J = Q[:, :, None] * Wn[None, :, :]
    with np.errstate(divide="ignore", invalid="ignore"):
        HXZ = -np.where(J > 0, J * np.log2(np.where(J > 0, J, 1)), 0).sum(axis=(1, 2))
        Pz = J.sum(1)
        HZ = -np.where(Pz > 0, Pz * np.log2(np.where(Pz > 0, Pz, 1)), 0).sum(axis=1)
    xs = np.array(list(itertools.product([0, 1], repeat=n)))
    err = np.zeros(len(Q))
    for l in range(n):
        p0 = J[:, xs[:, l] == 0, :].sum(1)
        p1 = J[:, xs[:, l] == 1, :].sum(1)
        err += np.minimum(p0, p1).sum(1)
    return HXZ - HZ, err


def simplex_grid(k, N):
    pts = [c for c in itertools.product(range(N + 1), repeat=k - 1) if sum(c) <= N]
    A = np.array(pts, float)
    return np.hstack([A, (N - A.sum(1))[:, None]]) / N


def lower_env(Q, G):
    """Lower convex envelope (over the finite point set) evaluated at the points Q."""
    if Q.shape[1] == 2:
        x = Q[:, 0]
        o = np.argsort(x, kind="stable")
        xs, ys = x[o], G[o]
        hull = []
        for i in range(len(xs)):
            while len(hull) >= 2 and (ys[hull[-1]] - ys[hull[-2]]) * (xs[i] - xs[hull[-2]]) >= \
                    (ys[i] - ys[hull[-2]]) * (xs[hull[-1]] - xs[hull[-2]]):
                hull.pop()
            hull.append(i)
        v = np.interp(xs, xs[hull], ys[hull])
        out = np.empty_like(v)
        out[o] = v
        return out
    X = np.hstack([Q[:, :-1], G[:, None]])
    try:
        hull = ConvexHull(X, qhull_options="Qt Qx")
    except Exception:  # qhull precision failure: joggle the input (perturbation ~1e-11)
        hull = ConvexHull(X, qhull_options="QJ")
    eq = hull.equations
    low = eq[eq[:, -2] < -1e-12]
    a, c, d = low[:, :-2], low[:, -2], low[:, -1]
    out = np.full(len(Q), -np.inf)
    for s in range(0, len(Q), 1000):
        vals = -(Q[s:s + 1000, :-1] @ a.T + d) / c
        out[s:s + 1000] = vals.max(1)
    return np.minimum(out, G)


def env_at(Q, F, target):
    res = linprog(F, A_eq=Q.T, b_eq=target, bounds=(0, None), method="highs")
    return res.fun, res.x


class Level:
    def __init__(self, n, Q):
        self.n, self.Q = n, Q
        self.H1, self.e1 = funcs(Q, n, kron_pow(W1, n))
        self.H2, self.e2 = funcs(Q, n, kron_pow(W2, n))
        self.pi = np.full(2 ** n, 2.0 ** -n)
        H1p, _ = funcs(self.pi[None, :], n, kron_pow(W1, n))
        H2p, _ = funcs(self.pi[None, :], n, kron_pow(W2, n))
        self.H1pi, self.H2pi = H1p[0], H2p[0]

    def dual(self, lam, m1, m2, full=False, D=(D1, D2)):
        c1 = lower_env(self.Q, -self.H1 + m1 * self.e1)
        c2 = lower_env(self.Q, -self.H2 + m2 * self.e2)
        F = (1 - lam) * self.H1 + lam * self.H2 + c1 + c2
        val, w = env_at(self.Q, F, self.pi)
        V = lam * self.H1pi + (1 - lam) * self.H2pi - self.n * (m1 * D[0] + m2 * D[1]) + val
        if full:
            return V, w, F
        return V


def grid2(N, M):
    r = np.linspace(0, 1, M + 1)
    prods = np.array([[a * b, a * (1 - b), (1 - a) * b, (1 - a) * (1 - b)]
                      for a in r for b in r])
    # ordering of X^2 = (xa, xb) in itertools.product order: 00, 01, 10, 11, with
    # P(xa=0)=a, P(xb=0)=b
    Q = np.vstack([simplex_grid(4, N), prods])
    Q = np.unique(np.round(Q, 12), axis=0)
    return Q


def opt_single(L, D, x0):
    from scipy.optimize import minimize
    f = lambda t: -L.dual(min(max(t[0], 0), 1), max(t[1], 0), max(t[2], 0), D=(D, D))
    best = None
    for s in [x0, (0.5, 1.5, 2.0), (0.0, 1.0, 3.0), (1.0, 1.5, 1.5)]:
        res = minimize(f, s, method="Nelder-Mead",
                       options={"xatol": 1e-6, "fatol": 1e-10, "maxiter": 3000})
        if best is None or res.fun < best.fun:
            best = res
    lam, m1, m2 = best.x
    return (min(max(lam, 0), 1), max(m1, 0), max(m2, 0)), -best.fun


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 24
    M = int(sys.argv[2]) if len(sys.argv) > 2 else 100
    Ds = [float(x) for x in sys.argv[3].split(",")] if len(sys.argv) > 3 else [D1]
    r = np.linspace(0, 1, M + 1)
    L1 = Level(1, np.stack([r, 1 - r], 1))
    rf = np.linspace(0, 1, 4001)
    L1f = Level(1, np.stack([rf, 1 - rf], 1))
    L2 = Level(2, grid2(N, M))
    print(f"N={N} M={M} |grid2|={len(L2.Q)}")
    x0 = (0.0, 0.934, 2.6523)
    for D in Ds:
        mult, v1f = opt_single(L1f, D, x0)
        x0 = mult
        v1 = L1.dual(*mult, D=(D, D))
        v2, w, F = L2.dual(*mult, full=True, D=(D, D))
        supp = L2.Q[w > 1e-9]
        nonprod = [q for q in supp if abs(q[0] * q[3] - q[1] * q[2]) > 1e-9]
        print(f"D={D:.3f} mult=({mult[0]:.4f},{mult[1]:.4f},{mult[2]:.4f}) "
              f"V1(fine)={v1f:.6f} V1(1/{M})={v1:.6f} V2/2={v2 / 2:.6f} "
              f"deficit={v1 - v2 / 2:+.2e} support={len(supp)} non-product={len(nonprod)}")
