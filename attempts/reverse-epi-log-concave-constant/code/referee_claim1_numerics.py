"""Referee numerics for Claim 1:  G <= s (1 - x^2/9),  x = (1 - s T)_+,
s = exp(h - 1), G = E|X - X'|, T = 2 int f^2, for log-concave densities.

Part A: named laws in x-space (reuses the quadrature of referee_main_numerics).
Part B: random decreasing log-concave laws given directly by their quantile
        profile p(u) = f(Q(u)) = min_i (a_i - b_i u) (concave, nonincreasing,
        p(1) >= 0), normalised to h = 1.  Every displayed intermediate
        inequality of the target's proof of Claim 1 is evaluated:
        l(0+) <= 1, A <= q, A <= 1-q, J >= 0, x <= D <= (2-q)A + J, D <= 1/2,
        gain <= qA + A^2/2 - J/2, loss >= V(A) (q >= 1/4) or A/2 (q < 1/4),
        and the conclusion 1 - G >= x^2/9.
Floating-point evidence only.
"""
import os
import sys
import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import referee_main_numerics as M  # noqa: E402

rng = np.random.default_rng(20261213)

# Gauss-Legendre nodes on [0,1], refined geometrically towards both ends
gx, gw = np.polynomial.legendre.leggauss(40)
edges = np.unique(np.concatenate([np.geomspace(1e-12, 0.5, 60), 1 - np.geomspace(1e-12, 0.5, 60)]))
edges = np.concatenate([[0.0], edges, [1.0]])
U, W = [], []
for a, b in zip(edges, edges[1:]):
    U.append((b - a) / 2 * gx + (a + b) / 2)
    W.append((b - a) / 2 * gw)
U, W = np.concatenate(U), np.concatenate(W)


def part_a():
    laws = [M.exp1, M.unif, M.gauss, M.lap, M.tri] + [M.trunc_exp(B) for B in [0.1, 0.5, 1, 2, 4, 8]] \
        + [M.gamma(k) for k in [1.05, 1.5, 3, 8]] + [M.weib(k) for k in [1.05, 1.5, 3]] \
        + [M.asym_lap(l) for l in [1, 3, 30]] + [M.expquad(c) for c in [0.01, 0.3, 3]]
    worst = np.inf
    for X in laws:
        h, T, G, _ = M.input_stats(X)
        s = np.exp(h - 1)
        x = max(1 - s * T, 0)
        m = 1 - G / s
        print("  %-14s G/s=%.6f x=%.5f 1-G/s=%.3e  ratio (1-G/s)/x^2=%s" %
              (X.name, G / s, x, m, "%.3f" % (m / x ** 2) if x > 1e-6 else "inf"))
        assert m >= x * x / 9 - 1e-8 and x <= 1 - 2 / np.e + 1e-9
        if x > 1e-6:
            worst = min(worst, m / x ** 2)
    return worst


def random_profile():
    n = rng.integers(1, 6)
    b = rng.exponential(1.0, n) * rng.choice([0.0, 1.0], n, p=[0.15, 0.85])
    a = b + rng.exponential(0.3, n) * rng.choice([0.0, 1.0], n, p=[0.5, 0.5])  # p(1) = min(a-b) >= 0
    a = a + rng.uniform(0, 2, n) * (b == 0)
    a = np.maximum(a, 1e-3)
    p = np.min(a[:, None] - b[:, None] * U[None, :], axis=0)
    return p


def check_profile(p):
    p = p * np.exp(-np.sum(W * np.log(p)) - 1)  # normalise so h = -int log p = 1
    h = -np.sum(W * np.log(p))
    G = 2 * np.sum(W * U * (1 - U) / p)
    T = 2 * np.sum(W * p)
    x = max(1 - T, 0.0)
    ell = np.log((1 - U) / p)
    res = dict(x=x, defect=1 - G)
    if np.max(np.abs(ell)) < 1e-12:
        return res
    # q: last zero of the nonincreasing ell (ell >= 0 on (0,q), <= 0 on (q,1))
    i = np.argmax(ell < 0)
    q = U[i - 1] + (U[i] - U[i - 1]) * ell[i - 1] / (ell[i - 1] - ell[i]) if i > 0 else 0.0
    lp, lm = np.maximum(ell, 0), np.maximum(-ell, 0)
    A = np.sum(W * lp)
    A2 = np.sum(W * lm)
    P = np.sum(W * 2 * U * lp)
    J = q * A - P
    D = -np.sum(W * 2 * U * ell)
    gain = np.sum(W * 2 * U * (np.exp(lp) - 1))
    loss = np.sum(W * 2 * U * (1 - np.exp(-lm)))
    tol = 1e-8
    checks = {
        "mean0": abs(A - A2) < 1e-7,
        "l0<=1": ell[0] <= 1 + 1e-6,
        "A<=q": A <= q + 1e-6, "A<=1-q": A <= 1 - q + 1e-6, "J>=0": J >= -tol,
        "x<=D": x <= D + tol, "D<=(2-q)A+J": D <= (2 - q) * A + J + tol, "D<=1/2": D <= 0.5 + tol,
        "gain": gain <= q * A + A * A / 2 - J / 2 + tol,
        "loss": loss >= ((A - A * A / 3) if q >= 0.25 else A / 2) - tol,
        "G-identity": abs((1 - G) - (loss - gain)) < 1e-8,
        "claim1": 1 - G >= x * x / 9 - tol,
    }
    res.update(checks=checks, q=q, A=A)
    return res


if __name__ == "__main__":
    print("Part A (named laws, x-space):")
    wa = part_a()
    print("Part B (random decreasing laws via quantile profile):")
    N = 20000
    fails = {}
    worst = np.inf
    for k in range(N):
        r = check_profile(random_profile())
        for name, ok in r.get("checks", {}).items():
            if not ok:
                fails[name] = fails.get(name, 0) + 1
        if r["x"] > 1e-4:
            worst = min(worst, r["defect"] / r["x"] ** 2)
    print("  %d random profiles; failed checks: %s" % (N, fails if fails else "none"))
    print("min (1-G/s)/x^2: part A %.4f, part B %.4f; claimed constant 1/9 = %.4f" % (wa, worst, 1 / 9))
