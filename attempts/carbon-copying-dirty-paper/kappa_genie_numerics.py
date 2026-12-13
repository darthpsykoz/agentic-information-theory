"""Numerics for attempts/carbon-copying-dirty-paper/2026-12-12-claude-opus-5-5-kappa-genie.md

Equal noise N1 = N2 = N.  All rates in bits.
  F(q)          : the codex-new-r1-b profile (upper bound with residual q).
  ub_kappa      : weighted-genie upper bound (Claim 2), minimised over kappa, q, rho on a grid.
  lb_sup        : best rate of a common Gelfand-Pinsker layer U0 = X0 + a1 S1 + a2 S2
                  (exact Gaussian mutual informations, a1, a2 optimised) superposed on
                  time-shared private DPC layers of power Pc; also time sharing alone.
Run:  python3 kappa_genie_numerics.py
"""
import numpy as np
from scipy.optimize import minimize


def F(q, P, N):
    T = P + N
    if q <= N:
        return 0.5 * np.log2((T + q) / (N + q))
    if q < T:
        return 0.5 * np.log2((T + q) / (2 * np.sqrt(N * q)))
    return 0.25 * np.log2(T / N)


def common_layer(P0, Pc, Q1, Q2, N, a1, a2):
    """min_k I(U0;Y_k) - I(U0;S1,S2) with X0 ~ N(0,P0) indep of S, other power Pc as noise."""
    vU = P0 + a1 * a1 * Q1 + a2 * a2 * Q2
    rates = []
    for k in (0, 1):
        vY = P0 + (Q1 if k == 0 else Q2) + Pc + N
        cov = P0 + (a1 * Q1 if k == 0 else a2 * Q2)
        rates.append(0.5 * np.log2(vU * vY / (vU * vY - cov * cov)))
    return min(rates) - 0.5 * np.log2(vU / P0)


def lb_sup(P, Q1, Q2, N, ngrid=41):
    best = 0.25 * np.log2(1 + P / N)  # time sharing
    for Pc in np.linspace(0, P, ngrid):
        P0 = P - Pc
        if P0 <= 1e-12:
            continue

        def f(z):
            return -(common_layer(P0, Pc, Q1, Q2, N, z[0], z[1]) + 0.25 * np.log2(1 + Pc / N))

        for st in [(0.5, 0.5), (0.2, 0.8), (0.8, 0.2), (P0 / (P0 + N), 0), (0, P0 / (P0 + N))]:
            res = minimize(f, st, method='Nelder-Mead',
                           options={'xatol': 1e-10, 'fatol': 1e-12, 'maxiter': 4000})
            best = max(best, -res.fun)
    return best


def kappa_bound(P, N, k, q, rho):
    """Claim 2 bound for genie kappa*S1+S2 (+extra), residual variance q of W, noise corr rho."""
    T = P + N
    pos = (1 + k) ** 2 * (T + k * q) ** 2 / (4 * k)
    den = ((1 + k) ** 2 * q + 2 * N * (1 - rho)) * N * (1 + rho) / 2
    return 0.25 * np.log2(pos / den)


def ub_kappa(P, Q1, Q2, N, nk=121, nq=201, nr=101):
    best = 0.5 * np.log2(1 + P / N)
    for lk in np.linspace(-4, 4, nk):
        k = np.exp(lk)
        qmax = Q1 * Q2 / (k * k * Q1 + Q2)
        for q in np.linspace(1e-9, qmax, nq):
            for rho in np.linspace(-1 + 1e-6, 1, nr):
                best = min(best, kappa_bound(P, N, k, q, rho))
    return best


if __name__ == '__main__':
    print("P Q1 Q2 N | F(d) F(b) F(g) | LB_sup UB_kappa")
    for (P, Q1, Q2, N) in [(1, 1, 1, 1), (13, 12, 12, 1), (3, 1, 3, 1), (10, 2, 20, 1),
                           (10, 1, 50, 1), (5, 0.5, 8, 1), (20, 4, 100, 1), (4, 1, 100, 1)]:
        d = (Q1 + Q2) / 4
        b = Q1 * Q2 / (Q1 + Q2)
        g = np.sqrt(Q1 * Q2) / 2
        print(P, Q1, Q2, N, '|', round(F(d, P, N), 5), round(F(b, P, N), 5), round(F(g, P, N), 5),
              '|', round(lb_sup(P, Q1, Q2, N), 5), round(ub_kappa(P, Q1, Q2, N, nk=41, nq=81, nr=41), 5))
