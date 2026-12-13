#!/usr/bin/env python3
"""Exploration: relaxed asymptotic separation LP for asymmetric random bipartite graph channels.

Profile g(a,b) = min(a+h12-h1, b+h12-h2, max(a,b,a+b+h12-h1-h2)) on [0,h1]x[0,h2].
Upper bound on rho_sep: exists (A',B',E') and (A,B,E) in conv{(a,b,g(a,b))} with
  rho(h12-E')        <= min(h1-A, h2-B)
  rho(h12-E'+A')     <= h1,   rho(h12-E'+B') <= h2
  rho(h12-E'+A'+B')  <= min(h1-A, h2-B) + E
Compared against the universal lower bound max(R_priv, R_joint).
"""
import math
import numpy as np
from scipy.optimize import linprog


def R_priv(h1, h2, h12):
    return h12 / (h1 + h2)


def R_joint(h1, h2, h12):
    a = h12 - h2
    b = h12 - h1
    if a <= 1e-15 or b <= 1e-15:
        return 1.0
    return 1 - (a * b * (h1 * b + h2 * a - a * b)) / (h1 * h2 * (a + b) ** 2)


def gprof(a, b, h1, h2, h12):
    return min(a + h12 - h1, b + h12 - h2, max(a, b, a + b + h12 - h1 - h2))


def pts(h1, h2, h12, N=81):
    extra = [h1 + h2 - h12, h12 - h2, h12 - h1, h1 - (h12 - h2), h2 - (h12 - h1)]
    A = np.unique(np.concatenate([np.linspace(0, h1, N), extra]))
    B = np.unique(np.concatenate([np.linspace(0, h2, N), extra]))
    A = A[(A >= 0) & (A <= h1)]
    B = B[(B >= 0) & (B <= h2)]
    return np.array([(a, b, gprof(a, b, h1, h2, h12)) for a in A for b in B])


def feasible(rho, P, h1, h2, h12):
    n = len(P)
    a, b, e = P[:, 0], P[:, 1], P[:, 2]
    z = np.zeros(n)
    A_ub = [np.concatenate([-rho * e, a]), np.concatenate([-rho * e, b]),
            np.concatenate([rho * (a - e), z]), np.concatenate([rho * (b - e), z]),
            np.concatenate([rho * (a + b - e), a - e]), np.concatenate([rho * (a + b - e), b - e])]
    b_ub = [h1 - rho * h12, h2 - rho * h12, h1 - rho * h12, h2 - rho * h12,
            h1 - rho * h12, h2 - rho * h12]
    A_eq = [np.concatenate([np.ones(n), z]), np.concatenate([z, np.ones(n)])]
    r = linprog(np.zeros(2 * n), A_ub=np.array(A_ub), b_ub=b_ub, A_eq=np.array(A_eq),
                b_eq=[1, 1], bounds=(0, None), method="highs")
    return r.status == 0


def ub(h1, h2, h12, N=81):
    P = pts(h1, h2, h12, N)
    if feasible(1.0, P, h1, h2, h12):
        return 1.0
    lo, hi = 0.0, 1.0
    for _ in range(40):
        m = (lo + hi) / 2
        if feasible(m, P, h1, h2, h12):
            lo = m
        else:
            hi = m
    return lo


if __name__ == "__main__":
    for (h1, h2, h12) in [(1, 1, 1.5), (1, 1, 3 - math.sqrt(2)), (1, 0.8, 1.5), (1, 0.6, 1.3),
                          (1, 0.5, 1.2), (1, 0.5, 1.4), (1, 0.3, 1.1), (1, 0.7, 1.6), (1, 0.9, 1.2)]:
        lb = max(R_priv(h1, h2, h12), R_joint(h1, h2, h12))
        u = ub(h1, h2, h12)
        print(f"h=({h1},{h2:.3f},{h12:.4f})  LB={lb:.6f} relaxUB={u:.6f} gap={u - lb:.2e}")
