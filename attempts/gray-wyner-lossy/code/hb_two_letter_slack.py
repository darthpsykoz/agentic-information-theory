"""Slack of non-product common descriptions in the two-letter HB dual at D1 = D2 = 0.05.

Uses hb_two_letter_dual.py.  At the single-letter optimal multipliers
(lam, mu1, mu2) = (0, 0.934, 2.6523) it solves the 2-letter outer LP
  min sum_k w_k Phi2(q_k)  s.t.  sum_k w_k q_k = pi (x) pi,  w >= 0,
reads off the LP dual affine function ell(q) = y . q (ell <= Phi2 on the grid, with equality
on the support), and reports the slack Phi2(q) - ell(q) at grid points far from the product
manifold, measured by |q00 q11 - q01 q10|.  NOT rigorous (grid envelopes).
Usage: python3 hb_two_letter_slack.py [N] [M]
"""
import sys

import numpy as np
from scipy.optimize import linprog

from hb_two_letter_dual import Level, grid2, lower_env

N = int(sys.argv[1]) if len(sys.argv) > 1 else 30
M = int(sys.argv[2]) if len(sys.argv) > 2 else 100
lam, m1, m2 = 0.0, 0.934, 2.6523
# augment with near-product, non-product points: r (x) s + eps * (1, -1, -1, 1)
# (same marginals, small correlation), r, s on a 1-D grid of step 1/40
r = np.linspace(0, 1, 41)
aug = []
for a in r:
    for b in r:
        base = np.array([a * b, a * (1 - b), (1 - a) * b, (1 - a) * (1 - b)])
        for eps in [-0.02, -0.01, -0.005, -0.002, 0.002, 0.005, 0.01, 0.02]:
            q = base + eps * np.array([1, -1, -1, 1])
            if q.min() >= 0:
                aug.append(q)
Q = np.unique(np.round(np.vstack([grid2(N, M), np.array(aug)]), 12), axis=0)
L2 = Level(2, Q)
print(f"|grid| = {len(Q)} (incl. {len(aug)} near-product correlated points)")
c1 = lower_env(L2.Q, -L2.H1 + m1 * L2.e1)
c2 = lower_env(L2.Q, -L2.H2 + m2 * L2.e2)
F = (1 - lam) * L2.H1 + lam * L2.H2 + c1 + c2
res = linprog(F, A_eq=L2.Q.T, b_eq=L2.pi, bounds=(0, None), method="highs")
y = res.eqlin.marginals
slack = F - L2.Q @ y
corr = np.abs(L2.Q[:, 0] * L2.Q[:, 3] - L2.Q[:, 1] * L2.Q[:, 2])
print(f"N={N} M={M}: LP value {res.fun:.6f}, min slack overall {slack.min():.2e}")
for t in [0.0, 1e-3, 0.01, 0.03, 0.05, 0.1, 0.2]:
    sel = corr > t
    k = np.argmin(np.where(sel, slack, np.inf))
    print(f"  |q00 q11 - q01 q10| > {t:<5}: min slack {slack[k]:.5f} at q = {np.round(L2.Q[k], 4)}")
for name, q in [("X_A = X_B", [0.5, 0, 0, 0.5]), ("X_A = 1 - X_B", [0, 0.5, 0.5, 0])]:
    k = np.argmin(np.abs(L2.Q - np.array(q)).sum(1))
    print(f"  {name}: Phi2 = {F[k]:.5f}, ell = {L2.Q[k] @ y:.5f}, slack = {slack[k]:.5f}")
