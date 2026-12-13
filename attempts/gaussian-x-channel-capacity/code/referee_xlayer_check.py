"""Referee: Claim 3's layered X-channel family (x_layered_colgen.py constraint system) is covered by the
SAME certificate as Claim 1. Dual vertex: S1={V1,U2,K2} at rx1 plus S2={V2,U1,K1} at rx2 covers each of
the six layer rates once, and gives per phase
  2ln2*(sum rate) <= ln(1+x+a y+a(w+k2)) - ln(1+a y) + ln(1+y+a x+a(u+k1)) - ln(1+a x),
which after subtracting lam*(total power) and maximising over u+k1, w+k2 is <= G*(x,y).
This script (floating point) (i) checks the dual-vertex inequality phase by phase, and (ii) runs random
multi-phase X-layered schemes through the exact LP of x_layered_colgen.py and reports max(sum - C(2P)).
Usage: python3 referee_xlayer_check.py"""
import numpy as np, itertools
from scipy.optimize import linprog
import x_layered_colgen as X
al, P = 0.5, 10.0; a = al * al; lam = 1 / (1 + 2 * P)
rng = np.random.default_rng(7)
k1 = [k for k, (j, S, nz) in enumerate(X.subsets) if j == 0 and set(S) == {0, 4, 5}][0]
k2 = [k for k, (j, S, nz) in enumerate(X.subsets) if j == 1 and set(S) == {3, 1, 2}][0]
y = np.zeros(len(X.subsets)); y[k1] = y[k2] = 1
assert np.all(X.A.T @ y >= 1 - 1e-12)  # dual feasibility: covers every rate variable
worst_phase = -1e9
for _ in range(200000):
    pw = rng.exponential(rng.choice([1, 5, 20]), 6) * (rng.random(6) < 0.7)
    lhs = 2 * np.log(2) * (y @ X.rvec(al, pw)) - lam * pw.sum()
    x_, u_, c1_, y_, w_, c2_ = pw
    m = a / lam
    phi = lambda s: np.log(s) if s >= m else np.log(m) - 1 + s / m
    Gs = phi(1 + x_ + a * y_) - np.log(1 + a * y_) + phi(1 + y_ + a * x_) - np.log(1 + a * x_) - lam * (x_ + y_)
    worst_phase = max(worst_phase, lhs - Gs)
print("max over random phases of [dual-vertex value - G*(x,y)] (should be <= 0):", worst_phase)
worst = -1e9
for _ in range(3000):
    k = rng.integers(2, 5); pr = rng.dirichlet(np.ones(k))
    cols = rng.exponential(rng.choice([1, 5, 20]), (k, 6)) * (rng.random((k, 6)) < 0.6)
    t1 = pr @ cols[:, :3].sum(1); t2 = pr @ cols[:, 3:].sum(1)
    if t1 > 0: cols[:, :3] *= P / t1
    if t2 > 0: cols[:, 3:] *= P / t2
    b = sum(p * X.rvec(al, c) for p, c in zip(pr, cols))
    r = linprog(-np.ones(6), A_ub=X.A, b_ub=b, bounds=[(0, None)] * 6, method='highs')
    worst = max(worst, -r.fun - X.C(2 * P))
print("random X-layered schemes: max(sum - C(2P)) =", worst)
