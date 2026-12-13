"""Optimized two-encoder coupling converse for the BSC(p) with passive BSC(q) feedback.

All exponents are in nats.  For an echo-bias parameter mu in [0, 1] and an
agreement pattern (x1, x2) in {(+1,+1), (+1,-1)}, we search for a joint law Q on
(Y, Z1, Z2) in {+-1}^3 whose (Z1, Z2) marginal is the product g_{x1} x g_{x2},
g_x(z) = (1 + mu*x*z)/2, minimizing max_h D(Q_{Y,Z_h} || P_{x_h}), where
P_x(y, z) = W(y|x) F(z|y) is the true (forward output, echo) law.

The convex program is solved with CVXPY/Clarabel.  The solver output is then
*repaired* to an exactly feasible law (keep Q(y | z1, z2), reimpose the product
marginal), and the costs reported are those of the repaired law.  Any feasible
law yields a valid converse (Claim 1 of the attempt file), so solver accuracy
only affects tightness, not validity.  Floating-point evaluation of the final
divergences is accurate to ~1e-14; reported bounds are rounded UP at 1e-6.

Usage:  python3 coupling_converse.py [p]      (default p = 0.1)
"""
import math
import sys

import cvxpy as cp
import numpy as np
from scipy.optimize import minimize_scalar

S = [1, -1]


def p_true(p, q, x):
    P = np.zeros((2, 2))
    for i, y in enumerate(S):
        for j, z in enumerate(S):
            P[i, j] = ((1 - p) if y == x else p) * ((1 - q) if z == y else q)
    return P


def g(mu, x):
    return np.array([(1 + mu * x * s) / 2 for s in S])


def solve(p, q, mu, agree):
    x1, x2 = (1, 1) if agree else (1, -1)
    Q = cp.Variable(8, nonneg=True)

    def idx(i, j, k):
        return 4 * i + 2 * j + k

    g1, g2 = g(mu, x1), g(mu, x2)
    cons = [Q[idx(0, j, k)] + Q[idx(1, j, k)] == g1[j] * g2[k]
            for j in range(2) for k in range(2)]
    P1, P2 = p_true(p, q, x1), p_true(p, q, x2)
    m1 = [Q[idx(i, j, 0)] + Q[idx(i, j, 1)] for i in range(2) for j in range(2)]
    m2 = [Q[idx(i, 0, k)] + Q[idx(i, 1, k)] for i in range(2) for k in range(2)]
    t = cp.Variable()
    d1 = sum(cp.rel_entr(m1[2 * i + j], P1[i, j]) for i in range(2) for j in range(2))
    d2 = sum(cp.rel_entr(m2[2 * i + k], P2[i, k]) for i in range(2) for k in range(2))
    cp.Problem(cp.Minimize(t), cons + [d1 <= t, d2 <= t]).solve(solver="CLARABEL")
    return np.maximum(Q.value, 0)


def repaired_cost(p, q, mu, Qv, agree):
    """Exactly feasible repair of a solver law and its cost max_h D_h."""
    x1, x2 = (1, 1) if agree else (1, -1)
    Qv = Qv.reshape(2, 2, 2) + 1e-300
    g1, g2 = g(mu, x1), g(mu, x2)
    R = np.zeros((2, 2, 2))
    for j in range(2):
        for k in range(2):
            c = Qv[:, j, k] / Qv[:, j, k].sum()
            R[:, j, k] = c * g1[j] * g2[k]
    P1, P2 = p_true(p, q, x1), p_true(p, q, x2)
    m1, m2 = R.sum(axis=2), R.sum(axis=1)

    def D(m, P):
        return sum(m[i, j] * math.log(m[i, j] / P[i, j])
                   for i in range(2) for j in range(2) if m[i, j] > 0)

    return max(D(m1, P1), D(m2, P2)), R


def phi(p, q, mu, f):
    ce, _ = repaired_cost(p, q, mu, solve(p, q, mu, True), True)
    cn, _ = repaired_cost(p, q, mu, solve(p, q, mu, False), False)
    return max(ce, (1 - f) * ce + f * cn), ce, cn


def U(p, q, f):
    """min over mu of the coupling bound with disagreement budget f."""
    r, a = 1 - 2 * q, 1 - 2 * p
    res = minimize_scalar(lambda mu: phi(p, q, mu, f)[0], bounds=(0.0, 1.0),
                          method="bounded", options={"xatol": 1e-7})
    v, ce, cn = phi(p, q, res.x, f)
    return v, res.x, ce, cn


def up(x):
    return math.ceil(x * 1e6) / 1e6


if __name__ == "__main__":
    p = float(sys.argv[1]) if len(sys.argv) > 1 else 0.1
    a = 1 - 2 * p
    B = -math.log(2 * math.sqrt(p * (1 - p)))
    F3 = -math.log(p ** (1 / 3) * (1 - p) ** (2 / 3) + p ** (2 / 3) * (1 - p) ** (1 / 3))
    print(f"p={p}  B/2={B/2:.6f}  2B/3={2*B/3:.6f}  F3(noiseless zero-rate)={F3:.6f}")
    print("q      r      LB(codex C1) UB(codex C2) U_inf     mu*     c_=      c_!=     U_3")
    for q in [0.45, 0.4, 0.375, 0.35, 0.3, 0.25, 0.2, 0.15, 0.1, 0.05, 0.02, 0.01]:
        r = 1 - 2 * q
        s = a * r / 2
        L = s * s / 2
        v, mu, ce, cn = U(p, q, 0.5)
        v3, _, _, _ = U(p, q, 2 / 3)
        lb = B / 2 + L / (1 + 5 * math.pi * L / B)
        cdx = B / 2 + L / (1 - (r + s) ** 2) if r <= 0.25 else float("nan")
        print(f"{q:<6} {r:.3f}  {lb:.6f}     {cdx:.6f}     {up(v):.6f}  {mu:.4f}  "
              f"{ce:.5f}  {cn:.5f}  {up(v3):.6f}")
