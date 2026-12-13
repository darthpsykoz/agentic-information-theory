"""Berger-Tung OUTER bound (short Markov chains U1-X1-X2, U2-X2-X1) for DSBS(p) at small D,
2026-12-12 claude-opus-5-5.

For FIXED auxiliary alphabets and FIXED reconstruction tables g1,g2 the outer-bound sum-rate
problem  min I(X1X2;U1U2)  s.t. short chains, E d_j <= D  is a convex program in the joint
law Q(x,u) (relative entropy against P(x) x Q_U(u), affine constraints).  Any feasible
point is an *upper* estimate of the outer-bound minimum (all alphabets / decoders), so this
script can only show that the outer bound is LOW; it certifies nothing from below.

usage: python3 hires_outer_cvx.py p D family
  family 'id2'  : U_j binary, Xhat_j = U_j
  family 'flag' : U_j = (a_j, f_j) in {0,1}^2, Xhat_j = a_j XOR (f_1 AND f_2)
  family 'rand' : U_j in {0..3}, 30 random decoder tables (seeded), best reported
"""
import sys, itertools
import numpy as np
import cvxpy as cp


def h(x):
    x = min(max(x, 1e-300), 1 - 1e-16)
    return -(x * np.log2(x) + (1 - x) * np.log2(1 - x))


def solve(p, D, k1, k2, g1, g2):
    xs = list(itertools.product([0, 1], [0, 1]))
    Px = np.array([(1 - p) / 2 if a == b else p / 2 for a, b in xs])
    us = list(itertools.product(range(k1), range(k2)))
    nU = len(us)
    Q = cp.Variable((4, nU), nonneg=True)
    QU = cp.sum(Q, axis=0)
    ref = cp.reshape(Px, (4, 1), order='F') @ cp.reshape(QU, (1, nU), order='F')
    obj = cp.sum(cp.rel_entr(Q, ref)) / np.log(2)
    cons = [cp.sum(Q, axis=1) == Px]
    # short chains: P(u1 | x1, x2) independent of x2, P(u2 | x1, x2) independent of x1
    for u1 in range(k1):
        cols = [j for j, u in enumerate(us) if u[0] == u1]
        for x1 in [0, 1]:
            i0, i1 = xs.index((x1, 0)), xs.index((x1, 1))
            cons.append(cp.sum(Q[i0, cols]) / Px[i0] == cp.sum(Q[i1, cols]) / Px[i1])
    for u2 in range(k2):
        cols = [j for j, u in enumerate(us) if u[1] == u2]
        for x2 in [0, 1]:
            i0, i1 = xs.index((0, x2)), xs.index((1, x2))
            cons.append(cp.sum(Q[i0, cols]) / Px[i0] == cp.sum(Q[i1, cols]) / Px[i1])
    d1 = np.array([[1.0 if x[0] != g1(u) else 0.0 for u in us] for x in xs])
    d2 = np.array([[1.0 if x[1] != g2(u) else 0.0 for u in us] for x in xs])
    cons += [cp.sum(cp.multiply(Q, d1)) <= D, cp.sum(cp.multiply(Q, d2)) <= D]
    prob = cp.Problem(cp.Minimize(obj), cons)
    prob.solve(solver='CLARABEL')
    viol = max([float(np.max(np.abs(c.violation()))) for c in cons] + [0.0])
    Qv = np.maximum(Q.value, 0)
    qu = Qv.sum(0)
    m = Qv > 1e-300
    Iex = float((Qv[m] * np.log2(Qv[m] / (Px[:, None] * qu[None, :])[m])).sum())
    solve.last = (viol, Iex)
    return prob.value


def main():
    p = float(sys.argv[1]); D = float(sys.argv[2]); fam = sys.argv[3]
    slb = 1 + h(p) - 2 * h(D)
    q = 2 * D * (1 - D)
    bsc = 1 + h(p * (1 - q) + (1 - p) * q) - 2 * h(D)
    if fam == 'id2':
        v = solve(p, D, 2, 2, lambda u: u[0], lambda u: u[1])
    elif fam == 'flag':
        g1 = lambda u: (u[0] // 2) ^ ((u[0] % 2) & (u[1] % 2))
        g2 = lambda u: (u[1] // 2) ^ ((u[0] % 2) & (u[1] % 2))
        v = solve(p, D, 4, 4, g1, g2)
    else:
        rng = np.random.default_rng(0); v = np.inf
        for _ in range(30):
            T1 = rng.integers(0, 2, (4, 4)); T2 = rng.integers(0, 2, (4, 4))
            try:
                val = solve(p, D, 4, 4, lambda u: T1[u], lambda u: T2[u])
            except Exception:
                continue
            if val is not None and val < v:
                v = val
    if fam != 'rand':
        print(f"  max constraint violation {solve.last[0]:.2e}, I recomputed from Q = {solve.last[1]:.9f}")
    print(f"p={p} D={D} fam={fam}: SLB={slb:.7f} BSC-BT={bsc:.7f} outer(fixed g)={v:.7f}"
          f"  (BSC-SLB)/D={(bsc - slb) / D:.4f}  (outer-SLB)/D={(v - slb) / D:.4f}")


if __name__ == '__main__':
    main()
