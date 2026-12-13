"""Exact finite-n sanity check of the coupling change of measure (Claim 1, step (c)).

For random passive-noisy-feedback encoders with M messages and blocklength n,
enumerate every trajectory (L1, L2, Y^n, Z1^n, Z2^n) under the auxiliary law Q
built from the optimized per-step couplings, and verify exactly that
    E_Q[1{g(Y^n) != L_h} exp(-D_h)] = P_e   (h = 1, 2)       (change of measure)
    2 P_e >= E_Q[exp(-max(D1, D2))]                           (the converse inequality)
    E_Q[fraction of disagreements] <= f_M
where g is the ML decoder and P_e its true average error probability.

Usage: python3 check_change_of_measure.py   (p=0.1, q=0.2, M=3, n=5, mu=0.13, 5 seeds)
"""
import itertools
import math
import random

import numpy as np

from coupling_converse import p_true, repaired_cost, solve

p, q, M, n, mu = 0.1, 0.2, 3, 5, 0.13
S = [1, -1]

_, Qe = repaired_cost(p, q, mu, solve(p, q, mu, True), True)    # x=(+1,+1)
_, Qn = repaired_cost(p, q, mu, solve(p, q, mu, False), False)  # x=(+1,-1)
I = {1: 0, -1: 1}


def qtab(x1, x2):
    """Q(y,z1,z2) for the current inputs, via sign mirror (-y,-z1,-z2)."""
    base = Qe if x1 == x2 else Qn
    if x1 == 1:
        return lambda y, z1, z2: base[I[y], I[z1], I[z2]]
    return lambda y, z1, z2: base[I[-y], I[-z1], I[-z2]]


def qmarg(x1, x2, h):
    t = qtab(x1, x2)
    if h == 1:
        return lambda y, z: sum(t(y, z, w) for w in S)
    return lambda y, z: sum(t(y, w, z) for w in S)


def ptrue(x, y, z):
    return p_true(p, q, x)[I[y], I[z]]


def run(seed):
    rnd = random.Random(seed)
    enc = {}  # enc[(m, zhist)] -> x

    def f(m, zh):
        if (m, zh) not in enc:
            enc[(m, zh)] = rnd.choice(S)
        return enc[(m, zh)]

    # true output law P(y^n | m)
    Py = [dict() for _ in range(M)]
    for m in range(M):
        for zs in itertools.product(S, repeat=n):
            for ys in itertools.product(S, repeat=n):
                pr = 1.0
                for t in range(n):
                    pr *= ptrue(f(m, zs[:t]), ys[t], zs[t])
                Py[m][ys] = Py[m].get(ys, 0) + pr
    dec = {ys: max(range(M), key=lambda m: Py[m][ys]) for ys in Py[0]}
    Pe = sum(Py[m][ys] for m in range(M) for ys in Py[m] if dec[ys] != m) / M

    lhs1 = lhs2 = rhs = disagree = 0.0
    pairs = [(a, b) for a in range(M) for b in range(M) if a != b]
    for (m1, m2) in pairs:
        w0 = 1 / len(pairs)
        stack = [((), (), (), 0.0, 0.0, w0, 0)]
        while stack:
            ys, z1s, z2s, D1, D2, w, dis = stack.pop()
            t = len(ys)
            if t == n:
                e1 = dec[ys] != m1
                e2 = dec[ys] != m2
                lhs1 += w * e1 * math.exp(-D1)
                lhs2 += w * e2 * math.exp(-D2)
                rhs += w * math.exp(-max(D1, D2))
                disagree += w * dis / n
                continue
            x1, x2 = f(m1, z1s), f(m2, z2s)
            tab, q1, q2 = qtab(x1, x2), qmarg(x1, x2, 1), qmarg(x1, x2, 2)
            for y in S:
                for a in S:
                    for b in S:
                        qq = tab(y, a, b)
                        if qq <= 0:
                            continue
                        stack.append((ys + (y,), z1s + (a,), z2s + (b,),
                                      D1 + math.log(q1(y, a) / ptrue(x1, y, a)),
                                      D2 + math.log(q2(y, b) / ptrue(x2, y, b)),
                                      w * qq, dis + (x1 != x2)))
    return Pe, lhs1, lhs2, rhs, disagree


if __name__ == "__main__":
    for seed in range(5):
        Pe, l1, l2, rhs, dis = run(seed)
        print(f"seed {seed}: Pe={Pe:.6e}  E_Q[1err1 e^-D1]={l1:.6e}  E_Q[1err2 e^-D2]={l2:.6e}  "
              f"E_Q e^-max/2={rhs/2:.6e}  ok={2*Pe >= rhs - 1e-12}  disagree={dis:.4f} (<= 2/3)")
