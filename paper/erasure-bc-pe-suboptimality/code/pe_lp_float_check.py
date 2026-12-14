#!/usr/bin/env python3
"""Optional floating-point cross-check (needs numpy + scipy/HiGHS).  NOT part of any proof.

Solves  max { t : t*R in relaxed PE region }  (Wang's Prop. 3, constraints (6)-(11)) with HiGHS
at the critical vertex R* of each channel in Table II and compares with the certified upper bound
1/(alpha.R*).  Agreement indicates that the closed-form certificate is the LP optimum there.
Also evaluates the relaxed LP along random directions (Wang's experiment) for one channel.
"""
import itertools, random
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pe_dual_certificate as m


def t_relaxed(L, K, R):
    rows = m.wang_relaxed_rows(L, K)
    V = m.all_vars(K) + ['t']
    idx = {v: i for i, v in enumerate(V)}
    A = np.zeros((len(rows), len(V))); b = np.zeros(len(rows))
    for i, (d, r) in enumerate(rows.values()):
        for v, c in d.items():
            if v[0] == 'R':
                A[i, idx['t']] += float(c) * float(R[v[1]])
            else:
                A[i, idx[v]] += float(c)
        b[i] = float(r)
    c = np.zeros(len(V)); c[idx['t']] = -1
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * len(V), method='highs')
    assert res.status == 0
    return -res.fun


def main():
    chans = [[F(1, 5), F(2, 5), F(3, 5), F(4, 5)], [F(17, 20), F(9, 10), F(93, 100), F(97, 100)],
             [F(1, 4), F(9, 10), F(97, 100), F(98, 100)], [F(23, 25), F(197, 200), F(989, 1000), F(991, 1000)]]
    for eps in chans:
        L = m.Law(m.law_indep(eps)); R = m.rstar(L); al = m.check_certificate(L, 4)
        ub = 1 / sum(a * r for a, r in zip(al, R))
        t = t_relaxed(L, 4, R)
        print(f"eps={[str(x) for x in eps]}: HiGHS t = {t:.12f}, certified bound = {float(ub):.12f}, diff = {t - float(ub):.1e}")
    rng = random.Random(1)
    L = m.Law(m.law_indep(chans[0])); worst = 1.0
    for _ in range(200):
        v = np.abs(rng.gauss(0, 1) for _ in range(1)) if False else [abs(rng.gauss(0, 1)) for _ in range(4)]
        tout = min(1 / sum(float(c) * x for c, x in zip(m.a_perm(L, 4, pi), v)) for pi in itertools.permutations(range(4)))
        R = [x * tout for x in v]
        worst = min(worst, t_relaxed(L, 4, R))
    print(f"200 random nonnegative directions at eps=(1/5,2/5,3/5,4/5): min t_relaxed/t_outer = {worst:.12f}")


if __name__ == "__main__":
    main()
