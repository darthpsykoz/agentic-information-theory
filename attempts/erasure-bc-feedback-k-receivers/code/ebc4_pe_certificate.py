"""Exact rational certificate that gemini's critical vertex R*(eps) is NOT in Wang's (2012) PE inner
bound for ANY cardinality-compatible ordering (nor in the convex hull of Corollary 1).

Method: LP duality on the ordering-free relaxation (constraints (8)-(11) of Prop. 3; see
ebc4_wang_pe_lp.py).  Primal: max t s.t. A z <= b, z >= 0, where b = e_0 (only row (8) has rhs 1).
A vector y >= 0 with A^T y >= e_t (componentwise, exact Fractions) proves t <= b^T y = y_0 < 1.
The float dual from HiGHS is rationalized and repaired exactly:
  * a w-column with negative reduced value is fixed by raising the dual of its (9)-row,
  * x-columns are then fixed by raising y_0 (row (8) has coefficient +1 on every x_S),
  * finally y is divided by its t-column value so that the t-column is >= 1.
All checks below are exact rational arithmetic.  Also prints gemini's Claim-2 functional T1+T2^Sh."""
import numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from ebc4_common import law_indep, law_er, rstar_exact, gemini_T1T2, subsets, fs
from ebc4_wang_pe_lp import build_rows, to_dense


def certify(pr, K, R, den=10 ** 9):
    var, rows = build_rows(pr, K, R, order=None)          # exact Fraction coefficients
    n, m = len(var), len(rows)
    A, b = to_dense(var, rows)
    c = np.zeros(n); c[var['t']] = -1
    res = linprog(c, A_ub=A, b_ub=b, bounds=[(0, None)] * n, method='highs')
    tf = -res.fun
    y = [F(v).limit_denominator(den) if v > 1e-14 else F(0) for v in -res.ineqlin.marginals]
    inv = {v: k for k, v in var.items()}
    row9 = {}; idx = 1
    for T in subsets(range(K)):
        for k in T:
            row9[(T, k)] = idx; idx += 1
    def colvals():
        col = [F(0)] * n
        for i, (d, r) in enumerate(rows):
            if y[i]:
                for j, cc in d.items():
                    col[j] += cc * y[i]
        return col
    col = colvals()
    for j in range(n):
        key = inv[j]
        if key != 't' and key[0] == 'w' and col[j] < 0:
            _, k, S, T = key
            y[row9[(T | {k}, k)]] += -col[j]
    col = colvals()
    y[0] += max([-col[j] for j in range(n) if inv[j] != 't' and inv[j][0] == 'x' and col[j] < 0], default=F(0))
    col = colvals()
    s = col[var['t']]
    assert s > 0
    y = [v / s for v in y]
    col = colvals()
    # exact verification
    assert all(v >= 0 for v in y)
    assert all(col[j] >= (1 if inv[j] == 't' else 0) for j in range(n))
    bound = sum(y[i] * rows[i][1] for i in range(m))
    return tf, bound, y


if __name__ == '__main__':
    cases = [
        ('indep eps=(1/5,2/5,3/5,4/5)', law_indep((F(1, 5), F(2, 5), F(3, 5), F(4, 5)))),
        ('indep eps=(17/20,9/10,93/100,97/100)', law_indep((F(17, 20), F(9, 10), F(93, 100), F(97, 100)))),
        ('indep eps=(1/4,9/10,97/100,98/100)', law_indep((F(1, 4), F(9, 10), F(97, 100), F(98, 100)))),
        ('indep eps=(23/25,197/200,989/1000,991/1000)', law_indep((F(23, 25), F(197, 200), F(989, 1000), F(991, 1000)))),
        ('indep eps=(984/1000,997/1000,998/1000,998/1000)', law_indep((F(984, 1000), F(997, 1000), F(998, 1000), F(998, 1000)))),
        ('exclusive-reception q=(16,3,2,2)/23', law_er((F(16, 23), F(3, 23), F(2, 23), F(2, 23)))),
    ]
    for name, pr in cases:
        R, mx = rstar_exact(pr)
        assert mx == 1 and all(r > 0 for r in R)   # R* lies on the permutation outer bound (exact)
        tf, bound, y = certify(pr, 4, R)
        maxden = max(v.denominator for v in y)
        print(f'{name}\n   R* = {[float(r) for r in R]}\n   HiGHS t_PE = {tf:.15f}; EXACT certified t_PE <= {float(bound):.15f}'
              f'  => PE deficiency >= {float(1 - bound):.6%}  (bound = Fraction with {len(str(bound.denominator))}-digit denominator;'
              f' max dual denominator {len(str(maxden))} digits)\n   gemini T1+T2^Sh(R*) = {float(gemini_T1T2(pr, R)):.10f}')
