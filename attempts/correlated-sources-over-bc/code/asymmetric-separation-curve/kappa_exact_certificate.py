#!/usr/bin/env python3
"""Exact-rational primal and dual certificates that kappa(1, 3/5, 13/10) = 251/302,
while the closed form of the 2026-12-06 attempt gives max(R_priv, R_joint) = 1643/2000.

LP (variables x = nu0..nu3, mu0..mu3, s1, s2, p1, p2 >= 0):
   maximize nu0+nu1+nu2+nu3  s.t.  A x <= 0,  mu0+mu1+mu2+mu3 = 1.
Primal certificate: explicit rational x, checked exactly.
Dual certificate: y >= 0 (rows of A) and z with  A^T y + z * 1_mu >= c  componentwise; then
every feasible x has c.x <= y.(A x) + z * 1_mu.x <= z.  Checked exactly with z = 251/302.
"""
from fractions import Fraction as F

h1, h2, h12 = F(1), F(3, 5), F(13, 10)
al, be, I = h12 - h2, h12 - h1, h1 + h2 - h12
NV = 12


def e(i):
    v = [F(0)] * NV
    v[i] = F(1)
    return v


def lin(*terms):
    v = [F(0)] * NV
    for coef, vec in terms:
        for k in range(NV):
            v[k] += coef * vec[k]
    return v


D0 = lin((h1, e(1)), (h2, e(2)), (h12, e(3)))
D1 = lin((h1, e(0)), (al, e(2)))
D2 = lin((h2, e(0)), (be, e(1)))
A = [lin((1, D0), (1, e(8)), (1, e(9)), (-h1, e(5)), (-I, e(6)), (-h1, e(7))),
     lin((1, D0), (1, e(8)), (1, e(9)), (-I, e(5)), (-h2, e(6)), (-h2, e(7))),
     lin((1, D1), (-1, e(8)), (-1, e(10)), (-al, e(6))),
     lin((1, D2), (-1, e(9)), (-1, e(11)), (-be, e(5))),
     lin((1, e(10)), (-h1, e(4))), lin((1, e(11)), (-h2, e(4))),
     lin((1, e(10)), (1, e(11)), (-h12, e(4)))]
c = [F(1)] * 4 + [F(0)] * 8
one_mu = [F(0)] * 4 + [F(1)] * 4 + [F(0)] * 4

# primal: the blend vertex
den = h1 * h2 * (al + be) - al * al * be
t = al * h1 * I / den
mu2, mu1 = t, t * be / al
mu0 = 1 - mu1 - mu2
nu0, nu2 = be * (1 - t) / h2, t * (be * I + al * h2) / (al * h2)
x = [nu0, F(0), nu2, F(0), mu0, mu1, mu2, F(0), F(0), F(0), mu0 * h1, mu0 * be]
assert all(v >= 0 for v in x)
assert sum(one_mu[k] * x[k] for k in range(NV)) == 1
for row in A:
    assert sum(row[k] * x[k] for k in range(NV)) <= 0
val = sum(c[k] * x[k] for k in range(NV))
print("primal value (exact):", val, float(val))
assert val == F(251, 302)

# dual: solve numerically, rationalize, verify exactly
import numpy as np  # noqa: E402
from scipy.optimize import linprog  # noqa: E402

Af = np.array([[float(v) for v in row] for row in A])
res = linprog(-np.array([float(v) for v in c]), A_ub=Af, b_ub=np.zeros(len(A)),
              A_eq=np.array([[float(v) for v in one_mu]]), b_eq=[1], bounds=(0, None), method="highs")
y = [F(-m).limit_denominator(10**6) for m in res.ineqlin.marginals]
z = F(251, 302)
assert all(v >= 0 for v in y)
for k in range(NV):
    lhs = sum(A[i][k] * y[i] for i in range(len(A))) + z * one_mu[k]
    assert lhs >= c[k], (k, lhs, c[k])
print("dual multipliers y (exact):", [str(v) for v in y])
print("dual certificate verified: kappa(1, 3/5, 13/10) <= 251/302")

Rp = h12 / (h1 + h2)
Rj = 1 - (al * be * (h1 * be + h2 * al - al * be)) / (h1 * h2 * (al + be) ** 2)
print("R_priv =", Rp, " R_joint =", Rj, " closed form =", max(Rp, Rj))
print("kappa - closed form =", z - max(Rp, Rj), "=", float(z - max(Rp, Rj)))
assert z > max(Rp, Rj)
