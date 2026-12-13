#!/usr/bin/env python3
"""
Floating-point (NOT certified) evaluation of earlier lower-bound families at (k, sigma) = (0.2, 5),
used only for the quantitative positioning in Section I and Remark 3 of the manuscript.

 1. Witsenhausen's two-point bound (1968, Thm. 3, in the form restated by Wu and Verdu, CDC 2011,
    eq. (42) with the coupling Y' = -Y):  J* >= E V(|X0|),  V(xi) = min_a [k^2 (a - xi)^2 + h(a)],
    h(a) = a^2 e^{-a^2/2} int phi(y) / cosh(a y) dy  (MSE of estimating +-a from +-a + N(0,1)).
 2. The ceiling sup_xi V(xi): every bound of the form of Wu--Verdu (41)-(42) is an average of V and
    therefore at most sup V (the manuscript proves sup V <= 0.1156 analytically).
 3. The scalar (m = 1) lower bounds of Grover, Park and Sahai (arXiv:1003.0514v1, Thm. 2 and
    Thm. 3 / eq. (7)), with the free parameters (sigma_G^2, L) optimized for each power P.
Usage: python3 prior_bounds_float.py      (about 3-4 minutes)
"""
import numpy as np
from scipy.stats import chi2
from scipy.optimize import minimize

k2, s2 = 0.04, 25.0
sig = np.sqrt(s2)

# ---- 1-2. two-point bounds ----
y = np.linspace(-12, 12, 240001); phi = np.exp(-y * y / 2) / np.sqrt(2 * np.pi)
def h(a):
    return a * a * np.exp(-a * a / 2) * np.trapezoid(phi / np.cosh(np.minimum(a * y, 700)), y)
ag = np.linspace(0, 45, 9001); hg = np.array([h(a) for a in ag])
xi = np.linspace(0, 40, 4001)
V = np.array([np.min(k2 * (x - ag) ** 2 + hg) for x in xi])
dens = 2 * np.exp(-xi ** 2 / (2 * s2)) / (sig * np.sqrt(2 * np.pi))
print('Witsenhausen two-point bound   ~ %.5f' % np.trapezoid(V * dens, xi))
print('ceiling sup_xi V(xi)           ~ %.5f (at xi = %.3f)' % (V.max(), xi[V.argmax()]))

# ---- 3. Grover-Park-Sahai, m = 1 ----
m = 1
def thm2(P):
    kap = s2 / (s2 + P + 2 * sig * np.sqrt(P) + 1)
    return max(np.sqrt(kap) - np.sqrt(P), 0) ** 2
def eta(P, sG2, L):
    cm = 1.0 / chi2.cdf(m * L * L, m)
    dm = chi2.cdf(m * L * L, m + 2) / chi2.cdf(m * L * L, m)
    kap2 = s2 * sG2 / (cm ** (2.0 / m) * np.exp(1 - dm) * ((sig + np.sqrt(P)) ** 2 + dm * sG2))
    return np.sqrt(sG2) ** m / cm * np.exp(-m * L * L * (sG2 - 1) / 2) * max(np.sqrt(kap2) - np.sqrt(P), 0) ** 2
def best_eta(P):
    b = 0.0
    for a0 in [0.1, 1, 5, 20]:
        for l0 in [0.5, 1, 2, 3]:
            r = minimize(lambda z: -eta(P, 1 + np.exp(z[0]), np.exp(z[1])), [np.log(a0), np.log(l0)],
                         method='Nelder-Mead', options=dict(xatol=1e-9, fatol=1e-12, maxiter=4000))
            b = max(b, -r.fun)
    return b
Ps = np.concatenate([np.linspace(0, 2, 201), np.linspace(2.1, 30, 280)])
v2 = [k2 * P + thm2(P) for P in Ps]
i = int(np.argmin(v2)); print('Grover-Park-Sahai Thm 2 (m=1) ~ %.5f (P = %.3f)' % (v2[i], Ps[i]))
Ps3 = np.linspace(0.3, 1.2, 91)
v3 = [k2 * P + best_eta(P) for P in Ps3]
i = int(np.argmin(v3)); print('Grover-Park-Sahai Thm 3 (m=1) ~ %.5f (P = %.3f)' % (v3[i], Ps3[i]))
