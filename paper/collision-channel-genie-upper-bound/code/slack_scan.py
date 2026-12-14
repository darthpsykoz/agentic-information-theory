#!/usr/bin/env python3
"""Pointwise floating-point evaluation of S_beta for conditions (F), (G1), (G2) of the c = 0.551
certificate on fine grids (Remark 2 of the paper: location and size of the smallest slack).
Not part of the proof; plain double precision, numerically stable p2 for small arguments."""
import math
from math import comb, exp, expm1
import numpy as np
c, beta, rho = 0.551, 0.465, 0.35
P1 = [208046, 1327287, -4721640, 13254743, -20487310, 23535318, -19859705, 13865768,
      -7026116, 3146124, -428456, 546119, 449000]
P2 = [550429, 507553, 572088, 903789, -824382, 2463843, -1999893, 2774238,
      -1202521, 1480203, 243576, 721813, 655813]
def bern(cf, s): n = len(cf) - 1; return sum(cf[k] / 1e6 * comb(n, k) * s**k * (1 - s)**(n - k) for k in range(n + 1))
psi1 = lambda u: bern(P1, exp(-rho * u)); psi2 = lambda u: bern(P2, exp(-rho * u))
p1 = lambda x: -expm1(-x)
def p2(x):
    if x < 0.1: return exp(-x) * x * x * sum(x**k / math.factorial(k + 2) for k in range(12))
    return 1 - (1 + x) * exp(-x)
th = lambda a: a / expm1(a)
phi = lambda x: -expm1(-x) / x
def m(y): return 1.0 if y >= 1 else y * (1 - math.log(y))
def S(A, B, C): return A - C * m(B / (beta * C))
def F(x): return S(x * exp(-x) + p2(x) * psi2(x), p1(x) * (c - psi1(x)), c)
def G1(a, b):
    u = a + b; t = th(a); K = t * p1(b) * (psi1(b) - psi1(u)) / a if b > 0 else 0.0
    C = c * (1 + t * beta * phi(beta * a / p1(b))) if b > 0 else c
    return S(K + t + (1 - t) * psi2(a) - psi1(u), c - K - psi1(a) + psi1(u), C)
def G2(d, r):
    w = d + r; den = d * exp(-d) * p1(r) + p2(d); eta = d * exp(-d) * p1(r) / den
    k2 = exp(-d) * p2(r) * (psi2(r) - psi2(w)) / den
    A = k2 + eta * (1 + psi1(r)) + (1 - eta) * psi2(d) - psi2(w)
    B = c - k2 - eta * (1 - c + psi1(r)) - (1 - eta) * psi2(d) + psi2(w)
    C = c * (1 + eta * beta * phi(beta * d * p1(r) / p2(r)))
    return S(A, B, C)
L = lambda lo, hi, n: np.exp(np.linspace(math.log(lo), math.log(hi), n))
print("(F)  max S over x in [1e-3,200]: %.3e at x=%.4f" % max((F(x), x) for x in L(1e-3, 200, 4000)))
print("(F)  S at x=300 (limit psi2(inf)-c): %.4e" % F(300.0))
print("(G1) max S over a in [1e-3,40], b in [1e-3,1000]: %.3e at a=%.4f b=%.1f" %
      max((G1(a, b), a, b) for a in L(1e-3, 40, 250) for b in L(1e-3, 1000, 250)))
for d in (1e-4, 1e-6):
    print("(G2) d=%g: max S over r in [5,20]: %.3e at r=%.2f" % ((d,) + max((G2(d, r), r) for r in np.linspace(5, 20, 1501))))
print("(G2) max S over d in [1e-3,40], r in [1e-3,200]: %.3e at d=%.4f r=%.3f" %
      max((G2(d, r), d, r) for d in L(1e-3, 40, 250) for r in L(1e-3, 200, 250)))
# local refinement (scipy Nelder-Mead) of the two smallest-slack locations
from scipy.optimize import minimize
r = minimize(lambda v: -F(v[0]), [0.109], method='Nelder-Mead', options=dict(xatol=1e-9, fatol=1e-13))
print("(F)  refined: S = %.3e at x=%.4f" % (-r.fun, r.x[0]))
g = max((G1(a, b), a, b) for a in np.linspace(0.005, 0.1, 96) for b in np.linspace(3, 10, 141))
r = minimize(lambda v: -G1(v[0], v[1]), [g[1], g[2]], method='Nelder-Mead', options=dict(xatol=1e-9, fatol=1e-13))
print("(G1) refined: S = %.3e at a=%.4f b=%.3f" % (-r.fun, r.x[0], r.x[1]))
