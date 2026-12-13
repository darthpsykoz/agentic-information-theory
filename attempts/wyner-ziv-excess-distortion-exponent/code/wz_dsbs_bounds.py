"""Bounds on the Wyner-Ziv excess-distortion exponent of the DSBS(p), Hamming distortion D.

All logs base 2.  Notation as in 2026-12-12-claude-opus-5-5-translate-codes-sandwich.md
(claim numbers below refer to that file).
  a = 0.5 ln((1-p)/p),  B = log2 cosh a = d_b(1/2 || p),  R0 = 1 - h(D).

Upper bounds (on limsup exponent):
  U        = B - log2 cosh(a(1-2D)/3)                      (prior attempt, Claim 1, R <= R0)
  LPbound  = B * max(4D, delta_LP(R0 - R))                 (this attempt, Claim 3; MRRW-1)
  E_out    >= d_b(q_R || p),  D*q_R = u,  h(u) = R + h(D)  (lower bound on Kelly-Wagner outer bound)
Lower bound (on liminf exponent), this attempt, Claim 5 (averaged cells; E_bal below is the
balanced-cell refinement, also Claim 5):
  E_trans(R,D) = sup_{D' in (0,D]} min_{omega, mu} [ F(omega,mu) + (h(D') - nu(omega,mu))^+ - (rho + h(omega) - 1) ],
  rho = 1 - h(D') - R (limit from above), omega in [dGV(rho), 1 - dGV(rho)], 0 <= mu <= min(D', omega).
Floating point only; grid minima over (omega, mu) OVER-estimate the min, so the printed lower-bound
values are not certified.  The high-precision checks are in certify.py.
"""
import numpy as np
from math import log, log2, cosh, sqrt
from scipy.optimize import brentq, minimize_scalar

def h(x):
    if x <= 0 or x >= 1: return 0.0
    return -x*log2(x) - (1-x)*log2(1-x)

def hinv(y):  # inverse on [0,1/2]
    if y <= 0: return 0.0
    if y >= 1: return 0.5
    return brentq(lambda x: h(x) - y, 0.0, 0.5, xtol=1e-15)

def db(x, p):
    r = 0.0
    if x > 0: r += x*log2(x/p)
    if x < 1: r += (1-x)*log2((1-x)/(1-p))
    return r

def lncosh(x): return abs(x) + np.log1p(np.exp(-2*abs(x))) - log(2)

_SG = None
def F_vec(omega, mus, a, ns=801):
    """Chernoff exponent (bits), vectorised over mus:
    F(omega,mu) = -min_{0<=s<=a} [(omega-mu) ln(cosh(s-a)/cosh a) + mu ln(cosh(s+a)/cosh a)] / ln 2.
    A grid minimum over s overestimates the min, hence UNDER-estimates F: safe for achievability."""
    sg = np.linspace(0.0, a, ns)
    L1 = lncosh(sg - a) - lncosh(a); L2 = lncosh(sg + a) - lncosh(a)
    mus = np.asarray(mus)[:, None]
    g = (omega - mus)*L1[None, :] + mus*L2[None, :]
    return np.maximum(0.0, -g.min(axis=1)/log(2))

def F(omega, mu, a):
    return float(F_vec(omega, [mu], a)[0])

def nu(omega, mu, Dp):
    """(1/n) log2 #{e : |e|<=nD', |e cap A| = n mu}, |A| = n omega (exponent)."""
    t1 = omega*h(mu/omega) if omega > 0 else 0.0
    rest = Dp - mu
    if omega >= 1: return t1
    t = rest/(1-omega)
    return t1 + (1-omega)*h(min(t, 0.5))

def E_trans_fixed(R, Dp, a, ngrid=40):
    """Lower bound with covering radius D' (rho -> 1-h(D')-R from above)."""
    rho = 1 - h(Dp) - R
    if rho <= 0: return float('inf')
    dgv = hinv(1 - rho)
    if dgv <= 2*Dp: return 0.0
    best = float('inf')
    for omega in np.linspace(dgv, 1 - dgv, ngrid):
        cnt = max(0.0, rho + h(omega) - 1)
        mus = np.linspace(0, min(Dp, omega), ngrid)
        Fv = F_vec(omega, mus, a)
        pen = np.array([max(0.0, h(Dp) - nu(omega, m, Dp)) for m in mus])
        best = min(best, float((Fv + pen).min()) - cnt)
    return max(best, 0.0)

def E_trans(R, D, a, nD=10):
    R0 = 1 - h(D)
    vals = []
    for Dp in np.linspace(0, D, nD+1):
        if 1 - h(Dp) - R > 0:
            vals.append(E_trans_fixed(R, Dp, a))
    return max(vals) if vals else 0.0


def E_bal_fixed(R, Dp, a, ngrid=60):
    """Balanced-cell translate scheme (Claim 5): cells keep only quantisation errors e with
    |e cap supp c''| < mu*(omega) n for every nonzero c'' in C2 of weight omega n, where
    J(omega, mu*) = cnt(omega).  Exponent:
      min_omega { min_{mu <= mu*(omega)} [F(omega,mu) + J(omega,mu)^+] - cnt(omega) }."""
    rho = 1 - h(Dp) - R
    if rho <= 0: return float('inf')
    dgv = hinv(1 - rho)
    if dgv <= 2*Dp: return 0.0
    best = float('inf')
    for omega in np.linspace(dgv, 1 - dgv, ngrid):
        cnt = max(0.0, rho + h(omega) - 1)
        mus = np.linspace(0, min(Dp, omega), 4*ngrid)
        J = np.array([h(Dp) - nu(omega, m, Dp) for m in mus])
        keep = ~((mus > omega*Dp) & (J > cnt + 1e-12))
        Fv = F_vec(omega, mus[keep], a)
        best = min(best, float((Fv + np.maximum(J[keep], 0)).min()) - cnt)
    return max(best, 0.0)

def E_bal(R, D, a, nD=10):
    vals = [E_bal_fixed(R, Dp, a) for Dp in np.linspace(0, D, nD+1) if 1 - h(Dp) - R > 0]
    return max(vals) if vals else 0.0

def dLP(r):
    """MRRW first LP bound: largest delta with r <= h(1/2 - sqrt(delta(1-delta)))."""
    if r <= 0: return 0.5
    t = hinv(r); s = (0.5 - t)**2
    return (1 - sqrt(1 - 4*s))/2

def dEB(r):
    th = hinv(1 - r); return 2*th*(1 - th)

def Rwz(D, p):
    """Wyner-Ziv function of DSBS(p): lower convex envelope of h(D*p)-h(D) on [0,p] and (p,0)."""
    if D >= p: return 0.0
    best = h(D*(1-p) + p*(1-D)) - h(D)
    for beta in np.linspace(1e-6, D, 400):
        th = (p - D)/(p - beta)  # fraction coded with distortion beta
        best = min(best, th*(h(beta*(1-p) + p*(1-beta)) - h(beta)))
    return best

def Eout_lb(R, D, p):
    u = hinv(R + h(D))
    q = (u - D)/(1 - 2*D)
    return db(q, p) if q > p else 0.0

