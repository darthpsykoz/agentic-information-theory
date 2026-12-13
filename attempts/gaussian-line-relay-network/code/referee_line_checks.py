#!/usr/bin/env python3
"""Referee checks (independent re-implementation) for
attempts/gaussian-line-relay-network/2026-12-12-claude-opus-5-5-pooled-converses.md

Model: Y1 = sqrt(a) X0 + Z1, Y2 = sqrt(s) X0 + sqrt(a) X1 + Z2,
       Y3 = sqrt(s) X0 + sqrt(s) X1 + sqrt(a) X2 + Z3, unit powers, unit noises.
Rates in bits.  Parts:
  [A] exact-algebra (50-digit Decimal) NNC high-SNR constant, {0,1}-cut value, CF floors (Claims 4, 5)
  [B] NNC rate (independent determinant code), optimised over (Q1,Q2) on a log grid + local refine
  [C] network cut-set bound, max over 3x3 correlation matrices (SLSQP multistart on a Gram
      parametrisation, independent of the attempt's angle parametrisation)
  [D] EGN Theorem 2 closed form (sigma eliminated, eqs. (21)-(22) of arXiv:2101.11139v3)
      on the two pooled relay channels, max over (alpha, beta, rho): grid + Nelder-Mead.
"""
import numpy as np
from scipy.optimize import minimize
LOG2 = np.log(2)
rng = np.random.default_rng(2026)

# ---------------- [A] exact constants (hand algebra, checked in 50-digit Decimal arithmetic)
# Q* = 1 + sqrt(10)/2 solves 2Q^2 - 4Q - 3 = 0 (equating 1 + 2/(1+Q) and 3Q^2/(1+Q)^2);
# c = 1 + 4/(4 + sqrt 10) = (11 - 2 sqrt 10)/3.  CF floors: (1+t+8t^2/(7t+1))/t -> 15/7,
# (1+2t+2t^2/(5t+1))/t -> 12/5.
from decimal import Decimal as D, getcontext
getcontext().prec = 50
r10 = D(10).sqrt(); Qd = 1 + r10/2
print("[A] 2Q*^2-4Q*-3 =", 2*Qd*Qd - 4*Qd - 3)
print("[A] cut{0} at Q* =", 1 + 2/(1+Qd), " cut{0,1,2} =", 3*Qd*Qd/(1+Qd)**2, " (11-2sqrt10)/3 =", (11-2*r10)/3)
print("[A] cut{0,1} constant at Q* =", 2*Qd*(2+Qd)/(1+Qd)**2)
Qg = np.exp(np.linspace(-6, 8, 200001))
mm = np.minimum.reduce([1+2/(1+Qg), 3*Qg**2/(1+Qg)**2, 2*Qg*(2+Qg)/(1+Qg)**2])
print("[A] grid max-min over common Q:", mm.max(), "at Q =", Qg[mm.argmax()])
gen = lambda S12, S13, S23: 1 + S13 + S12*S23/(S12+S13+S23+1)
for tt in [D(10)**6, D(10)**12]:
    print(f"[A] t={tt:.0e}: CF(pool R1R2)/t = {gen(2*tt, tt, 4*tt)/tt:.10f} (15/7={D(15)/7:.10f}),"
          f"  CF(pool R2D)/t = {gen(tt, 2*tt, 2*tt)/tt:.10f} (12/5)")
    print(f"      formula check: {gen(2*tt,tt,4*tt) - (1+tt+8*tt*tt/(7*tt+1))}, {gen(tt,2*tt,2*tt) - (1+2*tt+2*tt*tt/(5*tt+1))}")

# ---------------- model
def Gmat(a, s):
    ra, rs = np.sqrt(a), np.sqrt(s)
    return {1: np.array([ra, 0, 0]), 2: np.array([rs, ra, 0]), 3: np.array([rs, rs, ra])}

def I_given(G, K, S, rx, noise):
    """I(X_S ; (rows rx) | X_{S^c}) with input covariance K (bits). noise: dict rx-> variance."""
    S = list(S); Sc = [j for j in range(3) if j not in S]
    if Sc:
        KSS = K[np.ix_(S, S)] - K[np.ix_(S, Sc)] @ np.linalg.pinv(K[np.ix_(Sc, Sc)]) @ K[np.ix_(Sc, S)]
    else:
        KSS = K[np.ix_(S, S)]
    H = np.array([[G[r][j] for j in S] for r in rx])
    N = np.diag([noise[r] for r in rx])
    return 0.5*(np.linalg.slogdet(N + H @ KSS @ H.T)[1] - np.linalg.slogdet(N)[1])/LOG2

def nnc_rate(a, s, Q1, Q2):
    G = Gmat(a, s); K = np.eye(3); noise = {1: 1+Q1, 2: 1+Q2, 3: 1.0}
    pen = {1: 0.5*np.log2(1+1/Q1), 2: 0.5*np.log2(1+1/Q2)}
    vals = []
    for S in [(0,), (0, 1), (0, 2), (0, 1, 2)]:
        rx = [k for k in (1, 2) if k not in S] + [3]
        vals.append(I_given(G, K, S, rx, noise) - sum(pen[k] for k in S if k in pen))
    return min(vals)

def nnc_opt(a, s):
    best = (-1, None)
    for l1 in np.linspace(-6, 8, 57):
        for l2 in np.linspace(-6, 8, 57):
            r = nnc_rate(a, s, np.exp(l1), np.exp(l2))
            if r > best[0]: best = (r, (l1, l2))
    res = minimize(lambda x: -nnc_rate(a, s, *np.exp(x)), best[1], method='Nelder-Mead',
                   options=dict(xatol=1e-10, fatol=1e-14, maxiter=4000))
    return -res.fun, np.exp(res.x)

def cut_set(a, s, starts=40):
    G = Gmat(a, s)
    def K_of(v):
        V = v.reshape(3, 3); V = V/np.linalg.norm(V, axis=1, keepdims=True); return V @ V.T
    def cuts(K):
        n = {1: 1.0, 2: 1.0, 3: 1.0}
        return [I_given(G, K, S, [k for k in (1, 2, 3) if k not in S], n)
                for S in [(0,), (0, 1), (0, 2), (0, 1, 2)]]
    best = -1
    for i in range(starts):
        v0 = rng.normal(size=9) if i else np.eye(3).ravel()
        r = minimize(lambda v: -min(cuts(K_of(v))), v0, method='Nelder-Mead',
                     options=dict(xatol=1e-11, fatol=1e-14, maxiter=20000, maxfev=20000))
        best = max(best, -r.fun)
    return best

# ---------------- [D] EGN Theorem 2 closed form
def egn_thm2(S12, S13, S23, al, be, rho):
    q = 1 - rho**2
    m = 1 + S13 + S23 + 2*rho*np.sqrt(S13*S23)
    A = S12 + 1; B = -(S23*S12*q + S13 + S23 + S12 + 2 + 2*rho*np.sqrt(S13*S23)); Cc = m
    lam = (-B + np.sqrt(B*B - 4*A*Cc))/(2*A)
    T = min(m/(q*S12 + 1), lam)
    den = 2*np.sqrt(S12*q*al*be)
    sig = (q*al*S13 + 1)/(T*den) - (q*al*S12 + be)/den
    if (1-al)*(1-be) < sig**2*al*be or abs(sig) >= 1:
        return -np.inf
    arg = be + S12*q*al + 2*sig*np.sqrt(S12*q*al*be)
    if arg <= 0: return -np.inf
    R = 0.5*np.log(q*S12+1) - 0.5*np.log(arg) + 0.5*np.log(be*(1-sig**2)) + 0.5*np.log(q*al*S13+1)
    return R/LOG2

def egn_opt(S12, S13, S23, n=(60, 60, 81)):
    best, bx = -np.inf, None
    for al in np.linspace(1e-3, 1-1e-3, n[0]):
        for lb in np.linspace(-8, -1e-3, n[1]):
            be = 1 - 10**lb
            for rho in np.linspace(-0.995, 0.995, n[2]):
                v = egn_thm2(S12, S13, S23, al, be, rho)
                if v > best: best, bx = v, (al, lb, rho)
    def f(x):
        al, lb, rho = x
        if not (0 < al < 1 and lb < 0 and -1 < rho < 1): return 1e3
        v = egn_thm2(S12, S13, S23, al, 1-10**lb, rho)
        return -v if np.isfinite(v) else 1e3
    r = minimize(f, bx, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-15, maxiter=20000))
    return max(best, -r.fun), best

if __name__ == "__main__":
    print("[B] NNC (bits) and [C] cut-set (bits)")
    for a, s in [(0.01, 0.01), (0.1, 0.1), (1, 1), (10, 10), (1000, 1000), (1, 0.25), (4, 1), (0.25, 1), (1, 4)]:
        R, Qo = nnc_opt(a, s)
        cs = cut_set(a, s, starts=25)
        print(f"  a={a:g} s={s:g}: NNC {R:.6f} Q={np.round(Qo,4)}  cut-set {cs:.6f}  F(a+2s)={0.5*np.log2(1+a+2*s):.6f}"
              f"  direct {0.5*np.log2(1+s):.6f}")
    for tt in [1e4, 1e6, 1e8]:
        R, Qo = nnc_opt(tt, tt)
        print(f"  t={tt:g}: 2^(2R)/t = {2**(2*R)/tt:.7f}  Q={np.round(Qo,4)}")
    print("[D] EGN Theorem-2 form on pooled channels (bits): (refined, grid-only)")
    for tt in [0.01, 1, 4, 1000]:
        e1 = egn_opt(2*tt, tt, 4*tt)
        e2 = egn_opt(tt, 2*tt, 2*tt)
        print(f"  t={tt:g}: pool R1R2 {e1[0]:.6f} ({e1[1]:.6f})   pool R2D {e2[0]:.6f} ({e2[1]:.6f})")
    e = egn_opt(1.25, 1, (1+1)**2*0 + (np.sqrt(0.25)+1)**2) ; print("  (a,s)=(0.25,1) pool R1R2:", e)
