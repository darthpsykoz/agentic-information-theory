"""Reproducible checks for attempts/diamond-relay-network-capacity/2026-12-13-claude-opus-5-5-endpoint-reduction.md

Symmetric noiseless-first-hop Gaussian diamond: pipes c (nats), powers P, Y = X1 + X2 + Z.
All rates in nats unless stated.  Floating-point (numpy/scipy) except Part C, which is exact
rational arithmetic.  Nothing here is interval-certified; see the attempt file for what each
part does and does not establish.  Runtime: about 2-4 minutes on a laptop.

  python3 2026-12-13-claude-opus-5-5-checks.py
"""
import numpy as np
from fractions import Fraction as Fr
from scipy.optimize import minimize_scalar, minimize, brentq
from scipy.special import logsumexp

LN2 = np.log(2.0)

def f_sum(r, P):  return 0.5*np.log(1+2*P*(1+r))           # sum-rate (cut) term
def g_ind(r, P):  return 0.5*np.log(1+P*(1-r*r))           # single-relay cut term minus c
def cov_cost(r):  return 0.5*np.log(1/(1-r*r))             # Gaussian Marton covering cost

def R_cs(c, P):
    obj = lambda r: -min(f_sum(r, P), c+g_ind(r, P), 2*c)
    return -minimize_scalar(obj, bounds=(0, 1), method='bounded', options={'xatol': 1e-13}).fun

def R_marton(c, P):  # SBK (32)-(35), U constant, jointly Gaussian
    obj = lambda r: -min(f_sum(r, P), c+g_ind(r, P), 2*c-cov_cost(r))
    return -minimize_scalar(obj, bounds=(0, 0.9999999), method='bounded', options={'xatol': 1e-13}).fun

def r_th(P): return (np.sqrt(1+4*P*P)-1)/(2*P)
def c_th(P): return 0.5*np.log(1/(1-r_th(P)))

# ---------------- Part A: the catalog example is settled by SBK Thm 5 ----------------
P = 1.0
print("A. P=1: r_th =", r_th(P), " c_th =", c_th(P)/LN2, "bits (SBK: 0.6942);  B =", 0.5*np.log2(1+4*P), "bits (SBK: 1.1610)")
c = 0.5*LN2
print("   C(0.5 bit) Gaussian Marton =", R_marton(c, P)/LN2, "bits;  closed form 0.5*log2((5+sqrt5)/2) =",
      0.5*np.log2((5+np.sqrt(5))/2), "; cut-set =", R_cs(c, P)/LN2)

# ------------- Part B: SBK Thm 3 evaluated with Gaussian inputs, U=Y+N (SBK (60)-(63),(66)) -------------
def thm3_gauss(c, P, rgrid):
    best = 0.0
    Ns = np.logspace(-6, 6, 1500)
    for r in rgrid:
        a = 1+P*(1-r*r)
        cap = min(2*c, c+g_ind(r, P), f_sum(r, P))
        ok = lambda R: np.min(2*c-0.5*np.log(Ns+np.exp(2*R))-0.5*np.log(1+Ns)+np.log(Ns+a)-R) >= 0
        if ok(cap): val = cap
        else:
            lo, hi = 0.0, cap
            for _ in range(60):
                m = (lo+hi)/2
                lo, hi = (m, hi) if ok(m) else (lo, m)
            val = lo
        best = max(best, val)
    return best
print("B. SBK Thm-3 Gaussian evaluation vs cut-set inside the open interval (P=1):")
for cb in [0.75, 0.85, 0.95, 1.05]:
    c = cb*LN2
    rc = minimize_scalar(lambda r: -min(f_sum(r, P), c+g_ind(r, P)), bounds=(0, 1), method='bounded').x
    t3 = thm3_gauss(c, P, np.linspace(max(0, rc-0.003), min(1, rc+0.003), 61))
    print(f"   C={cb} bits: cut-set={R_cs(c,P)/LN2:.10f}  Thm3(Gauss)={t3/LN2:.10f}")

# ---------------- Part C: exact slope identities at the left endpoint (rational arithmetic) ----------------
def derivs(r, P):  # exact rational derivatives d/dr of f_sum, g_ind, -cov_cost
    fp = P/(1+2*P*(1+r)); gp = -P*r/(1+P*(1-r*r)); hp = -r/(1-r*r)
    return fp, gp, hp
print("C. exact check of f' - 2g' + h' = 0 and slopes = 1 - r at P = r/(1-r^2):")
for r in [Fr(1, 7), Fr(1, 3), Fr(3, 5), Fr(9, 10), Fr(99, 100)]:
    Pq = r/(1-r*r); fp, gp, hp = derivs(r, Pq)
    print(f"   r={r}: f'-2g'+h' = {fp-2*gp+hp};  f'/(f'-g') = {fp/(fp-gp)};  2f'/(f'-h') = {2*fp/(fp-hp)};  1-r = {1-r}")
print("   numerical one-sided slopes of cut-set and Gaussian Marton at c_th:")
for P in [0.3, 1.0, 5.0]:
    ct = c_th(P); h = 1e-5
    s_cs = (R_cs(ct+h, P)-R_cs(ct, P))/h; s_m = (R_marton(ct+h, P)-R_marton(ct, P))/h
    s_ml = (R_marton(ct, P)-R_marton(ct-h, P))/h
    print(f"   P={P}: 1-r_th={1-r_th(P):.6f}  cut-set right={s_cs:.6f}  Marton right={s_m:.6f}  Marton left={s_ml:.6f}  "
          f"gap at c_th={R_cs(ct,P)-R_marton(ct,P):.2e}")
P = 1.0
print("   second-order gap of Gaussian Marton to cut-set, P=1:")
for eps in [0.04, 0.02, 0.01, 0.005, 0.0025]:
    c = c_th(P)+eps
    print(f"   eps={eps}: (R_cs - R_marton)/eps^2 = {(R_cs(c,P)-R_marton(c,P))/eps**2:.4f}")

# ---------------- Part D: wideband flag-Marton Lagrangian over discrete symmetric laws ----------------
gx, gw = np.polynomial.hermite_e.hermegauss(120); gw = gw/np.sqrt(2*np.pi)
def I_sum(s, p):                       # I(S; S+Z), S discrete
    m = p > 1e-300; s = s[m]; p = p[m]; lp = np.log(p)
    d = s[None, :]-s[:, None]
    L = logsumexp(lp[None, None, :]+d[:, None, :]*gx[None, :, None]-0.5*d[:, None, :]**2, axis=2)
    return np.sum(p*(-(L@gw)))
def eval_mu(a, W):
    p1 = W.sum(1); e = np.sum(p1*a*a); r = np.sum(W*np.outer(a, a))/e
    m = W > 1e-300
    IX = np.sum(W[m]*np.log(W[m]/np.outer(p1, p1)[m]))
    return e, r, I_sum((a[:, None]+a[None, :]).ravel(), W.ravel())-IX
def unpack(x, K):
    a = x[:K]; T = x[K:].reshape(K, K); T = (T+T.T)/2
    W = np.exp(T-T.max()); return a, W/W.sum()
def neg_lag(x, K, w):
    a, W = unpack(x, K); e, r, J = eval_mu(a, W)
    if not np.isfinite(J) or e < 1e-8: return 10.0
    return -((1-w)*(1+r)+w*J/(2*e))
def G_cs(w):
    rs = np.linspace(0, 1, 200001); return np.max((1-w)*(1+rs)+w*(1-rs**2)/2)
def u_of(r):
    return 1.0 if r <= 0 else brentq(lambda u: u*(1-np.log(u))-(1-r*r), 1+1e-15, np.e)
def G_gauss(w):  # conditionally Gaussian frontier (wideband), parametrisation of the 2026-12-12-gemini attempt
    return max((1-w)*(1+r)+w*(1+r)*(1-np.log(u_of(r)))/2 for r in np.linspace(0, 0.999999, 20001))
print("D. wideband Lagrangian  max_mu (1-w)(1+r) + w J/(2e):  discrete search vs Gaussian class vs cut-set")
rng = np.random.default_rng(2)
for w in [0.6, 0.7, 0.8]:
    best = None
    for K in [2, 3, 4]:
        for rep in range(5):
            x0 = np.concatenate([rng.normal(0, 2.5, K), rng.normal(0, 3, K*K)])
            res = minimize(neg_lag, x0, args=(K, w), method='Powell',
                           options={'maxiter': 20000, 'xtol': 1e-7, 'ftol': 1e-11})
            if best is None or res.fun < best[0]: best = (res.fun, K, res.x)
    a, W = unpack(best[2], best[1]); e, r, J = eval_mu(a, W)
    gd, gg, gc = -best[0], G_gauss(w), G_cs(w)
    print(f"   w={w}: discrete={gd:.6f} (K={best[1]}, r={r:.3f}, e={e:.4f})  Gaussian={gg:.6f}  cut-set={gc:.6f}  "
          f"fraction of Gauss->cut-set gap closed={(gd-gg)/(gc-gg):.3f}")
