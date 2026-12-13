"""Referee: independent float re-implementation of Claim 5 (balanced-cell translate scheme) of
2026-12-12-claude-opus-5-5-translate-codes-sandwich.md, compared with every valid upper bound,
plus the effect of pruning and an iid-noise (Bern(D*p)) baseline.  numpy only.

  F(w,m)  = -min_{s>=0} [(w-m) ln(cosh(s-a)/cosh a) + m ln(cosh(s+a)/cosh a)] / ln 2
            (convex in s; minimised by vectorised ternary search -> accurate to ~1e-12)
  J(w,m)  = h(D') - w h(m/w) - (1-w) h((D'-m)/(1-w))
  bound   = min_w { min_{m <= m*(w)} [F + J] - c(w) },  c(w) = rho + h(w) - 1,
            rho = 1 - h(D') - R (limit), m*(w) root of J = c(w) (eta -> 0), w in [dGV, 1-dGV].
Valid upper bounds on the WZ exponent used for the sanity check:
  U (prior Claim 1), B*max(4D, min(dLP, dEB)(R0-R)) (prior Claim 3 / Claim 3 here),
  E_both = d_b(u||p) (side information at both ends; u = h^{-1}(R+h(D))),
  E_out <= d_b(q_min||p), q_min = min{q : R_WZ(DSBS(q),D) > R} (float).
A grid minimum OVER-estimates a minimum, so the achievable value printed here can only be too
large: a violation would be a real red flag, absence of violations is evidence only.
Run: .venv/bin/python attempts/wyner-ziv-excess-distortion-exponent/code/referee_claim5.py
"""
import math
import numpy as np

def h(x):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    m = (x > 0) & (x < 1)
    xm = x[m]
    out[m] = -xm*np.log2(xm)-(1-xm)*np.log2(1-xm)
    return out if out.ndim else float(out)

def hs(x): return float(h(np.array(x)))

def hinv(y):
    if y <= 0: return 0.0
    if y >= 1: return 0.5
    lo, hi = 0.0, 0.5
    for _ in range(100):
        m = (lo+hi)/2
        if hs(m) < y: lo = m
        else: hi = m
    return lo

def db(x, p):
    r = 0.0
    if x > 0: r += x*math.log2(x/p)
    if x < 1: r += (1-x)*math.log2((1-x)/(1-p))
    return r

def lncosh(x): return np.abs(x)+np.log1p(np.exp(-2*np.abs(x)))-math.log(2)

def Fvec(w, m, a):
    """vectorised over arrays w, m (same shape); ternary search on s in [0, 2a]."""
    lo = np.zeros_like(m); hi = np.full_like(m, 2*a)
    g = lambda s: (w-m)*(lncosh(s-a)-lncosh(a))+m*(lncosh(s+a)-lncosh(a))
    for _ in range(50):
        s1 = lo+(hi-lo)/3; s2 = hi-(hi-lo)/3
        left = g(s1) < g(s2)
        hi = np.where(left, s2, hi); lo = np.where(left, lo, s1)
    return np.maximum(0.0, -g((lo+hi)/2)/math.log(2))

def J(w, m, Dp):
    return hs(Dp)-w*h(m/w)-(1-w)*h((Dp-m)/(1-w))

def claim5(R, Dp, a, prune=True, nw=81, nm=401):
    rho = 1-hs(Dp)-R
    if rho <= 0: return float('inf')
    dgv = hinv(1-rho)
    if dgv <= 2*Dp: return 0.0
    best = float('inf')
    for w in np.linspace(dgv, 1-dgv, nw):
        c = max(0.0, rho+hs(w)-1)
        m = np.linspace(0, min(Dp, w), nm)
        Jm = J(w, m, Dp)
        if prune:
            keep = ~((m > w*Dp) & (Jm > c))      # m <= m*(w)
            m, Jm = m[keep], Jm[keep]
        val = Fvec(np.full_like(m, w), m, a)+np.maximum(Jm, 0)
        best = min(best, float(val.min())-c)
    return max(best, 0.0)

def best_claim5(R, D, a, prune=True, nD=4):
    return max([claim5(R, Dp, a, prune) for Dp in np.linspace(0, D, nD+1) if 1-hs(Dp)-R > 0] or [0.0])

def iid_baseline(R, D, p):
    """expurgated linear-code union bound for iid Bern(D*p) noise at code rate rho=R0-R (for comparison)."""
    q = D*(1-p)+p*(1-D); Bq = -math.log2(2*math.sqrt(q*(1-q)))
    rho = 1-hs(D)-R; dgv = hinv(1-rho)
    ws = np.linspace(dgv, 1-dgv, 2001)
    return max(0.0, float(np.min(ws*Bq-np.maximum(0, rho+h(ws)-1))))

def dLP(r):
    if r <= 0: return 0.5
    t = hinv(r); s = (0.5-t)**2; return (1-math.sqrt(1-4*s))/2
def dEB(r):
    th = hinv(1-r); return 2*th*(1-th)
def g_wz(b, q): return hs(b*(1-q)+q*(1-b))-hs(b)
def Rwz(D, q, N=2001):
    if D >= q: return 0.0
    bs = np.linspace(0, D, N)[:-1]
    vals = (q-D)/(q-bs)*(h(bs*(1-q)+q*(1-bs))-h(bs))
    return min(g_wz(D, q), float(vals.min()))
def qmin(R, D, p):
    lo, hi = p, 0.5
    if Rwz(D, hi) <= R: return None
    for _ in range(50):
        m = (lo+hi)/2
        if Rwz(D, m) > R: hi = m
        else: lo = m
    return hi

viol = 0
rng = np.random.default_rng(20261213)
cases = [(0.05, 0.02), (0.1, 0.02), (0.1, 0.05), (0.2, 0.05), (0.3, 0.1), (0.25, 0.2)]
cases += [(round(float(rng.uniform(0.02, 0.4)), 4), None) for _ in range(6)]
print(" p      D      R       claim5  unpruned  iid-base | U      LP/EB   E_both  E_out<=  | min upper")
for p, D in cases:
    if D is None: D = round(float(rng.uniform(0.005, min(p, 0.24))), 4)
    a = 0.5*math.log((1-p)/p); B = math.log2(math.cosh(a)); R0 = 1-hs(D)
    U = B-math.log2(math.cosh(a*(1-2*D)/3)); rw = Rwz(D, p)
    for R in np.linspace(rw+0.02*(R0-rw), R0-1e-3, 5):
        e5 = best_claim5(R, D, a); e5u = best_claim5(R, D, a, prune=False); ib = iid_baseline(R, D, p)
        lp = B*max(4*D, min(dLP(R0-R), dEB(R0-R)))
        u = hinv(R+hs(D)); eb = db(u, p) if u > p else 0.0
        qm = qmin(R, D, p); eo = db(qm, p) if qm else float('inf')
        up = min(U, lp, eb, eo)
        flag = ""
        if e5 > up+1e-6: viol += 1; flag = "  <-- VIOLATION"
        print(f"{p:.4f} {D:.4f} {R:.4f}  {e5:.4f}  {e5u:.4f}   {ib:.4f}  | {U:.4f} {lp:.4f} {eb:.4f} {eo:.4f} | {up:.4f}{flag}")
print("violations:", viol)

print("\nZero-excess limit: pruned F(1/2,D/2) vs unpruned min_mu[F(1/2,mu)+J(1/2,mu)] vs iid B(D*p)/2")
for p, D in [(0.05, 0.02), (0.1, 0.02), (0.1, 0.05), (0.2, 0.05)]:
    a = 0.5*math.log((1-p)/p)
    m = np.linspace(0, D, 20001)
    Fm = Fvec(np.full_like(m, 0.5), m, a)
    Jm = J(0.5, m, D)
    pr = float(Fvec(np.array([0.5]), np.array([D/2]), a)[0])
    un = float((Fm+Jm).min())
    q = D*(1-p)+p*(1-D)
    print(f"  p={p} D={D}: pruned {pr:.5f}  unpruned {un:.5f}  iid {-math.log2(2*math.sqrt(q*(1-q)))/2:.5f}  B/2 {math.log2(math.cosh(a))/2:.5f}")
