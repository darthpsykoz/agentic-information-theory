"""Referee re-computation for 2026-12-12-claude-opus-5-5-translate-codes-sandwich.md.

Independent of the attempt's code (no import from wz_dsbs_bounds.py).  Uses only mpmath + numpy.
Run:  .venv/bin/python attempts/wyner-ziv-excess-distortion-exponent/code/referee_verify.py
Sections:
  A. Claim 4 intervals re-certified with mpmath INTERVAL arithmetic (iv), monotone-cell argument.
  B. The prior-only (U) intervals, incl. the row p=0.1, D=0.01 shown as "-" in the attempt.
  C. Float location of the true crossover d_b(q_R||p) = min(U, B max(4D, dLP)) (how far Claim 4 can go).
  D. Claim 3 side-claim "MRRW-1 strictly improves Elias-Bassalygo": crossover rate.
  E. Claim 2 in the time-sharing regime (q_R < p): E_out vs d_b(q_R||p).
  F. Claim 6: F(1/2, D/2) to high precision (convex 1-D minimisation), closed form, B/2.
  G. Claim 8: ratio E_fix / d_b(q_R||p) close to R_WZ versus (1-2D)^2.
"""
from mpmath import mp, mpf, iv, log, cosh, sqrt
import math
import numpy as np

mp.dps = 50
iv.dps = 30

# ---------------------------------------------------------------- interval helpers
def icosh(x):
    return (iv.exp(x) + iv.exp(-x)) / 2

def ih(x):            # binary entropy (bits) of an interval inside (0,1)
    return -(x * iv.log(x) + (1 - x) * iv.log(1 - x)) / iv.log(2)

def hinv_lower(y_lo):
    """Certified lower bound x on h^{-1}(y) in [0,1/2], y >= y_lo: returns x with sup h([x,x]) < y_lo."""
    lo, hi = mpf(0), mpf(1) / 2
    for _ in range(110):
        mid = (lo + hi) / 2
        if ih(iv.mpf(mid)).b < y_lo:
            lo = mid
        else:
            hi = mid
    return lo

def idb(x, p):        # binary divergence of intervals
    return (x * iv.log(x / p) + (1 - x) * iv.log((1 - x) / (1 - p))) / iv.log(2)

def consts(p, D):
    p = iv.mpf(str(p)); D = iv.mpf(str(D))
    a = iv.log((1 - p) / p) / 2
    B = iv.log(icosh(a)) / iv.log(2)
    R0 = 1 - ih(D)
    U = B - iv.log(icosh(a * (1 - 2 * D) / 3)) / iv.log(2)
    return p, D, a, B, R0, U

def lower_E(R, p, D):
    """certified lower bound on d_b(q_R||p) (valid when q_R > p): uses lower bound on u."""
    y_lo = (iv.mpf(R) + ih(D)).a
    u = hinv_lower(y_lo)
    q = (iv.mpf(u) - D) / (1 - 2 * D)
    if q.a <= p.b:
        return None
    return idb(q, p).a

def dLP_upper(r):
    """certified upper bound on MRRW-1 delta_LP(r): r = h(1/2 - sqrt(d(1-d)))."""
    if r <= 0:
        return mpf(1) / 2
    t = hinv_lower(r)                       # t <= h^{-1}(r)  =>  delta larger
    s = (iv.mpf(1) / 2 - t) ** 2
    return ((1 - iv.sqrt(1 - 4 * s)) / 2).b

def upper_E(R, p, D, B, R0, U):
    r = (R0 - iv.mpf(R)).a                  # smaller r => larger delta: conservative
    d = dLP_upper(r)
    return min(U.b, (B * max(4 * D.b, d)).b)

def certify(pf, Df, Rleft, step=mpf('1e-4')):
    p, D, a, B, R0, U = consts(pf, Df)
    top = min(U.b, (B * max(4 * D.b, mpf(1) / 2)).b)   # sup of upper bound over R <= R0
    pts = []
    R = mpf(Rleft)
    while R < R0.a:
        pts.append(R); R += step
    worst = mpf(10)
    for k, Rk in enumerate(pts):
        lo = lower_E(Rk, p, D)
        if lo is None:
            return False, None
        up = top if k == len(pts) - 1 else upper_E(pts[k + 1], p, D, B, R0, U)
        if not lo > up:
            return False, (float(Rk), float(lo), float(up))
        worst = min(worst, lo - up)
    return True, float(worst)

table = [(0.05, 0.02, '0.7435'), (0.10, 0.01, '0.8444'), (0.10, 0.02, '0.7877'),
         (0.10, 0.05, '0.6538'), (0.20, 0.02, '0.8288'), (0.20, 0.05, '0.6880')]

print("A. Claim 4 intervals, interval arithmetic, cells of width 1e-4 up to R0")
for pf, Df, Rl in table:
    ok, info = certify(pf, Df, Rl)
    p, D, a, B, R0, U = consts(pf, Df)
    print(f"  p={pf} D={Df} [{Rl}, R0={float(R0.a):.6f}]  certified={ok}  min margin={info}")

# ---------------------------------------------------------------- float helpers
def h(x): return 0.0 if x <= 0 or x >= 1 else -x*math.log2(x)-(1-x)*math.log2(1-x)
def hinv(y):
    if y <= 0: return 0.0
    if y >= 1: return 0.5
    lo, hi = 0.0, 0.5
    for _ in range(200):
        m = (lo+hi)/2
        if h(m) < y: lo = m
        else: hi = m
    return lo
def db(x, p):
    r = 0.0
    if x > 0: r += x*math.log2(x/p)
    if x < 1: r += (1-x)*math.log2((1-x)/(1-p))
    return r
def dLP(r):
    if r <= 0: return 0.5
    t = hinv(r); s = (0.5-t)**2
    return (1-math.sqrt(1-4*s))/2
def dEB(r):
    th = hinv(1-r); return 2*th*(1-th)
def qR(R, D): return (hinv(R+h(D))-D)/(1-2*D)
def bisect(f, lo, hi, it=200):
    flo = f(lo)
    for _ in range(it):
        m = (lo+hi)/2
        if (f(m) > 0) == (flo > 0): lo = m
        else: hi = m
    return (lo+hi)/2

print("\nB/C. prior-only (U) threshold R_U = h(D*q*)-h(D), and float crossover of Claim 4")
for pf, Df, Rl in table:
    a = 0.5*math.log((1-pf)/pf); B = math.log2(math.cosh(a)); R0 = 1-h(Df)
    U = B-math.log2(math.cosh(a*(1-2*Df)/3))
    qs = bisect(lambda q: db(q, pf)-U, pf+1e-12, 0.5)
    RU = h(Df*(1-qs)+qs*(1-Df))-h(Df)
    g = lambda R: db(qR(R, Df), pf)-min(U, B*max(4*Df, dLP(R0-R)))
    Rc = bisect(g, max(h(Df*(1-pf)+pf*(1-Df))-h(Df), 0.3)+1e-9, R0-1e-9)
    print(f"  p={pf} D={Df}: U={U:.5f} q*={qs:.5f}  U-only interval ({RU:.5f}, {R0:.5f});"
          f"  LP+U crossover R_c={Rc:.5f} (claimed left end {Rl})")

print("\nD. MRRW-1 vs Elias-Bassalygo (relative distance at rate r)")
rs = np.linspace(1e-4, 1-1e-6, 200001)
diff = np.array([dLP(r)-dEB(r) for r in rs[::100]])
rr = rs[::100]
sign_change = rr[np.where(np.diff(np.sign(diff)) != 0)[0]]
print("  sign changes of dLP-dEB on a 0.005-grid at r ~", sign_change)
rc = bisect(lambda r: dLP(r)-dEB(r), 0.5, 0.7)
print(f"  refined crossover r_c = {rc:.6f}: dLP < dEB for r < r_c, dLP > dEB for r > r_c")
for r in [0.5, 0.9, 0.95, 0.97, 0.98, 0.99, 0.995]:
    print(f"   r={r}: dLP={dLP(r):.6f}  dEB={dEB(r):.6f}")
# a DSBS instance where Claim 3's "strict improvement" fails: need r=R0-R beyond crossover, R>R_WZ
pf, Df = 0.05, 0.01
R0 = 1-h(Df)
Rwz_noTS = h(Df*(1-pf)+pf*(1-Df))-h(Df)   # >= R_WZ(D)
R = 0.25
r = R0-R
print(f"  instance p={pf}, D={Df}: R={R:.5f} (> h(D*p)-h(D) >= R_WZ), r=R0-R={r:.5f},"
      f" 4D={4*Df}, dLP={dLP(r):.6f}, dEB={dEB(r):.6f}  -> EB better: {dEB(r) < dLP(r)}")

print("\nE. Claim 2 in the time-sharing regime")
def g_wz(beta, q): return h(beta*(1-q)+q*(1-beta))-h(beta)
def Rwz(D, q, N=20001):
    if D >= q: return 0.0
    best = g_wz(D, q)
    for beta in np.linspace(0, D, N)[:-1]:
        th = (q-D)/(q-beta); best = min(best, th*g_wz(beta, q))
    return best
# NB: for the DSBS, time sharing with (p,0) is active for LARGE D (d_c(p) < D < p), not small D.
for pf, Df in [(0.25, 0.02), (0.1, 0.05), (0.1, 0.08), (0.25, 0.2)]:
    rw = Rwz(Df, pf); noTS = g_wz(Df, pf)
    print(f"  p={pf} D={Df}: R_WZ(D)={rw:.5f}, h(D*p)-h(D)={noTS:.5f}  (time sharing active: {rw < noTS-1e-9})")
    for R in [rw+0.002, rw+0.005]:
        q_R = qR(R, Df)
        # rigorous upper bound on E_out: any q with h(q)-h(D) > R has R_WZ(DSBS(q),D) >= h(q)-h(D) > R
        qq = hinv(R+h(Df))+1e-9
        # sharper (float) upper bound: smallest q with R_WZ(DSBS(q),D) > R
        qmin = bisect(lambda q: Rwz(Df, q, 4001)-R, pf, 0.5, 60)
        print(f"    R={R:.5f}: q_R={q_R:.5f} (<p: {q_R < pf}), d_b(q_R||p)={db(q_R, pf):.5f};"
              f"  E_out <= d_b(u||p)={db(qq, pf):.5f} [rigorous];  E_out <~ d_b(q_min||p)={db(qmin, pf):.5f} (q_min={qmin:.5f})")

print("\nF. Claim 6: F(1/2,D/2) (convex in s: ternary search), closed form, B/2")
mp.dps = 40
def Fexact(omega, mu, a):
    g = lambda s: (omega-mu)*(log(cosh(s-a))-log(cosh(a)))+mu*(log(cosh(s+a))-log(cosh(a)))
    lo, hi = mpf(0), a
    for _ in range(300):
        m1 = lo+(hi-lo)/3; m2 = hi-(hi-lo)/3
        if g(m1) < g(m2): hi = m2
        else: lo = m1
    s = (lo+hi)/2
    return -g(s)/log(2), s
for pf, Df in [(0.05, 0.02), (0.1, 0.01), (0.1, 0.02), (0.1, 0.05), (0.2, 0.02), (0.2, 0.05), (0.25, 0.1)]:
    p = mpf(pf); D = mpf(Df); a = log((1-p)/p)/2; B = log(cosh(a), 2)
    F, s = Fexact(mpf(1)/2, D/2, a)
    closed = B/2-(D/2)*log(cosh(2*a), 2)
    print(f"  p={pf} D={Df}: closed={float(closed):.6f}  F(1/2,D/2)={float(F):.7f} (s*={float(s):.4f}, a={float(a):.4f})"
          f"  B/2={float(B/2):.6f}  gap={float(B/2-F):.5f}")

print("\nG. Claim 8 near-threshold ratio (heuristic claim)")
for pf, Df in [(0.1, 0.05), (0.05, 0.03)]:
    R = h(Df*(1-pf)+pf*(1-Df))-h(Df)+1e-4
    u = hinv(R+h(Df)); q = (u-Df)/(1-2*Df)
    best = 1e9
    for b1 in np.linspace(1e-9, pf, 200001):
        b0 = (u-Df*(1-b1))/(1-Df)
        if pf <= b0 < 1: best = min(best, (1-Df)*db(b0, pf)+Df*db(b1, pf))
    print(f"  p={pf} D={Df} R=R_th+1e-4: ratio={best/db(q, pf):.5f}  (1-2D)^2={(1-2*Df)**2:.5f}")
