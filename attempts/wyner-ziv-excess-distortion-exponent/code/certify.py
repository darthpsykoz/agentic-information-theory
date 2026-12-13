"""Run with an interpreter that has mpmath (e.g. the repo .venv).
High-precision (mpmath, 60 digits) checks for Claims 3 and 6 of
2026-12-12-claude-opus-5-5-translate-codes-sandwich.md.  Each check has a margin printed;
monotonicity in R is used to pass from a finite grid to a whole interval (see file)."""
from mpmath import mp, mpf, log, cosh, sqrt, findroot
mp.dps = 60
def h(x): return -(x*log(x,2)+(1-x)*log(1-x,2)) if 0<x<1 else mpf(0)
def hinv(y):
    if y>=1: return mpf(1)/2
    lo,hi=mpf(0),mpf(1)/2
    for _ in range(220):
        mid=(lo+hi)/2
        if h(mid)<y: lo=mid
        else: hi=mid
    return lo  # lower end: h(lo) <= y
def db(x,p): return x*log(x/p,2)+(1-x)*log((1-x)/(1-p),2)
def dLP_upper(r):
    # MRRW-1: delta <= (1 - sqrt(1-4(1/2-t)^2))/2 with t = h^{-1}(r); returns value computed from
    # a slightly SMALLER t (hinv lower end) -> slightly LARGER delta: safe (upper bound).
    if r<=0: return mpf(1)/2
    t=hinv(r); s=(mpf(1)/2-t)**2
    return (1-sqrt(1-4*s))/2
def Eout_lb_lower(R,D,p):
    # d_b(q_R||p), q_R=(u-D)/(1-2D), h(u)=R+h(D); hinv returns lower end -> lower bound (d_b increasing in q>p)
    u=hinv(R+h(D)); q=(u-D)/(1-2*D)
    return db(q,p) if q>p else mpf(0)

print("Claim 3: E_out strictly above min(U, B*max(4D, delta_LP(R0-R))) on [R_star, R0]")
for p,D in [(0.05,0.02),(0.1,0.01),(0.1,0.02),(0.1,0.05),(0.2,0.02),(0.2,0.05)]:
    p=mpf(p); D=mpf(D)
    a=log((1-p)/p)/2; B=log(cosh(a),2); R0=1-h(D); U=B-log(cosh(a*(1-2*D)/3),2)
    up=lambda R: min(U, B*max(4*D, dLP_upper(R0-R)))
    # scan downward from R0 on a grid of step 1e-4 until the monotone cell test fails
    N=6000; step=(R0-mpf('0.3'))/N
    grid=[R0-k*step for k in range(N+1)]
    Rstar=R0; worst=mpf(10)
    for k in range(1,N+1):
        Rlo,Rhi=grid[k],grid[k-1]
        m=Eout_lb_lower(Rlo,D,p)-up(Rhi)
        if m<=mpf('1e-12'): break
        Rstar=Rlo; worst=min(worst,m)
    print(f"  p={float(p)} D={float(D)} R0={float(R0):.5f}: certified on [{float(Rstar):.4f}, {float(R0):.5f}] (min margin {float(worst):.2e})")

print("\nClaim 6: zero-excess sandwich  B/2 - (D/2) log2 cosh 2a <= F(1/2,D/2) <= E* <= B/2  (D <= 1/8)")
for p,D in [(0.05,0.02),(0.1,0.01),(0.1,0.02),(0.1,0.05),(0.2,0.02),(0.2,0.05),(0.25,0.1)]:
    p=mpf(p); D=mpf(D); a=log((1-p)/p)/2; B=log(cosh(a),2)
    g=lambda s:((mpf(1)/2-D/2)*(log(cosh(s-a))-log(cosh(a)))+(D/2)*(log(cosh(s+a))-log(cosh(a))))
    # minimise g on [0,a] by golden section; any s gives a valid lower bound -g(s)/ln2 on F
    lo,hi=mpf(0),a
    for _ in range(200):
        m1=lo+(hi-lo)*0.382; m2=lo+(hi-lo)*0.618
        if g(m1)<g(m2): hi=m2
        else: lo=m1
    F=-g((lo+hi)/2)/log(2)
    closed=B/2-(D/2)*log(cosh(2*a),2)
    print(f"  p={float(p)} D={float(D)}: closed-form lower {float(closed):.5f};  F(1/2,D/2) >= {float(F):.5f};  upper B/2 = {float(B/2):.5f}  (U={float(B-log(cosh(a*(1-2*D)/3),2)):.5f})")
