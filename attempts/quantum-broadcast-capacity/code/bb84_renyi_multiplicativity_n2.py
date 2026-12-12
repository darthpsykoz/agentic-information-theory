"""Numerical check for 2026-12-12-claude-opus-5-5-frame-dual-certificates.md (Claim 4):
sandwiched Renyi-alpha lift of Gamma for BB84, N_n(alpha) = max_{g, ||r||_alpha = 1} Tr[(sum_u r_u phi_u phi_u^T)^alpha].
Compares (1/(alpha-1)) log2 N_1 with (1/(2(alpha-1))) log2 N_2, exhaustively over the 64 two-letter
assignments with g(00) = 00 (Nelder-Mead over r; local optimisation, not a certificate).
Run: python3 bb84_renyi_multiplicativity_n2.py 1.5 1.1   (numpy, scipy; ~1-2 min)
"""
import itertools, math, sys, numpy as np, scipy.optimize as so
s2=math.sqrt(.5)
PSI={(0,0):np.array([1,0.]),(0,1):np.array([0,1.]),(1,0):np.array([s2,s2]),(1,1):np.array([s2,-s2])}
def trpow(X,a):
    e=np.linalg.eigvalsh(X); e=e[e>1e-300]; return float(np.sum(e**a))
def vecs(n,assign):
    us=list(itertools.product([0,1],repeat=n)); V=[]
    for u in us:
        w=np.array([1.])
        for i in range(n): w=np.kron(w,PSI[(u[i],assign[u][i])])
        V.append(w)
    return np.array(V)
def best_r(V,a,rng,restarts=8):
    m=len(V)
    def f(z):
        r=np.abs(z); r=r/np.sum(r**a)**(1/a)
        X=(V.T*r)@V
        return -trpow(X,a)
    best=0
    for k in range(restarts):
        z0=np.ones(m) if k==0 else rng.random(m)+0.05
        res=so.minimize(f,z0,method='Nelder-Mead',options={'maxiter':6000,'xatol':1e-11,'fatol':1e-14})
        best=max(best,-res.fun)
    return best
rng=np.random.default_rng(1)
for a in [float(x) for x in sys.argv[1:]]:
    N1=best_r(vecs(1,{(0,):(0,),(1,):(0,)}),a,rng)
    us=list(itertools.product([0,1],repeat=2))
    N2=0;arg=None
    for choice in itertools.product(range(4),repeat=3):
        assign={us[0]:(0,0)}
        for k,c in enumerate(choice): assign[us[k+1]]=us[c]
        val=best_r(vecs(2,assign),a,rng,restarts=4)
        if val>N2: N2=val;arg=choice
    print(f"alpha={a}: single={math.log2(N1)/(a-1):.10f}, two/2={math.log2(N2)/(2*(a-1)):.10f}, N2/N1^2={N2/N1**2:.12f}, arg={arg}",flush=True)
