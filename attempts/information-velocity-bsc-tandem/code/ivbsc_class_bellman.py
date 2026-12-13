"""Value iteration for the class of hierarchical hard-majority relaying schemes.
G(e) = min_{N odd, K>=1} [ (N-1)/K + (N/K) G(Maj_N(f_K(e))) ], restricted to actions with Maj_N(f_K(e)) < e.
Prints min_e G(e)/x(e) (low-noise slope achievable within the class), G at sample points, and the policy.
Numerical only: 2000-point log grid on [e^-60, 1/2), linear interpolation, errors below e^-60 cost 0,
N in {3,...,31}, K on a 300-point log grid up to 1e7. Saves G_class.npy (used by ivbsc_high_noise_soft.py).
Run: python3 ivbsc_class_bellman.py   (a few minutes)
"""
import numpy as np
from scipy.stats import binom
lo,hi=-60.0,np.log(0.5-1e-9)
M=2000
L=np.linspace(lo,hi,M); E=np.exp(L)
Ns=[3,5,7,9,11,13,15,21,31]
Ks=np.unique(np.round(np.exp(np.linspace(0,np.log(1e7),300))).astype(int))
def fK(e,K): return -0.5*np.expm1(K*np.log1p(-2*e))
def maj(q,N): return binom.sf((N-1)//2,N,q)
G=np.zeros(M)+50.0
def G_at(e): return np.interp(np.log(np.maximum(e,1e-300)),L,G,left=0.0,right=1e9)
for it in range(300):
    best=np.full(M,np.inf)
    for N in Ns:
        for K in Ks:
            q=fK(E,K); nxt=maj(q,N)
            val=(N-1)/K+(N/K)*G_at(nxt)
            ok=nxt<E*0.999999
            val=np.where(ok,val,np.inf)
            best=np.minimum(best,val)
    fin=np.isfinite(best)
    diff=np.max(np.abs(best-G)[fin])
    G=np.where(fin,best,1e9)
    if diff<1e-10: break
print("iters",it)
x=-0.5*np.log1p(-2*E)
r=G/x
i=np.argmin(r)
print("min G/x",r[i],"at e",E[i])
for e in [1e-20,1e-10,1e-5,1e-3,0.01,0.05,0.1,0.2,0.3,0.4]:
    j=np.argmin(abs(E-e)); print(e,G[j],G[j]/x[j])
np.save(__import__("os").path.join(__import__("os").path.dirname(__file__),"G_class.npy"),G)

# policy dump
def policy(e):
    best=(np.inf,None)
    for N in Ns:
        for K in Ks:
            q=fK(np.array([e]),K); nxt=maj(q,N)[0]
            if nxt>=e*0.999999: continue
            v=(N-1)/K+(N/K)*G_at(np.array([nxt]))[0]
            if v<best[0]: best=(v,(N,K,nxt))
    return best
e=E[i]
for lev in range(8):
    v,(N,K,nxt)=policy(e); print("level",lev+1,"e_in",e,"N",N,"K",K,"e_out",nxt,"G",v); e=nxt
    if e<1e-25: break
