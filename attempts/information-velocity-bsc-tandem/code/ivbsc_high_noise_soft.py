"""High-noise regime: first level decoded softly (Gaussian-limit LLR of the last hop's l=a/delta^2
repetitions), tail from the hard-class value function G_class.npy. Prints best liminf v/delta^2 found as
(value, a, Nb, Kb, e1, G, hard-only value at the same a).
Run after ivbsc_class_bellman.py:  python3 ivbsc_high_noise_soft.py
"""
import numpy as np
from scipy.stats import binom, norm
from scipy.signal import fftconvolve
G=np.load(__import__("os").path.join(__import__("os").path.dirname(__file__),"G_class.npy"))
L=np.linspace(-60.0,np.log(0.5-1e-9),len(G))
def Gh(e): return np.interp(np.log(max(e,1e-300)),L,G,left=0.0)
def fK(e,K): return -0.5*np.expm1(K*np.log1p(-2*e))
def maj(q,N): return binom.sf((N-1)//2,N,q)
z=np.linspace(-40,60,40001); dz=z[1]-z[0]
def soft_err(a,alpha,Nb):
    # Lambda ~ N(2a,4a) given b=theta (=0 wlog); with prob alpha b flipped -> N(-2a,4a)
    pdf=(1-alpha)*norm.pdf(z,2*a,2*np.sqrt(a))+alpha*norm.pdf(z,-2*a,2*np.sqrt(a))
    mu=np.log(((1-alpha)*np.exp(np.minimum(z,700))+alpha)/((1-alpha)+alpha*np.exp(np.minimum(z,700))))
    # density of mu via histogram on grid
    bins=np.linspace(-60,60,6001); db=bins[1]-bins[0]
    h,_=np.histogram(mu,bins=bins,weights=pdf*dz)
    d=h.copy()
    for _ in range(Nb-1):
        d=np.maximum(fftconvolve(d,h),0)
    # support of sum: Nb*bins[0] ...
    centers=Nb*(bins[0]+db/2)+db*np.arange(len(d))
    return d[centers<0].sum()+0.5*d[np.abs(centers)<db/2].sum()
best=None
for a in np.linspace(2.0,9.0,36):
    e0=norm.cdf(-np.sqrt(a))
    hard0=1/(a*(1+Gh(e0)))
    for Nb in [2,3,4,5]:
        for Kb in range(1,12):
            alpha=fK(e0,Kb-1) if Kb>1 else 0.0
            e1=soft_err(a,alpha,Nb)
            Gtot=(Nb-1)/Kb+(Nb/Kb)*Gh(e1)
            val=1/(a*(1+Gtot))
            if best is None or val>best[0]: best=(val,a,Nb,Kb,e1,Gtot,hard0)
print(best)
