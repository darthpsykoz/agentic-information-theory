#!/usr/bin/env python3
"""Exploratory (float64, NOT certified) companions to cluster_split_cert.py.
  edge_bound(d): residue-genie + nearest-neighbour edge relaxation (the relaxation of 2026-12-12-codex-new-r1-b.md),
                 grid h=0.02, |u|<=5.5, 41 residues on [0,d/2].
  run(d):        (edge value at 13 residues, best genie cost with the EXACT chain mmse found by L-BFGS-B from
                 the edge-DP optimum, u=0 and 54 quantizer starts) -- an UPPER estimate of the residue-genie value.
Usage: python3 residue_genie_explore.py edge 4.08 2.6   |   python3 residue_genie_explore.py full 2.5
"""
import numpy as np, sys
from scipy.optimize import minimize
SQ2PI=np.sqrt(2*np.pi)
# Gauss-Hermite (probabilists) nodes for E f(Z)
zn,zw=np.polynomial.hermite_e.hermegauss(160); zw=zw/zw.sum()
yy=np.linspace(-14,14,5601); dy=yy[1]-yy[0]
phi=np.exp(-yy**2/2)/SQ2PI
def G(t,lam):
    # binary Bayes risk per sqrt(ab): t^2/2 e^{-t^2/8} E sech(tZ/2+lam); computed via direct y-integration
    t=np.asarray(t)[:,None]
    arg=t*yy[None,:]/2+lam
    s=1/np.cosh(np.clip(arg,-700,700))
    return (t[:,0]**2/2*np.exp(-t[:,0]**2/8))*(s*phi[None,:]).sum(1)*dy
def edge_bound(d,h=0.02,M=5.5,n=None,nr=41,k2=0.04,sig=5.0,ret=False):
    if n is None: n=int(np.ceil(4.6*sig/d))+1
    u=np.round(np.arange(-M,M+h/2,h),10); nu=len(u)
    tgrid=np.round(np.arange(0,d+2*M+h/2,h),10)
    idx=np.rint((d+u[None,:]-u[:,None])/h).astype(int)  # gap index
    valid=idx>=0
    idxc=np.clip(idx,0,None)
    rs=np.linspace(0,d/2,nr)
    vals=[]
    for r in rs:
        x=r+d*np.arange(-n,n+1)
        w=np.exp(-x**2/(2*sig**2))
        v=w[0]*k2*u**2
        for i in range(len(x)-1):
            a,b=w[i],w[i+1]
            lam=0.5*np.log(b/a)
            Gt=np.sqrt(a*b)*G(tgrid,lam)
            E=np.where(valid,Gt[idxc],np.inf)
            v=(v[:,None]+E).min(0)+b*k2*u**2
        vals.append(v.min())
    vals=np.array(vals)
    # trapezoid over r in [0,d/2], symmetric => integral over [-d/2,d/2] = 2*int_0^{d/2}
    I=2*np.trapezoid(vals,rs)
    return I/(sig*SQ2PI) if not ret else (I/(sig*SQ2PI),rs,vals)
YF=np.linspace(-40,40,8001); DYF=YF[1]-YF[0]
def chain_risk(s,w):
    W=w[:,None]*np.exp(-(YF[None,:]-s[:,None])**2/2)/SQ2PI
    S0=W.sum(0)+1e-300; S1=(W*s[:,None]).sum(0); S2=(W*s[:,None]**2).sum(0)
    return (S2-S1**2/S0).sum()*DYF
def chain_risk_grad(s,w):
    W=w[:,None]*np.exp(-(YF[None,:]-s[:,None])**2/2)/SQ2PI
    S0=W.sum(0)+1e-300; S1=(W*s[:,None]).sum(0); S2=(W*s[:,None]**2).sum(0)
    R=(S2-S1**2/S0).sum()*DYF
    m=S1/S0
    # dW_j/ds_j = W_j (y-s_j)
    dW=W*(YF[None,:]-s[:,None])
    # integrand f = S2 - S1^2/S0 ; df/ds_j = dW_j s_j^2 + 2W_j s_j - 2 m (dW_j s_j + W_j) + m^2 dW_j
    g=(dW*s[:,None]**2+2*W*s[:,None]-2*m[None,:]*(dW*s[:,None]+W)+m[None,:]**2*dW).sum(1)*DYF
    return R,g
def J_r(u,x,w,k2=0.04):
    s=x+u
    R,g=chain_risk_grad(s,w)
    return (w*k2*u**2).sum()+R, 2*k2*w*u+g
def edge_dp(x,w,d,h=0.02,M=5.5,k2=0.04):
    u=np.round(np.arange(-M,M+h/2,h),10)
    tgrid=np.round(np.arange(0,d+2*M+h/2,h),10)
    idx=np.rint((d+u[None,:]-u[:,None])/h).astype(int); valid=idx>=0; idxc=np.clip(idx,0,None)
    v=w[0]*k2*u**2; back=[]
    for i in range(len(x)-1):
        a,b=w[i],w[i+1]; Gt=np.sqrt(a*b)*G(tgrid,0.5*np.log(b/a))
        E=np.where(valid,Gt[idxc],np.inf); T=v[:,None]+E
        back.append(T.argmin(0)); v=T.min(0)+b*k2*u**2
    j=v.argmin(); path=[j]
    for bk in reversed(back): j=bk[j]; path.append(j)
    return v.min(), u[np.array(path[::-1])]
def run(d,nr=13,sig=5.0,verbose=False):
    n=int(np.ceil(4.6*sig/d))+1
    rs=np.linspace(0,d/2,nr); ev=[];fv=[]
    for r in rs:
        x=r+d*np.arange(-n,n+1); w=np.exp(-x**2/(2*sig**2))
        e,u0=edge_dp(x,w,d)
        best=np.inf
        starts=[u0,np.zeros_like(x)]
        for step in np.arange(5.0,9.01,0.5):
            for off in np.linspace(0,step,6,endpoint=False):
                q=np.round((x-off)/step)*step+off; starts.append(q-x)
        for st in starts:
            res=minimize(J_r,st,args=(x,w),jac=True,method='L-BFGS-B',options={'maxiter':300})
            best=min(best,res.fun)
        ev.append(e); fv.append(best)
        if verbose: print(r,e,best,flush=True)
    c=2/(sig*SQ2PI)
    return c*np.trapezoid(ev,rs), c*np.trapezoid(fv,rs)

if __name__ == "__main__":
    mode = sys.argv[1]
    for d in map(float, sys.argv[2:]):
        print(d, edge_bound(d) if mode == 'edge' else run(d), flush=True)
