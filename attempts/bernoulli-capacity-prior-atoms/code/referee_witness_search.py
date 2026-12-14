#!/usr/bin/env python3
"""Float64 search for the sharpened Poisson-endpoint witnesses (referee, 2026-12-14).

NOT a proof.  It only produces candidate rationals; referee_poisson_certify.py
certifies them with interval arithmetic.  Steps:
  1. truncated dual problem (outputs s <= m) solved by active-set Newton, with
     continuation m = 44, 48, ..., 68 starting from the n=300 KKT prior
     (20261212_prior_n300.txt rescaled by x = n*theta, w = e^{C_n} pi);
  2. full primal problem: atoms + density c x^{-1/2} on [T, inf), continuation
     in the number of atoms, cutoff T scanned;
  3. writes referee_witness_m68_K14.json (dual f_s, shift eta, primal atoms).
Requires numpy, scipy.  Runtime: a few minutes.
"""
import json, os, sys
import numpy as np
from scipy.special import gammaln, exp1, gammaincc
from scipy.integrate import quad
HERE = os.path.dirname(os.path.abspath(__file__))
import numpy as np
from scipy.special import gammaln, exp1, digamma
from scipy.optimize import minimize
EG = np.euler_gamma
EG=np.euler_gamma
def logd(S):
    s=np.arange(S+1); H=np.concatenate([[0.0],np.cumsum(1.0/np.arange(1,S+1))])
    Hm1=np.concatenate([[0.0],H[:-1]])  # H_{s-1}
    return s*Hm1-(1+EG)*s-gammaln(s+1)
def logk(S,x):
    s=np.arange(S+1)[:,None]; x=np.asarray(x,float)[None,:]
    with np.errstate(divide='ignore',invalid='ignore'):
        v=-x+s*np.log(x)-gammaln(s+1)
    v=np.where((x==0)&(s==0),0.0,v); v=np.where((x==0)&(s>0),-np.inf,v)
    return v
def r(x):
    x=np.asarray(x,float); out=np.zeros_like(x); m=x>0; out[m]=x[m]*exp1(x[m]); return out
def solve_trunc(m,X=None,h=0.02):
    if X is None: X=m+10*np.sqrt(m)+30
    xs=np.arange(0,X,h); K=np.exp(logk(m,xs)); d=np.exp(logd(m)); rr=r(xs)
    def f(w):
        a=K@w; a=np.maximum(a,1e-300)
        val=np.sum(a*np.log(a/d)-a+d)+rr@w
        g=K.T@np.log(a/d)+rr
        return val,g
    w0=np.zeros(len(xs)); w0[0]=1.0; w0[1:]=0.5*h/np.sqrt(np.maximum(xs[1:],1))/np.sqrt(2*np.pi*np.e)*2  # rough
    res=minimize(f,w0,jac=True,method='L-BFGS-B',bounds=[(0,None)]*len(xs),options={'maxiter':20000,'ftol':1e-15,'gtol':1e-12})
    w=res.x; a=K@w; g=np.log(a/d)
    G=K.T@g+rr
    dual=np.sum(d*(1-np.exp(g)))
    return res.fun,dual,G.min(),xs,w,g

def kvals(m,x):
    """k_s(x), k_s'(x), k_s''(x) for s=0..m, x array (x>0)"""
    K=np.exp(logk(m+2,x))  # rows 0..m+2 ; use k_{-1}=k_{-2}=0
    Kp=np.vstack([np.zeros((2,K.shape[1])),K])  # Kp[s+2]=k_s
    k=Kp[2:m+3]; k1=Kp[1:m+2]-Kp[2:m+3]; k2=Kp[0:m+1]-2*Kp[1:m+2]+Kp[2:m+3]
    return k,k1,k2
def rder(x):
    x=np.asarray(x,float)
    return x*exp1(x), exp1(x)-np.exp(-x), np.exp(-x)*(1-1/x), np.exp(-x)*(1/x**2+1/x-1)  # r, r', r'', r'''
def state(m,w0,w,x,d):
    k,k1,k2=kvals(m,x)
    a=w0*(np.arange(m+1)==0)+k@w
    g=np.log(a/d)
    return a,g,k,k1,k2
def objective(m,w0,w,x,d):
    a,g,*_=state(m,w0,w,x,d)
    return np.sum(a*g-a+d)+w@rder(x)[0]
def newton_old(m,w0,w,x,d,iters=60,verbose=False):
    for it in range(iters):
        a,g,k,k1,k2=state(m,w0,w,x,d)
        R,R1,R2,R3=rder(x)
        K=len(x)
        # variables: w0, w_1..w_K, x_1..x_K
        e0=(np.arange(m+1)==0).astype(float)
        J=np.zeros((m+1,2*K+1)); J[:,0]=e0; J[:,1:K+1]=k; J[:,K+1:]=k*0+k1*w
        grad=J.T@g; grad[1:K+1]+=R; grad[K+1:]+=w*R1
        Hs=J.T@(J/a[:,None])
        # second derivative terms of a: d2a/dw_i dx_i = k1_i ; d2a/dx_i^2 = w_i k2_i
        for i in range(K):
            c=g@k1[:,i]+R1[i]; Hs[1+i,K+1+i]+=c; Hs[K+1+i,1+i]+=c
            Hs[K+1+i,K+1+i]+=w[i]*(g@k2[:,i]+R2[i])
        step=np.linalg.solve(Hs,-grad)
        lam=1.0
        f0=objective(m,w0,w,x,d)
        while True:
            nw0=w0+lam*step[0]; nw=w+lam*step[1:K+1]; nx=x+lam*step[K+1:]
            if nw0>0 and np.all(nw>0) and np.all(nx>0) and np.all(np.diff(nx)>0):
                if objective(m,nw0,nw,nx,d)<=f0+1e-14*abs(f0) or lam<1e-3: break
            lam/=2
            if lam<1e-12: break
        w0,w,x=nw0,nw,nx
        if verbose: print(it,np.abs(grad).max(),lam)
        if np.abs(grad).max()<1e-15: break
    return w0,w,x,np.abs(grad).max()
def Gfun(m,g,xs):
    k=np.exp(logk(m,xs)); return r(xs)+g@k
def newton(m,w0,w,x,d,iters=200,verbose=False):
    mu=1e-8
    for it in range(iters):
        a,g,k,k1,k2=state(m,w0,w,x,d)
        R,R1,R2,R3=rder(x); K=len(x)
        e0=(np.arange(m+1)==0).astype(float)
        J=np.zeros((m+1,2*K+1)); J[:,0]=e0; J[:,1:K+1]=k; J[:,K+1:]=k1*w
        grad=J.T@g; grad[1:K+1]+=R; grad[K+1:]+=w*R1
        Hs=J.T@(J/a[:,None])
        for i in range(K):
            c=g@k1[:,i]+R1[i]; Hs[1+i,K+1+i]+=c; Hs[K+1+i,1+i]+=c
            Hs[K+1+i,K+1+i]+=w[i]*(g@k2[:,i]+R2[i])
        gm=np.abs(grad).max()
        if gm<1e-15: break
        f0=objective(m,w0,w,x,d)
        ok=False
        for tr in range(40):
            try: step=np.linalg.solve(Hs+mu*np.diag(np.diag(Hs)+1e-12),-grad)
            except np.linalg.LinAlgError: mu*=10; continue
            nw0=w0+step[0]; nw=w+step[1:K+1]; nx=x+step[K+1:]
            if nw0>0 and np.all(nw>0) and np.all(nx>0) and np.all(np.diff(nx)>0):
                f1=objective(m,nw0,nw,nx,d)
                if f1<=f0+1e-15: ok=True; break
            mu*=10
        if not ok: break
        w0,w,x=nw0,nw,nx; mu=max(mu/100,1e-14)
    return w0,w,x,gm
def solve(m,w0,w,x,verbose=False,tol=-1e-14):
    d=np.exp(logd(m))
    for rnd in range(60):
        w0,w,x,res=newton(m,w0,w,x,d)
        # drop tiny atoms
        keep=w>1e-12; w=w[keep]; x=x[keep]
        a,g,*_=state(m,w0,w,x,d)
        xs=np.linspace(1e-6,max(x.max()*2,m*3)+60,400001)
        G=Gfun(m,g,xs)
        if verbose: print('round',rnd,'K',len(x),'res',res,'minG',G.min(),'at',xs[G.argmin()],flush=True)
        if G.min()>tol and res<1e-13: break
        if G.min()<=tol:
            i=G.argmin(); xn=xs[i]
            j=np.searchsorted(x,xn); x=np.insert(x,j,xn); w=np.insert(w,j,1e-4)
    a,g,*_=state(m,w0,w,x,d)
    primal=objective(m,w0,w,x,d); dual=np.sum(d*(1-np.exp(g)))
    return dict(m=m,w0=w0,w=w,x=x,g=g,primal=primal,dual=dual,minG=G.min(),res=res)
def init300():
    A=np.loadtxt(os.path.join(HERE,'20261212_prior_n300.txt'))
    C=2.650002906617786590488
    th,wt=A[:,0],A[:,1]; sel=th<0.5
    x=300*th[sel]; w=np.exp(C)*wt[sel]
    return w[0],w[1:],x[1:]
EG=np.euler_gamma
c=1/np.sqrt(2*np.pi*np.e)
def tail_out(S,T):
    s=np.arange(S+1)
    return c*np.exp(np.log(gammaincc(s+0.5,T))+gammaln(s+0.5)-gammaln(s+1))
def tail_pen(T):
    from scipy.integrate import quad
    return c*quad(lambda x: np.sqrt(x)*exp1(x),T,np.inf,epsabs=1e-30,epsrel=1e-14)[0]
class Full:
    def __init__(s,T,S):
        s.T=T; s.S=S; s.d=np.exp(logd(S)); s.tail=tail_out(S,T); s.tp=tail_pen(T)
    def outputs(s,w0,w,x):
        k,k1,k2=kvals(s.S,x)
        a=s.tail+w0*(np.arange(s.S+1)==0)+k@w
        return a,k,k1,k2
    def obj(s,w0,w,x):
        a,*_=s.outputs(w0,w,x); d=s.d
        return np.sum(a*np.log(a/d)-a+d)+w@rder(x)[0]+s.tp
    def full_newton(s,w0,w,x,iters=100):
        mu=1e-8
        for it in range(iters):
            a,k,k1,k2=s.outputs(w0,w,x); g=np.log(a/s.d)
            R,R1,R2,R3=rder(x); K=len(x); m=s.S
            e0=(np.arange(m+1)==0).astype(float)
            J=np.zeros((m+1,2*K+1)); J[:,0]=e0; J[:,1:K+1]=k; J[:,K+1:]=k1*w
            grad=J.T@g; grad[1:K+1]+=R; grad[K+1:]+=w*R1
            Hs=J.T@(J/a[:,None])
            for i in range(K):
                cc=g@k1[:,i]+R1[i]; Hs[1+i,K+1+i]+=cc; Hs[K+1+i,1+i]+=cc
                Hs[K+1+i,K+1+i]+=w[i]*(g@k2[:,i]+R2[i])
            gm=np.abs(grad).max()
            if gm<1e-15: break
            f0=s.obj(w0,w,x); ok=False
            for tr in range(40):
                step=np.linalg.solve(Hs+mu*np.diag(np.diag(Hs)+1e-12),-grad)
                nw0=w0+step[0]; nw=w+step[1:K+1]; nx=x+step[K+1:]
                if nw0>0 and np.all(nw>0) and np.all(nx>0) and np.all(np.diff(nx)>0):
                    if s.obj(nw0,nw,nx)<=f0+1e-16: ok=True; break
                mu*=10
            if not ok: break
            w0,w,x=nw0,nw,nx; mu=max(mu/100,1e-14)
        return w0,w,x,gm


def nxt(xl):
    tau = 2 * np.sqrt(xl); tn = tau + 3.7 * tau**(-1 / 3); return (tn / 2)**2


def main():
    # 1. truncated duals by continuation in m
    prev = None
    for m in range(44, 69, 4):
        if prev is None:
            w0, w, x = init300(); sel = x < m + 2 * np.sqrt(m); w, x = w[sel], x[sel]
        else:
            w0, w, x = prev['w0'], prev['w'], prev['x']
        S = solve(m, w0, w, x, tol=-1e-15)
        ok = S['res'] < 1e-12 and S['g'][-1] > 0
        print('m', m, 'dual', S['dual'], 'res', S['res'], 'g_m', S['g'][-1], 'ok', ok, flush=True)
        if ok:
            prev = S
    D = prev
    # 2. full primal: T=80 from the n=300 profile, then add atoms with the spacing law
    w0, w, x = init300(); sel = x < 80 + 3 * np.sqrt(80); w, x = w[sel], x[sel]
    for T in (80.0, 90.0):
        P = Full(T, int(6 * T + 400))
        for _ in range(5):
            w0, w, x, res = P.full_newton(w0, w, x, iters=200) if hasattr(P, 'full_newton') else P.newton(w0, w, x, iters=200)
    w, x = w[x < 100], x[x < 100]
    best = None
    while len(x) <= 14:
        for dT in np.arange(-1.0, 6.01, 1.0) if len(x) == 14 else [None]:
            T = x[-1] + (0.5 * (nxt(x[-1]) - x[-1]) if dT is None else dT)
            P = Full(T, int(5 * T + 400))
            w0b, wb, xb = w0, w.copy(), x.copy()
            for _ in range(4):
                w0b, wb, xb, res = P.full_newton(w0b, wb, xb, iters=200)
            ub = P.obj(w0b, wb, xb)
            print('K', len(xb), 'T', round(T, 3), 'UB', ub, 'res', res, flush=True)
            if len(x) == 14 and res < 1e-12 and (best is None or ub < best[0]):
                best = (ub, T, w0b, wb, xb)
        if len(x) < 14:
            w0, w, x = w0b, wb, xb
            xn = nxt(x[-1]); x = np.append(x, xn); w = np.append(w, c * (xn - x[-2]) / np.sqrt(xn))
        else:
            break
    ub, T, w0, w, x = best
    out = {'dual_m': int(D['m']), 'dual_f': ['0'] + [repr(float(v)) for v in D['g'][1:]],
           'dual_shift': '1e-11', 'dual_touch_points': [repr(float(v)) for v in D['x']],
           'primal_w0': repr(float(w0)), 'primal_x': [repr(float(v)) for v in x],
           'primal_w': [repr(float(v)) for v in w], 'primal_T': repr(float(T))}
    path = os.path.join(HERE, 'referee_witness_m68_K14.regen.json')
    json.dump(out, open(path, 'w'), indent=1)
    print('float dual', D['dual'], 'float primal', ub, '->', path)


if __name__ == '__main__':
    main()
