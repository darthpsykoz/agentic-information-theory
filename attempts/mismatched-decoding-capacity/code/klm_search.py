"""k-letter LM rate search for the Scarlett-Somekh-Baruch-Martinez-Guillen i Fabregas (2015) channel (9).
Attempt: 2026-12-13-claude-opus-5-5-resampling-reach.md, Claim 8 (numerical evidence, NOT certified).
Maximizes the Merhav et al. dual  F(Q,s,a)=sum Q W log[q^s e^a / sum_xbar Q q^s e^a]  jointly over
(Q on {0,1}^k, s>=0, a) with L-BFGS from random starts. Every returned value is a valid LM lower bound
up to floating error; failure to exceed C_LM^(1) is only evidence (non-concave landscape).
Run: python3 klm_search.py  (seed 0; starts per k: 300, 300, 150, 60)."""
import numpy as np, itertools, sys
from scipy.optimize import minimize

W1 = np.array([[0.97,0.03,0.0],[0.1,0.1,0.8]])
q1 = np.array([[1,1,1],[1,0.5,1.36]])

def product(k):
    xs = list(itertools.product(range(2),repeat=k)); ys=list(itertools.product(range(3),repeat=k))
    W = np.array([[np.prod([W1[x[i],y[i]] for i in range(k)]) for y in ys] for x in xs])
    L = np.array([[np.sum([np.log(q1[x[i],y[i]]) for i in range(k)]) for y in ys] for x in xs])
    return W, L, xs

def F_and_grad(theta, W, L):
    nx = W.shape[0]
    th = theta[:nx]; s = theta[nx]; a = theta[nx+1:]
    Q = np.exp(th-th.max()); Q/=Q.sum()
    E = s*L + a[:,None]                 # nx x ny
    Emax = E.max(0)
    Ex = np.exp(E-Emax)
    Z = (Q[:,None]*Ex).sum(0)            # scaled
    logZ = np.log(Z)+Emax
    PY = Q@W
    F = np.sum(Q[:,None]*W*E) - np.sum(PY*logZ)
    post = Q[:,None]*Ex/Z                # posterior
    ga = Q - (post*PY).sum(1)
    gs = np.sum(Q[:,None]*W*L) - np.sum(PY*(post*L).sum(0))
    gQ = (W*E).sum(1) - W@logZ - (PY*Ex/Z).sum(1)
    gth = Q*(gQ - Q@gQ)
    return F, np.concatenate([gth,[gs],ga])

def search(k, N, seed=0):
    W,L,xs=product(k); nx=W.shape[0]; rng=np.random.default_rng(seed); best=(-1,None)
    for t in range(N):
        if t==0:
            Q1=np.array([0.75597,0.24403]); th=np.array([np.sum([np.log(Q1[x[i]]) for i in range(k)]) for x in xs]); s0=9.0; a0=np.zeros(nx)
        else:
            th=rng.normal(size=nx)*rng.uniform(0.5,4); s0=rng.uniform(0.5,12); a0=rng.normal(size=nx)
        x0=np.concatenate([th,[s0],a0])
        with np.errstate(all='ignore'):
            r=minimize(lambda v:(lambda F,g:(-F,-g))(*F_and_grad(v,W,L)),x0,jac=True,method='L-BFGS-B',
                bounds=[(None,None)]*nx+[(0,None)]+[(None,None)]*nx,options={'maxiter':20000,'gtol':1e-13,'ftol':1e-16})
        v=-r.fun/k
        if np.isfinite(v) and v>best[0]: best=(v,r.x)
    th=best[1][:nx]; Q=np.exp(th-th.max()); Q/=Q.sum()
    Qprod=np.array([np.prod([[0.75597,0.24403][x[i]] for i in range(k)]) for x in xs])
    return best[0], Q, np.abs(Q-Qprod).max()

if __name__=="__main__":
    for k,N in [(1,50),(2,300),(3,300),(4,60)]:
        v,Q,dev=search(k,N)
        print(f"k={k} starts={N}: best (1/k) I_LM = {v:.12f} nats; max|Q - Q1^(x)k| = {dev:.1e}", flush=True)
