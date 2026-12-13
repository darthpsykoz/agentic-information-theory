import sys, numpy as np
from e2e import *
import e2e
def cert_r1(E,L,M,d1):
    n=E.shape[0]; d2=n-d1
    T=np.zeros((n,n)); T[:d1,:d1]=np.linalg.inv(msqrt(E[:d1,:d1])); T[d1:,d1:]=np.linalg.inv(msqrt(E[d1:,d1:]))
    Ti=np.linalg.inv(T); En=T@E@T.T; Ln=Ti.T@L@Ti
    C=En[:d1,d1:]; U,sv,Vt=np.linalg.svd(C); sig=sv[0]; e=U[:,0]; f=Vt[0]
    s=sig**2; L1=Ln[:d1,:d1]; ell=L1@e; l1=e@ell
    v=sig*(ell-s*l1*e); tau=np.linalg.norm(ell-l1*e)
    g=(1-s)*(1-s*l1) if l1>1e-12 else 0.5*(1-s)
    best=None
    for kap in [1e-6,1e-5,1e-4,1e-3,1e-2]:
        G1=np.outer(v,v)/g+kap*np.eye(d1); G2=g*np.outer(f,f)+0.5*(np.eye(d2)-np.outer(f,f))
        G=np.zeros((n,n)); G[:d1,:d1]=G1; G[d1:,d1:]=G2
        Go=Ti@G@Ti.T
        m=min(mineig(Go),mineig(E-Go),mineig(E@L@E+M-E+Go))
        if best is None or m>best[0]: best=(m,Go)
    lhs=s*(1+(1-s)*l1)**2+s*tau**2
    return sig,l1,lhs,best
N=int(sys.argv[2]); k=0
while k<N:
    d1,d2=[(2,2),(3,2),(3,3),(2,3)][k%4]
    S,D1,_=rand_inst(d1,d2,rank1=True)
    A=np.linalg.inv(S); CX=np.linalg.inv(A[d1:,d1:])  # Cov(X2|X1)
    R=e2e.rng.standard_normal((d2,d2)); X=R@R.T; X=X/np.linalg.eigvalsh(X).max()
    Ch=msqrt(CX); D2=sym(Ch@(0.05*np.eye(d2)+0.9*X)@Ch)  # D2 < Cov(X2|X1)
    reg=regime(S,d1,D1,D2)
    B,f=dca(S,d1,D1,D2)
    E=np.linalg.inv(A+B)
    L,M,res=kkt_mult(E,B,D1,D2,d1)
    sig,l1,lhs,best=cert_r1(E,L,M,d1)
    Go=best[1]; Z=np.linalg.inv(np.linalg.inv(Go)-np.linalg.inv(E)); Z=(Z+Z.T)/2
    ps=psi(S,Z,D1,D2,d1)
    print(f"({d1},{d2}) {reg} 2RBT={f:.6f} kktres={res:.1e} minEigB2={np.linalg.eigvalsh(B[d1:,d1:]).min():.2e} rankB1={np.linalg.matrix_rank(B[:d1,:d1],1e-6)} sig={sig:.3f} l1={l1:.3f} cond_lhs={lhs:.4f}<1 certmin={best[0]:.2e} Psi_Z={ps:.6f} gap={f-ps:.1e}",flush=True)
    k+=1
