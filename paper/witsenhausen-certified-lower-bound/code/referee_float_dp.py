#!/usr/bin/env python3
# Referee cross-check (floating point, NOT certified): independent re-implementation of the finite
# minimization Phi(w(r)) with point-evaluated tables (midpoint rule, dy = 0.01, no envelopes, no directed
# rounding) and the same grid, overflow state and envelope ranges.  Expected: value slightly ABOVE the
# certified Phi_j (the certified tables are lower envelopes).  Usage: python3 referee_float_dp.py <r>
# Independent float re-implementation (no envelopes, midpoint quadrature) of the finite problem Phi(w(r)).
import numpy as np, sys, time
h=0.02; K=128; d=K*h; n=8; S=225; M=4.5; k2=0.04; P=125; Q=450
r=float(sys.argv[1])
N=2*n+1
w=np.exp(-((r+(np.arange(N)-n)*d)**2)/50.0)
phi=lambda x: np.exp(-x*x/2)/np.sqrt(2*np.pi)
dy=0.01
Gmax=K+2*S
def Ftab(a,b):
    out=np.zeros(Gmax+1)
    for g in range(1,Gmax+1):
        t=g*h; y=np.arange(-8,t+8,dy)+dy/2
        A=a*phi(y); B=b*phi(y-t)
        out[g]=t*t*np.sum(A*B/(A+B))*dy
    return out
y=np.arange(-8,9+8,dy)+dy/2
def DLtab(l,a,b):
    T=np.zeros((P+1,Q+1))
    if l==0: return T
    A=a*phi(y)
    for gi in range(P+1):
        A1=l*phi(y+gi*h)
        for ti in range(Q+1):
            t=ti*h; B=b*phi(y-t)
            T[gi,ti]=t*t*np.sum(A1*B*B/((A+A1+B)*(A+B)))*dy
    return T
def DRtab(a,b,c):
    T=np.zeros((Q+1,P+1))
    if c==0: return T
    A=a*phi(y)
    for ti in range(Q+1):
        t=ti*h; B=b*phi(y-t)
        for gi in range(P+1):
            B1=c*phi(y-t-gi*h)
            T[ti,gi]=t*t*np.sum(B1*A*A/((A+B+B1)*(A+B)))*dy
    return T
t0=time.time()
F=[Ftab(w[i],w[i+1]) for i in range(N-1)]
DL=[DLtab(w[i-1] if i>=1 else 0.0,w[i],w[i+1]) for i in range(N-1)]
DR=[DRtab(w[i],w[i+1],w[i+2] if i+2<N else 0.0) for i in range(N-1)]
print('tables',time.time()-t0,flush=True)
U=np.arange(-S,S+1)*h; NU=len(U); OV=NU
ctrl=np.append(k2*U*U,k2*M*M)
J=np.arange(-S,S+1)
Gap=K+J[None,:]-J[:,None]   # gap from state a (row) to b (col)
def Dlookup(i,ga,gb):
    # DL_i(t_{i-1}=ga, t_i=gb) + DR_{i-1}(t_{i-1}=ga, t_i=gb), zero outside ranges
    val=np.zeros(np.broadcast(ga,gb).shape)
    m1=(ga<=P)&(gb<=Q)&(ga>=0)&(gb>=0)
    val[m1]+=DL[i][np.broadcast_to(ga,val.shape)[m1],np.broadcast_to(gb,val.shape)[m1]]
    m2=(ga<=Q)&(gb<=P)&(ga>=0)&(gb>=0)
    val[m2]+=DR[i-1][np.broadcast_to(ga,val.shape)[m2],np.broadcast_to(gb,val.shape)[m2]]
    return val
INF=np.inf
V=np.full((NU+1,NU+1),0.0)
V[:NU,:NU]=np.where(Gap>=0,F[0][np.clip(Gap,0,Gmax)],INF)
V+=w[0]*ctrl[:,None]+w[1]*ctrl[None,:]
for i in range(1,N-1):
    Vn=np.full((NU+1,NU+1),INF)
    for b in range(NU):
        ga=Gap[:,b]; gb=Gap[b,:]
        D=Dlookup(i,ga[:,None],gb[None,:])
        cand=(V[:NU,b][:,None]+D).min(0)
        cand=np.minimum(cand,V[OV,b])
        Vn[b,:NU]=np.where(gb>=0,F[i][np.clip(gb,0,Gmax)]+cand,INF)
        Vn[b,OV]=V[:,b].min()
    Vn[OV,:]=V[:,OV].min()
    V=Vn+w[i+1]*ctrl[None,:]
print('r=%g Phi_float=%.9f sumw=%.6f time %.0f'%(r,V.min(),w.sum(),time.time()-t0))
