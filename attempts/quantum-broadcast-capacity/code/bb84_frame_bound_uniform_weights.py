"""Dead-end check for 2026-12-12-claude-opus-5-5-frame-dual-certificates.md:
the data-processing certificate with UNIFORM weights w = 1 (frame operator S_g = sum_u phi_u phi_u^T),
Lambda_n = max_g max_u <phi_u|log2 S_g|phi_u>, is tight at n = 1 but exceeds n*Gamma at n = 2.
Run: python3 bb84_frame_bound_uniform_weights.py 1 ; python3 bb84_frame_bound_uniform_weights.py 2
"""
import itertools, math, sys, numpy as np
s2=math.sqrt(.5)
PSI=np.array([[[1,0.],[0,1.]],[[s2,s2],[s2,-s2]]])  # PSI[u][v]
h=lambda p:-p*math.log2(p)-(1-p)*math.log2(1-p)
G1=1-h((1+s2)/2)
n=int(sys.argv[1])
us=list(itertools.product([0,1],repeat=n))
vs=list(itertools.product([0,1],repeat=n))
def vec(u,v):
    w=np.array([1.])
    for i in range(n): w=np.kron(w,PSI[u[i]][v[i]])
    return w
VEC={(u,v):vec(u,v) for u in us for v in vs}
free=[u for u in us if u!=tuple([0]*n) and u!=tuple([1]*n)]
best=-9;arg=None;cnt=0
batch=[];meta=[]
def flush():
    global best,arg
    Phi=np.array(batch)            # (B, 2^n strings, dim)
    S=np.einsum('bki,bkj->bij',Phi,Phi)
    e,U=np.linalg.eigh(S)
    L=np.log2(np.clip(e,1e-300,None))
    # <phi_k|log S|phi_k> = sum_j |<phi_k|U_j>|^2 L_j
    ov=np.einsum('bki,bij->bkj',Phi,U)**2
    val=np.einsum('bkj,bj->bk',ov,L).max(axis=1)
    i=int(val.argmax())
    if val[i]>best: best=float(val[i]);arg=meta[i]
    batch.clear();meta.clear()
for choice in itertools.product(range(len(vs)),repeat=len(free)):
    g={tuple([0]*n):vs[0],tuple([1]*n):vs[0]}
    for u,c in zip(free,choice): g[u]=vs[c]
    batch.append([VEC[(u,g[u])] for u in us]); meta.append(choice)
    if len(batch)>=20000: flush()
if batch: flush()
print(f"n={n}: Lambda_n = max_g max_u <phi_u|log2 S_g|phi_u> = {best:.15f}; n*Gamma = {n*G1:.15f}; excess = {best-n*G1:.3e}; argmax choice={arg}")
