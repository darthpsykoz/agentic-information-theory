# Remark 6 sketch: rank-one C, any W with ||C+W||<1, ||C-W||<1  =>  exists K with X^T X < diag(K,I-K)?
import numpy as np, cvxpy as cp
rng=np.random.default_rng(3)
worst=np.inf; fails=0; full_fails=0
def test(C,W,d2):
    X=np.hstack([C,W]); K=cp.Variable((d2,d2),symmetric=True); t=cp.Variable()
    Dl=cp.bmat([[K,np.zeros((d2,d2))],[np.zeros((d2,d2)),np.eye(d2)-K]])
    p=cp.Problem(cp.Maximize(t),[Dl-X.T@X-t*np.eye(2*d2)>>0]); p.solve(solver='CLARABEL')
    return t.value
for trial in range(1500):
    d1=int(rng.choice([2,3])); d2=int(rng.choice([2,3]))
    sig=rng.uniform(0.05,0.99)
    e=rng.standard_normal(d1); e/=np.linalg.norm(e); f=rng.standard_normal(d2); f/=np.linalg.norm(f)
    C=sig*np.outer(e,f)
    W=rng.standard_normal((d1,d2))*rng.uniform(0.1,2)
    # scale W so that max(||C+W||,||C-W||) ~ 0.999 (bisection in scale)
    lo,hi=0,1
    while max(np.linalg.norm(C+hi*W,2),np.linalg.norm(C-hi*W,2))<0.999: hi*=2
    for _ in range(60):
        m=(lo+hi)/2
        if max(np.linalg.norm(C+m*W,2),np.linalg.norm(C-m*W,2))<0.999: lo=m
        else: hi=m
    Wt=lo*W
    if max(np.linalg.norm(C+Wt,2),np.linalg.norm(C-Wt,2))>=1: continue
    tv=test(C,Wt,d2)
    worst=min(worst,tv)
    if tv<=1e-9: fails+=1
# contrast: full-rank C
for trial in range(300):
    d=2; C=np.diag(rng.uniform(0.3,0.99,2)); U,_=np.linalg.qr(rng.standard_normal((2,2))); C=U@C
    W=rng.standard_normal((2,2)); lo,hi=0,1
    while max(np.linalg.norm(C+hi*W,2),np.linalg.norm(C-hi*W,2))<0.999: hi*=2
    for _ in range(60):
        m=(lo+hi)/2
        if max(np.linalg.norm(C+m*W,2),np.linalg.norm(C-m*W,2))<0.999: lo=m
        else: hi=m
    if test(C,lo*W,2)<=1e-9: full_fails+=1
print("rank-one C: min slack t over trials =",worst," failures =",fails)
print("full-rank C (2x2): failures out of 300 =",full_fails)
