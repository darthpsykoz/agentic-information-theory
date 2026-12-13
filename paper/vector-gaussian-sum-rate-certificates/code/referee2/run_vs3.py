import sys, numpy as np
from e2e import *
import e2e
N=int(sys.argv[2]) if len(sys.argv)>2 else 10
cases=[]; tries=0
while len(cases)<N and tries<200000:
    tries+=1
    d1=int(e2e.rng.choice([2,3,4]))
    n=d1+1
    R=e2e.rng.standard_normal((n,n)); S=R@R.T+0.1*np.eye(n)
    S11=S[:d1,:d1]
    # D1 = S11^{1/2} U diag(eigs in (0,1)) U^T S11^{1/2}, wide spread
    U,_=np.linalg.qr(e2e.rng.standard_normal((d1,d1)))
    ev=np.exp(e2e.rng.uniform(np.log(1e-3),np.log(0.99),d1))
    R11=msqrt(S11); D1=sym(R11@U@np.diag(ev)@U.T@R11)
    D2=np.array([[S[d1,d1]*np.exp(e2e.rng.uniform(np.log(1e-3),0))]])
    if regime(S,d1,D1,D2)=='D3': cases.append(('D3',d1,S,D1,D2))
print("tries",tries,flush=True)
nsing=0
for name,d1,S,D1,D2 in cases:
    B,f=dca(S,d1,D1,D2)
    E=np.linalg.inv(np.linalg.inv(S)+B)
    L,M,res=kkt_mult(E,B,D1,D2,d1)
    sig,dist,best=cert_vs(E,L,M,d1)
    if best is None:
        print("NO CERT", sig, dist); continue
    Go=best[1]; P=np.linalg.inv(E)
    Z=np.linalg.inv(np.linalg.inv(Go)-P); Z=(Z+Z.T)/2
    ps=psi(S,Z,D1,D2,d1)
    rb1=np.linalg.matrix_rank(B[:d1,:d1],1e-6); b2=B[d1,d1]
    print(f"d1={d1} 2RBT={f:.6f} kktres={res:.1e} rankB1={rb1} b2={b2:.2e} sig={sig:.4f} dist={dist:.4f} delta={delta(sig):.4f} certmin={best[0]:.2e} Psi_Z={ps:.6f} gap={f-ps:.1e}",flush=True)
