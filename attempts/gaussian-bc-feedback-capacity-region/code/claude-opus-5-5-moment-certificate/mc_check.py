"""Independent Monte Carlo of the scheme in ORIGINAL letter-by-letter form (no reduction).
Checks the exact engine's moments and energy within MC error."""
import numpy as np, sys
from cert import build, moments, E1, E2
def sim(prm, N, seed=0):
    rng=np.random.default_rng(seed)
    R0,R1=prm["R0"],prm["R1"]; s1=prm["s1sq"]; s2=prm["s2sq"]; a1,a2=1/s1,1/s2
    eps,c0,c1,r1,r2,z=(prm[k] for k in ("eps","c0","c1","rho1","rho2","zeta"))
    U1=rng.choice([-1.,1.],N); U2=rng.choice([-1.,1.],N)
    n=R0+R1+1; Z1=rng.standard_normal((n,N))*np.sqrt(s1); Z2=rng.standard_normal((n,N))*np.sqrt(s2)
    Y1=np.zeros((n,N)); Y2=np.zeros((n,N)); energy=np.zeros(N)
    for i in range(n):
        if i<R0:
            X=-eps*c0*U2 - eps**2*a2*c0**2*Y2[:i].sum(0)
        elif i<R0+R1:
            S10=Y1[:R0].sum(0)
            X=eps*c1*U1 - eps**2*a1*c1**2*Y1[R0:i].sum(0) - eps**2*z*U1*U2*S10
        else:
            S10=Y1[:R0].sum(0); S20=Y2[:R0].sum(0); S11=Y1[R0:R0+R1].sum(0); S21=Y2[R0:R0+R1].sum(0)
            X=eps*(-r1*U1*S10 + r2*U2*S21) + eps**2*(a1*r1*c1*S10*S11 + a2*r2*c0*S21*S20)
        energy=energy+X**2; Y1[i]=X+Z1[i]; Y2[i]=X+Z2[i]
    S10=Y1[:R0].sum(0); S20=Y2[:R0].sum(0); S11=Y1[R0:R0+R1].sum(0); S21=Y2[R0:R0+R1].sum(0)
    F1=a1*(c1*S11 - r1*S10*Y1[-1]); F2=a2*(-c0*S20 + r2*S21*Y2[-1])
    def mom(F,U):
        out=[]
        for v in (U*F,F**2,F**4,F**6):
            out.append((v.mean(), v.std()/np.sqrt(N)))
        return out
    return (energy.mean(), energy.std()/np.sqrt(N)), mom(F1,U1), mom(F2,U2)
prm=dict(R0=6,R1=5,s1sq=1.5,s2sq=0.75,c0=1.1,c1=0.9,rho1=0.45,rho2=0.35,zeta=0.2,eps=0.15)
b=build(prm,float)
ex1=moments(b["F1"],b["u1"],b["var"]); ex2=moments(b["F2"],b["u2"],b["var"])
# internal consistency of E2 vs E1
print("E2 vs E1 check:", E2(b["F1"],b["var"]), E1(b["F1"]*b["F1"],b["var"]))
en,m1,m2=sim(prm,2_000_000)
print("energy exact",b["E"],"MC",en[0],"+-",en[1],"z=%+.2f"%((en[0]-b["E"])/en[1]))
for nm,ex,mc in (("rx1",ex1,m1),("rx2",ex2,m2)):
    for k,(e,(m,se)) in enumerate(zip(ex,mc)):
        print(f"{nm} moment{k}: exact {e:.6f}  MC {m:.6f} +- {se:.6f}  z={(m-e)/se:+.2f}")
