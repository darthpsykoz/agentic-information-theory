import sys, time
from cert import *
from scipy.optimize import minimize_scalar

def Kcf(R0,R1,s1sq,s2sq,c0,c1,r1,r2,z):
    return (2*R0*R1*r1*r2*c0*c1 + R0*R1*s1sq*(2*r1*r2*z - z*z) - R0*R1*(s1sq+s2sq)*r1**2*r2**2
            - R0*c0**4/(2*s2sq) - R1*c1**4/(2*s1sq) - 1.5*(R0*R0*s1sq*r1**4 + R1*R1*s2sq*r2**4))

def W(prm):
    b = build(prm, float)
    out=[]
    for F,u,sig in ((b["F1"],b["u1"],b["s1"]),(b["F2"],b["u2"],b["s2"])):
        m = moments(F,u,b["var"])
        r = minimize_scalar(lambda s: -lb(m,s), bounds=(0, 5*prm["eps"]), method="bounded", options={"xatol":1e-14})
        out.append(sig*(-r.fun))
    return out[0]+out[1], b["E"]

for prm0 in [dict(R0=1,R1=1,s1sq=1,s2sq=1,c0=1,c1=1,rho1=.5,rho2=.5,zeta=.25),
             dict(R0=5,R1=5,s1sq=1,s2sq=1,c0=1,c1=1,rho1=.5,rho2=.5,zeta=.25),
             dict(R0=3,R1=4,s1sq=2,s2sq=.5,c0=.8,c1=1.1,rho1=.6,rho2=.4,zeta=.3)]:
    K = Kcf(prm0["R0"],prm0["R1"],prm0["s1sq"],prm0["s2sq"],prm0["c0"],prm0["c1"],prm0["rho1"],prm0["rho2"],prm0["zeta"])
    print("params",prm0,"Gemini K(6) =",K)
    for eps in (0.1,0.05,0.025,0.0125):
        prm=dict(prm0,eps=eps); t=time.time()
        w,E = W(prm)
        print(f"  eps={eps}: W_lb={w:.12e} E={E:.12e}  2(W_lb-E/2)/eps^4 = {2*(w-E/2)/eps**4:.6f}  ({time.time()-t:.1f}s)")
