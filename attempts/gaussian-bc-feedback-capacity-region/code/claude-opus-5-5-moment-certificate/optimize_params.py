import sys, time, numpy as np
from cert import *
from scipy.optimize import minimize_scalar, minimize
def Wratio(prm, ret=False):
    b = build(prm, float); out=[]; ss=[]
    for F,u,sig in ((b["F1"],b["u1"],b["s1"]),(b["F2"],b["u2"],b["s2"])):
        m = moments(F,u,b["var"])
        r = minimize_scalar(lambda s: -lb(m,s), bounds=(0, 20*prm["eps"]), method="bounded", options={"xatol":1e-12})
        out.append(sig*(-r.fun)); ss.append(r.x)
    W=out[0]+out[1]
    return (W/b["E"], ss, W, b["E"]) if ret else W/b["E"]
R=int(sys.argv[1]); s1sq=float(sys.argv[2]); s2sq=float(sys.argv[3]); mode=sys.argv[4]
names={"sym":["c","rho","zeta","eps"],"gen":["c0","rho1","rho2","zeta","eps"],
       "full":["c0","rho1","rho2","zeta","eps","k0","k1","m1","m2"]}[mode]
def prm_of(x):
    d=dict(R0=R,R1=R,s1sq=s1sq,s2sq=s2sq,c1=1.0); xx=dict(zip(names,x))
    if mode=="sym": xx=dict(c0=xx["c"],rho1=xx["rho"],rho2=xx["rho"],zeta=xx["zeta"],eps=xx["eps"])
    d.update(xx); return d
t=time.time(); Wratio(prm_of([1,.5,.25,.05][:4] if mode=="sym" else [1,.5,.5,.25,.05]+([1,1,.5,.5] if mode=="full" else []))); print("eval time",time.time()-t,flush=True)
x0=[float(v) for v in sys.argv[5].split(",")]
f=lambda x: -(Wratio(prm_of(x))-0.5)
r=minimize(f,x0,method="Nelder-Mead",options=dict(maxiter=int(sys.argv[6]),xatol=1e-8,fatol=1e-14,adaptive=True))
print("R",R,"sig",s1sq,s2sq,mode,"margin",-r.fun, "x=",",".join(f"{v:.10g}" for v in r.x), flush=True)
print(Wratio(prm_of(r.x),True))
