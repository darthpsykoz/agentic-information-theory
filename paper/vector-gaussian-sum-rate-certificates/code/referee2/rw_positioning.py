# Example 1 vs Rahman-Wagner (arXiv:1001.4739v1, Sec. 6): Lemma 6(a) threshold R2*, Lemma 6(c) vacuity, Th. 4 outer bound.
from scipy.optimize import minimize_scalar
# Is the sum-rate-optimal point of Example 1 inside the portions settled by Rahman-Wagner Lemma 6(a),(c)?
import numpy as np, cvxpy as cp
rho=1/np.sqrt(2); d=0.5
D=np.array([[.5,.4],[.4,.5]])
S=np.array([[1,0,rho],[0,1,0],[rho,0,1.]]); A=np.linalg.inv(S)
def onehelper(r):
    b2=np.exp(2*r)-1
    Sp=np.diag([1-rho**2*b2/(1+b2),1.0])
    Dp=cp.Variable((2,2),PSD=True)
    cp.Problem(cp.Maximize(cp.log_det(Dp)),[D-Dp>>0,Sp-Dp>>0]).solve(solver='CLARABEL')
    Dv=(Dp.value+Dp.value.T)/2
    R1=0.5*(np.linalg.slogdet(Sp)[1]-np.linalg.slogdet(Dv)[1])
    B1=np.linalg.inv(Dv)-np.linalg.inv(Sp); B1=(B1+B1.T)/2
    B=np.zeros((3,3)); B[:2,:2]=B1; B[2,2]=b2
    E=np.linalg.inv(A+B)
    return R1,E[2,2]
rs=np.linspace(0.0,3,3001)
vals=[onehelper(r) for r in rs]
dy=np.array([v[1] for v in vals]); R1=np.array([v[0] for v in vals])
i=np.argmax(dy<=d)
print("R2* (min helper rate at which one-helper optimum meets d=1/2):",rs[i])
print("min over r>=R2* of R1(r)+r :", (R1+rs)[i:].min(), " vs R_sum = 1.368240")
print("one-helper sum rate at r=0:",R1[0], " Y distortion at r=0:",dy[0])
# Lemma 6(c): R1* = inf{R1 > Rbar1 + 1/2 log(1/D1): Dbar - Dbar* >= b b^T/(D1 - e^{-2(R1-Rbar1)})}
print("Lemma 6(c): Dbar - Dbar* = 0 (scalar Dbar=1/2 < 1) and b=2/5 != 0  =>  condition never holds, R1* = +inf")
lo,hi=0.2,0.35
for _ in range(50):
    m=(lo+hi)/2
    if onehelper(m)[1]<=d: hi=m
    else: lo=m
R1s,dys=onehelper(hi)
print("refined R2* =",hi," Ydist=",dys," R1(R2*)+R2* =",R1s+hi)
rr=np.linspace(hi,hi+0.5,501); print("min over [R2*,R2*+0.5]:",min(onehelper(r)[0]+r for r in rr))
# BT sum-rate optimum: rates at optimum. B2=0.7206 -> I(Y;U2)=0.5log(1+b2)
print("BT optimum helper test-channel I(Y;U2)=",0.5*np.log(1+0.7206234126918087))
Rbar=0.5*np.log(2.0); D1s=0.5
beta=1+np.sqrt(1+4*rho**2*D1s*d/(1-rho**2)**2)
Rs_sum=0.5*np.log(max((1-rho**2)*beta/(2*D1s*d),1))
def val(r):
    R1min=onehelper(r)[0]; t=d*np.exp(2*r)-(1-rho**2)
    if t<=0: return np.inf
    R1c2=Rbar-0.5*np.log(t/rho**2) if t<rho**2 else -np.inf
    return max(R1min,R1c2,Rbar+Rs_sum-r)+r
rs=np.linspace(0,1,2001); v=[val(r) for r in rs]; i=int(np.argmin(v))
res=minimize_scalar(val,bounds=(rs[max(i-2,0)],rs[min(i+2,2000)]),method='bounded',options={'xatol':1e-10})
print("RW Th.4 outer-bound min sum rate:",res.fun,"at R2=",res.x)
