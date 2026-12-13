"""Non-rigorous self-test: the (A~,B~,C~) formulas used in claude_g2_certify.py agree with a
first-principles computation of Xi_m - Xi_{m-1} (scan step drift with shadow W~) at random points."""
import numpy as np, math, random
import claude_g2_certify as G
from math import comb
c=0.551; beta=0.465; rho=0.35; phi1=1-c
A1=np.array(G.A1)/1e6; B2=np.array(G.B2)/1e6; D=12
def bern(cs,s): return sum(cs[k]*comb(D,k)*s**k*(1-s)**(D-k) for k in range(D+1))
psi1=lambda u: bern(A1,math.exp(-rho*u)); psi2=lambda u: bern(B2,math.exp(-rho*u))
p1=lambda x:-math.expm1(-x); p2=lambda x:1-(1+x)*math.exp(-x)
Wt=lambda P0,P1: c*P1+(c*P0*math.exp(-beta*P1/P0) if P0>0 else 0)
rng=random.Random(5); worst=0
for trial in range(4000):
    T=rng.choice(['G1','G2']); u=math.exp(rng.uniform(-3,3)); f=rng.uniform(0.01,0.99); z=rng.uniform(0,6)
    A=f*u; B=u-A; P0,P1=1.0,z
    if T=='G1':
        pu=p1(u); q0=math.exp(-A)*p1(B)/pu; q1=A*math.exp(-A)/pu; q2=p2(A)/pu
        R=P0*(q0*(psi1(B)-psi1(u))+q1*(phi1-psi1(u))+q2*(psi2(A)-psi1(u)))+P1*(q0*(psi1(B)-psi1(u))+(1-q0)*(psi1(A)-psi1(u)))
        At,Bt,Ct=G.g1_parts(G.I(A),G.I(B),G.I(u))
    else:
        pu=p2(u); q0=math.exp(-A)*p2(B)/pu; q1=A*math.exp(-A)*p1(B)/pu; q2=p2(A)/pu
        R=(P0+P1)*(q0*(psi2(B)-psi2(u))+q1*(phi1+psi1(B)-psi2(u))+q2*(psi2(A)-psi2(u)))
        At,Bt,_=G.g2_parts(G.I(A),G.I(B),G.I(u),G.I(f))
    direct=R+Wt(q0*P0,q1*P0+q0*P1)-Wt(P0,P1)
    t=q1/q0; Ctrue=c*(1+(q1/(1-q0))*beta*(-math.expm1(-beta*t))/(beta*t))
    lo=(1-q0)*(float(At.lo)-float(Bt.hi)*z-Ctrue*math.exp(-beta*z)); hi=(1-q0)*(float(At.hi)-float(Bt.lo)*z-Ctrue*math.exp(-beta*z))
    assert lo-1e-12<=direct<=hi+1e-12, (T,u,f,z,lo,direct,hi)
    worst=max(worst,hi-lo)
print("OK: first-principles drift lies inside the certifier enclosure at 4000 random points; max enclosure width",worst)
