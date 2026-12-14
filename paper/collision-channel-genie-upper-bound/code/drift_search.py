"""Independent first-principles drift evaluator for the Count-2 scan genie
(non-rigorous evidence reported in the paper).  Option 'deg5' = degree-5 certificate (c=0.553),
option 'main' = main certificate (c=0.551).
Does NOT use the shadow function. Maximizes one-slot drift over random
multi-component configurations and scan orders."""
import numpy as np, math, random, sys
from math import comb
WHICH=sys.argv[2] if len(sys.argv)>2 else 'deg5'
if WHICH=='deg5':        # degree-5 certificate (c=0.553)
    c=0.553
    a=[2077,-359,6111,-21149,35945,-18155]; b=[4118,493,1798,-430,4466,-3926]
    def psi1(u): s=math.exp(-u/2); return sum(a[d]*s**d for d in range(6))/1e4
    def psi2(w): s=math.exp(-w/2); return sum(b[d]*s**d for d in range(6))/1e4
else:                    # main certificate (c=0.551), Bernstein degree 12 in s=e^{-0.35u}
    c=0.551
    A1=[208046,1327287,-4721640,13254743,-20487310,23535318,-19859705,13865768,-7026116,3146124,-428456,546119,449000]
    B2=[550429,507553,572088,903789,-824382,2463843,-1999893,2774238,-1202521,1480203,243576,721813,655813]
    def _b(cs,u):
        s=math.exp(-0.35*u); return sum(cs[k]*comb(12,k)*s**k*(1-s)**(12-k) for k in range(13))/1e6
    psi1=lambda u:_b(A1,u); psi2=lambda u:_b(B2,u)
phi1=1-c
p1=lambda x:-math.expm1(-x)
def p2(x):
    if x<1e-4: return x*x/2-x**3/3+x**4/8
    return 1-(1+x)*math.exp(-x)
def drift(comps,x):
    P0,P1,R=1.0,0.0,0.0
    for cp in comps:
        if cp[0]=='K':
            q=cp[1]; P0,P1=(1-q)*P0,q*P0+(1-q)*P1
        elif cp[0]=='G1':
            u,f=cp[1],cp[2]; A=f*u; B=u-A; pu=p1(u)
            q0=math.exp(-A)*p1(B)/pu; q1=A*math.exp(-A)/pu; q2=p2(A)/pu
            R+=P0*(q0*(psi1(B)-psi1(u))+q1*(phi1-psi1(u))+q2*(psi2(A)-psi1(u)))
            R+=P1*(q0*(psi1(B)-psi1(u))+(1-q0)*(psi1(A)-psi1(u)))
            P0,P1=q0*P0,q1*P0+q0*P1
        else:
            w,f=cp[1],cp[2]; D=f*w; Rr=w-D; pw=p2(w)
            q0=math.exp(-D)*p2(Rr)/pw; q1=D*math.exp(-D)*p1(Rr)/pw; q2=p2(D)/pw
            R+=(P0+P1)*(q0*(psi2(Rr)-psi2(w))+q1*(phi1+(psi1(Rr) if Rr>0 else 0)-psi2(w))+q2*(psi2(D)-psi2(w)))
            P0,P1=q0*P0,q1*P0+q0*P1
    R+=P0*(x*math.exp(-x)+p2(x)*psi2(x))+P1*(math.exp(-x)*(1-phi1)+p1(x)*psi1(x))
    return R
def rand_comp(rng):
    t=rng.choice(['K','G1','G2'])
    if t=='K': return ('K',rng.random())
    return (t,math.exp(rng.uniform(-6,3)),rng.uniform(1e-4,1))
def perturb(cfg,rng,sc):
    comps,x=cfg; new=[]
    for cp in comps:
        if cp[0]=='K': new.append(('K',min(1,max(0,cp[1]+sc*rng.gauss(0,1)))))
        else: new.append((cp[0],max(1e-6,cp[1]*math.exp(sc*rng.gauss(0,1))),min(1,max(1e-6,cp[2]+sc*rng.gauss(0,1)))))
    return new,max(0,x*math.exp(sc*rng.gauss(0,1))+sc*abs(rng.gauss(0,1))*0.1)
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 1)
best=-1;bcfg=None
for trial in range(int(sys.argv[3]) if len(sys.argv)>3 else 3000):
    n=rng.randint(0,6); cfg=([rand_comp(rng) for _ in range(n)],math.exp(rng.uniform(-6,3)))
    v=drift(*cfg)
    for it in range(300):
        sc=0.3*(1-it/300)+0.003
        c2=perturb(cfg,rng,sc); v2=drift(*c2)
        if v2>v: cfg,v=c2,v2
    if v>best: best,bcfg=v,cfg
print("max drift found",best,"vs c",c,"margin",c-best); print(bcfg)
