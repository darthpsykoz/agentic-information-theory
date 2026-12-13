#!/usr/bin/env python3
"""Cycle2 15th pass verification: corrected Pade bounds, R<=det, Bernstein.
Correction: log t >= 2(t-1)/(t+1) only for t>=1; reverses t<1.
Correct lo/hi: t>=1: 2(t-1)/(t+1) <= log t <= (t-1/t)/2; t<1: reverse.
Theta''>=0: t>=1 LB1=4b(t-1)/(t+1)+Rr; t<1 LB2=b(t-1/t)+Rr.
LB1=-(r-s)^2 P(s,r)/[2rs^2(r-1)(s-1)^2(r^2-r+s^2-s)], den>0.
LB2=-(r-s)^2 Q(s,r)/[-2rs^2(r-1)(s-1)^2], den>0.
Bernstein (5,3) coeffs P,Q all <=0 exact rationals => LB>=0.
R=qq*LBuv-max(v_lb^2,v_ub^2), LBuv=Lf+LBth_correct/3 <= u+v.
"""
import math, random
from fractions import Fraction
from math import comb
random.seed(42)
b=5907/10000; delta=9/20000
def B(x,r): return x*math.log(x/r)-x+r
def gE(P,q2,p,q):
    s=P+p; r=q2+q; a=(1-b)/2+b*s
    f=(q-p)**2/3-(2*b/3)*p*B(q,p)+delta*B(q,p)
    G=a*B(r,s)+(1-a)*B(1-r,1-s)-(r-s)**2
    return f+G/3
def loglo(T): return 2*(T-1)/(T+1) if T>=1 else (T-1/T)/2
def loghi(T): return (T-1/T)/2 if T>=1 else 2*(T-1)/(T+1)
def vals(P,q2,p,d):
    q=p+d; s=P+p; r=q2+q; a=(1-b)/2+b*s
    qq=delta/q+(a/r+(1-a)/(1-r)-2*b*p/q)/3
    pp=(2/3-4*b/3+2*b*q/(3*p)+delta*q/p**2+(2*b*(2-r/s-(1-r)/(1-s))+a*r/s**2+(1-a)*(1-r)/(1-s)**2-2)/3)
    A0=delta/p+(1-b)/(6*s*(1-s)); T=q*q*s*(1-s)/(p*p*r*(1-r))
    alpha=A0+(b/3)*math.log(T); det=pp*qq-alpha**2
    u=pp-alpha; v=qq-alpha
    x=d/p
    Lf=(2*b/3)*(x**3/3-x**4/2+3*x**5/5-x**6/(1+x))+delta*d*d/(p*p*q)
    Lf=max(Lf,delta*d*d/(p*p*q))
    t=r*(1-r)/(s*(1-s))
    Rr=(2*b*(2-r/s-(1-r)/(1-s))+a*r/s**2+(1-a)*(1-r)/(1-s)**2-2
        +2*(-a/s-(1-a)/(1-s)+2)+a/r+(1-a)/(1-r)-2)
    th2=2*b*math.log(t)+Rr
    LBth=2*b*loglo(t)+Rr
    LBuv=Lf+LBth/3
    v_ub=qq-A0-(b/3)*loglo(T); v_lb=qq-A0-(b/3)*loghi(T)
    R=qq*LBuv-max(v_lb**2,v_ub**2)
    return dict(det=det,pp=pp,qq=qq,alpha=alpha,u=u,v=v,th2=th2,LBth=LBth,
                LBuv=LBuv,R=R,v_lb=v_lb,v_ub=v_ub)
# FD Hessian check
for (P,q2,p,q) in [(0.031,0.00279,0.7,0.7276),(0.1,0.005,0.4,0.45),(0.3,0.02,0.2,0.5)]:
    h=1e-5
    pp=(gE(P,q2,p+h,q)-2*gE(P,q2,p,q)+gE(P,q2,p-h,q))/h**2
    qq=(gE(P,q2,p,q+h)-2*gE(P,q2,p,q)+gE(P,q2,p,q-h))/h**2
    pq=(gE(P,q2,p+h,q+h)-gE(P,q2,p+h,q-h)-gE(P,q2,p-h,q+h)+gE(P,q2,p-h,q-h))/(4*h**2)
    v=vals(P,q2,p,q-p)
    print("FD",P,p,q,"pp err",abs(pp-v['pp']),"qq err",abs(qq-v['qq']),
          "pq err",abs(pq+v['alpha']),"det",v['det'])
# Bernstein exact
bf=Fraction(5907,10000)
Pb={(3,3):4,(2,3):-6,(0,3):1,(3,2):-6,(2,2):9,(0,2):-2,(5,1):-4,(4,1):10,(3,1):-8,(2,1):2,(1,1):-1,(0,1):1,(5,0):2,(4,0):-7,(3,0):9,(2,0):-5,(1,0):1}
P0={(1,3):2,(0,3):-1,(2,2):1,(1,2):-4,(0,2):2,(3,1):2,(2,1):-4,(1,1):3,(0,1):-1,(4,0):1,(3,0):-3,(2,0):3,(1,0):-1}
Qb={(2,2):2,(1,2):-2,(2,1):-2,(1,1):4,(0,1):-1,(4,0):-2,(3,0):4,(2,0):-1,(1,0):-2,(0,0):1}
Q0={(1,1):-2,(0,1):1,(2,0):-1,(1,0):2,(0,0):-1}
def bern(P,ds,dr):
    coeffs={}
    for (i,j),c in P.items():
        for m in range(i,ds+1):
            for n in range(j,dr+1):
                w=Fraction(comb(m,i)*comb(n,j),comb(ds,i)*comb(dr,j))
                coeffs[(m,n)]=coeffs.get((m,n),Fraction(0))+c*w
    return coeffs
for name,cb,c0 in [('P',Pb,P0),('Q',Qb,Q0)]:
    P={k:bf*cb.get(k,0)+c0.get(k,0) for k in set(cb)|set(c0)}
    co=bern(P,5,3); mx=max(co.values())
    print(name,"Bernstein(5,3) max coeff",mx,float(mx)); assert mx<=0
print("=> LB1,LB2>=0 on [0,1]^2 => theta''>=0 repaired [exact rational]")
# random R<=det, LBuv<=u+v, v bounds, LBth<=th2
bad={'R':0,'LBuv':0,'v':0,'LBth':0}; n=0; mnR=(1e18,None); mndet=(1e18,None)
for _ in range(300000):
    P=random.uniform(0.031,0.47); q2=random.uniform(0,0.09*P)
    p=random.uniform(0.01,min(0.7,1-P)); d=random.uniform(0,0.6)
    if P+p>0.95: continue
    q=p+d
    if q>=1-q2: continue
    v=vals(P,q2,p,d); n+=1
    if v['R']>v['det']+1e-12: bad['R']+=1
    if v['LBuv']>v['u']+v['v']+1e-12: bad['LBuv']+=1
    if not (v['v_lb']-1e-12<=v['v']<=v['v_ub']+1e-12): bad['v']+=1
    if v['LBth']>v['th2']+1e-12: bad['LBth']+=1
print("global random n",n,"violations",bad)
# tight grid
for Pi in range(31,251,2):
 P=Pi/1000
 for q2f in [0,0.03,0.06,0.09]:
  q2=q2f*P
  for pi in range(300,701,4):
   p=pi/1000
   if P+p>0.95 or p>1-P: continue
   for di in range(0,121,2):
    d=di/1000; q=p+d
    if q>=1-q2 or abs((q2+q)-(P+p))>0.05: continue
    v=vals(P,q2,p,d)
    if v['R']<mnR[0]: mnR=(v['R'],(P,q2,p,d,v['det']))
    if v['det']<mndet[0]: mndet=(v['det'],(P,q2,p,d,v['R']))
print("tight grid minR",mnR); print("tight grid mindet",mndet)
