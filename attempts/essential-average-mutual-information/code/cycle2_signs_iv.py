"""Centered interval enclosures: E'(P)>0 on [.031,.47], h(s)=H(s,181/500)<=0 on [.362,.647].
b=5907/10000 delta=9/20000 exact rationals via iv.mpf division."""
from mpmath import iv
iv.dps=40
b=iv.mpf(5907)/10000; delta=iv.mpf(9)/20000
def Gsr(s,r):
    a=(1-b)/2+b*s
    return b*iv.log(r*(1-r)/(s*(1-s)))-a/s-(1-a)/(1-s)+2
def Grr(s,r):
    a=(1-b)/2+b*s
    return a/r+(1-a)/(1-r)-2
def Gss(s,r):
    return -b*r/s-b*(1-r)/(1-s)+2*(2*b-1)+(1-b)/2*(r*(1-2*s)+s*s)/(s*s*(1-s)**2)
def Eprime(P):
    k=iv.mpf(9)/100
    s=(1+2*P)/3; r=(1+2*k*P)/3; pb=(1-P)/3; qb=(1-k*P)/3
    const=2*(k-1)/3-(2*b/3)*iv.log(k)
    fqp=-(2/3)*(1-b)-(2*b/3)*iv.log(qb/pb)-delta/pb
    fqq=iv.mpf(2)/3+(delta-2*b*pb/3)/qb
    return const+(4*Gsr(s,r))/9+iv.mpf(4)/100*Grr(s,r)+fqp/3+iv.mpf(3)/100*fqq
for N in [10,20,50,100]:
    mn=None
    for i in range(N):
        lo=iv.mpf(31)/1000+(iv.mpf(47)/100-iv.mpf(31)/1000)*i/N
        hi=iv.mpf(31)/1000+(iv.mpf(47)/100-iv.mpf(31)/1000)*(i+1)/N
        v=Eprime(iv.mpf([lo.a,hi.b]))
        if mn is None or v.a<mn: mn=v.a
    print("E' min lower N",N,mn)
# E(0.031) point enclosure: D=fq(P,.09P)+2/3 Gr - fq(pb,qb)
def fq(p,q): return 2*(q-p)/3+(delta-2*b*p/3)*iv.log(q/p)
def Gr(s,r):
    a=(1-b)/2+b*s
    return a*iv.log(r/s)-(1-a)*iv.log((1-r)/(1-s))-2*(r-s)
P=iv.mpf(31)/1000; u=iv.mpf(9)/100*P
E=fq(P,u)+2*Gr((1+2*P)/3,(1+2*u)/3)/3-fq((1-P)/3,(1-u)/3)
print("E(0.031) iv",E)
# h(s)=H(s,r0), r0=181/500; H2 expression
r0=iv.mpf(181)/500
def Hfun(s,r):
    sig=r+s
    return (b*sig+(1-b)/2)*iv.log(r/s)+(b*sig-(1+3*b)/2)*iv.log((1-r)/(1-s))+4*b*(s-r)+(1-b)/2*((1-r)/(1-s)-r/s)
def Hprime(s): return Gss(s,r0)+Gsr(s,r0)
for N in [20,50,100,200]:
    mx=None
    for i in range(N):
        lo=iv.mpf(362)/1000+(iv.mpf(647)/1000-iv.mpf(362)/1000)*i/N
        hi=iv.mpf(362)/1000+(iv.mpf(647)/1000-iv.mpf(362)/1000)*(i+1)/N
        mid=(lo+hi)/2
        # centered: h(mid) + h'([lo,hi]) * ([lo,hi]-mid)
        v=Hfun(iv.mpf([mid.a,mid.b]),r0)+Hprime(iv.mpf([lo.a,hi.b]))*iv.mpf([(lo-mid).a,(hi-mid).b])
        if mx is None or v.b>mx: mx=v.b
    print("h max upper centered N",N,mx)
print("h(0.362) iv",Hfun(iv.mpf(362)/1000,r0))
# D_u bound constants exact rational check
from fractions import Fraction as Fr
bb=Fr(5907,10000); dd=Fr(9,20000)
first=Fr(2,3)+100*dd/(9*Fr(31,1000))-200*bb/27
print("Du first term <=",first,float(first))
# (4/9)Grr bound: a in [a(.354),a(.647)], r in [1/3,0.362]
alo=(1-bb)/2+bb*Fr(354,1000); ahi=(1-bb)/2+bb*Fr(647,1000)
grr_max=ahi/Fr(1,3)+(1-alo)/(1-Fr(362,1000))-2
print("a range",float(alo),float(ahi),"Grr max bound",float(grr_max),"term",float(4*grr_max/9))
print("fqq/3 max",float((Fr(2,3)+dd/Fr(319,1000))/3))
print("Du total <=",float(first+4*grr_max/9+(Fr(2,3)+dd/Fr(319,1000))/3))
