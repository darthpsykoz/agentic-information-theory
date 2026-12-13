#!/usr/bin/env python3
"""Cycle2 seventh pass checks. Seed 42. Rational log enclosures via atanh series."""
import itertools, math, random
from fractions import Fraction as Fr

def log_bounds(p,q,N=30):
    """Bounds for log(p/q), p,q positive ints, via log((1+x)/(1-x)), x=(p-q)/(p+q).
    Series 2*sum x^(2k+1)/(2k+1), tail <= 2|x|^(2N+1)/((2N+1)(1-x^2)) in abs."""
    x=Fr(p-q,p+q)
    s=sum(2*x**(2*k+1)/(2*k+1) for k in range(N))
    tail=2*abs(x)**(2*N+1)/((2*N+1)*(1-x*x))
    return s-tail, s+tail

def show(name,p,q):
    lo,hi=log_bounds(p,q)
    print(f"log({p}/{q}) in [{float(lo):.12f}, {float(hi):.12f}] width {float(hi-lo):.2e}")
    return lo,hi

print("== log enclosures ==")
logs={}
for p,q in [(2,1),(3,1),(4,3),(2,3),(3,17),(3,20),(29,71),(29,100),(2,5),(3,7),(3,10),
            (613,2000),(2400,6187),(17,40),(3,20),(40,17),(20,3),(6187,16000),(16000,6187),
            (613,8000),(8000,613),(6187,8000),(8000,6187)]:
    logs[(p,q)]=show("",p,q)

# theta phi values with interval arithmetic (Fraction coefficients)
def phi_bounds(r_num,r_den):
    r=Fr(r_num,r_den)
    # theta=(1-r)log(r/(1-r))+7.2(r-1/3)^2+0.588 r log r ; phi=theta-3.91r
    # log(r/(1-r)) = log(r_num/(r_den-r_num)); log r=log(r_num/r_den)
    l1=log_bounds(r_num, r_den-r_num); l2=log_bounds(r_num, r_den)
    quad=Fr(72,10)*(r-Fr(1,3))**2
    lo=(1-r)*l1[0]+quad+Fr(588,1000)*r*l2[0]-Fr(391,100)*r
    hi=(1-r)*l1[1]+quad+Fr(588,1000)*r*l2[1]-Fr(391,100)*r
    print(f"phi({r}) in [{float(lo):.9f},{float(hi):.9f}]")
    return lo,hi
print("== theta phi ==")
for rn,rd in [(15,100),(29,100),(40,100)]:
    phi_bounds(rn,rd)
# theta'(0.4)=4.048 -log(2/3)+0.588 log(2/5)
lo=Fr(4048,1000)-logs[(2,3)][1]+Fr(588,1000)*logs[(2,5)][0]
hi=Fr(4048,1000)-logs[(2,3)][0]+Fr(588,1000)*logs[(2,5)][1]
print(f"theta'(0.4) in [{float(lo):.9f},{float(hi):.9f}], phi' in [{float(lo)-3.91:.9f},{float(hi)-3.91:.9f}]")
# theta' bounds on [0.29,0.30] by monotonic pieces
# upper: -log(29/71) + (0.71/0.29) +1 +14.4*(0.30-1/3)+0.588*(log(3/10)+1)
up=-logs[(29,71)][0]+Fr(71,29)+1+Fr(144,10)*(Fr(30,100)-Fr(1,3))+Fr(588,1000)*(logs[(3,10)][1]+1)
dn=-logs[(3,7)][1]+Fr(70,30)+1+Fr(144,10)*(Fr(29,100)-Fr(1,3))+Fr(588,1000)*(logs[(29,100)][0]+1)
print(f"theta' on [0.29,0.30] in [{float(dn):.9f},{float(up):.9f}]")

print("== local stability constants ==")
# h=log2/(3log(4/3)), c*=1-h/2? c*=1-log2/(6log(4/3)); F*=(c*-299/500)*log(4/3)
l2=logs[(2,1)]; l43=logs[(4,3)]
h_lo=l2[0]/(3*l43[1]); h_hi=l2[1]/(3*l43[0])
print(f"h in [{float(h_lo):.12f},{float(h_hi):.12f}]")
cs_lo=1-l2[1]/(6*l43[0]); cs_hi=1-l2[0]/(6*l43[1])
print(f"c* in [{float(cs_lo):.12f},{float(cs_hi):.12f}]")
f_lo=(cs_lo-Fr(299,500))*l43[0]; f_hi=(cs_hi-Fr(299,500))*l43[1]
print(f"F* in [{float(f_lo):.12e},{float(f_hi):.12e}]")
eps=Fr(76625,1000000)
l4e=logs[(613,2000)]  # 4eps=0.3065
# Gap bracket: log(2/3)+(1-h)(1-log(4eps)), decreasing in eps; lower bound use h_hi, log upper
gb=logs[(2,3)][0]+(1-h_hi)*(1-l4e[1])
print(f"Gap eps-bracket >= {float(gb):.9f}")
# F bracket: -0.20286+0.098(1-log4eps); 0.20286 is rounded value of -(1/2)log(2/3)? check
print("-(1/2)log(2/3) bounds", float(-logs[(2,3)][1]/2), float(-logs[(2,3)][0]/2))
fb=Fr(1,2)*logs[(2,3)][0]+Fr(98,1000)*(1-l4e[1])  # exact form (1/2)log(2/3)+0.098(1-log4eps)
print(f"F eps-bracket (exact form) >= {float(fb):.9f}")
# S bracket: -0.208+0.098(1-log4eps)
sb=Fr(-208,1000)+Fr(98,1000)*(1-l4e[1])
print(f"S bracket >= {float(sb):.9f}")
# alpha in local: (1/2-c)log(4/3)+[log(2/3)+2log(4/3)]/6 ; note equals F*? check
al_lo=Fr(-98,1000)*l43[1]+(logs[(2,3)][0]+2*l43[0])/6
al_hi=Fr(-98,1000)*l43[0]+(logs[(2,3)][1]+2*l43[1])/6
print(f"alpha in [{float(al_lo):.12e},{float(al_hi):.12e}]")
# db bound constant
print(f"(103/1500)*log(2400/6187)+0.05 <= {float(Fr(103,1500)*logs[(2400,6187)][1]+Fr(5,100)):.9f}")

print("== endpoint M evaluations (interval) ==")
def B_bounds(x,r):
    """x,r Fractions; B(x,r)=x log(x/r)-x+r. log(x/r) via log_bounds on reduced fraction."""
    if x==0: return (r,r)
    ratio=x/r
    lo,hi=log_bounds(ratio.numerator, ratio.denominator)
    return (x*lo-x+r, x*hi-x+r)
def F_bounds(q):
    Dlo=sum(B_bounds(x,Fr(1,4))[0] for x in q); Dhi=sum(B_bounds(x,Fr(1,4))[1] for x in q)
    pairs=[q[i]+q[j] for i,j in itertools.combinations(range(4),2)]
    Plo=sum(B_bounds(x,Fr(1,2))[0] for x in pairs); Phi=sum(B_bounds(x,Fr(1,2))[1] for x in pairs)
    # F=-0.098 D + (1/6)sum pairs
    return (-Fr(98,1000)*Dhi+Plo/6, -Fr(98,1000)*Dlo+Phi/6)
def M_bounds(q):
    flo,fhi=F_bounds(q)
    d2=sum(x*x for x in q)+2*min(q)/3-Fr(1,3)
    return (flo-f_hi-Fr(5,100)*d2, fhi-f_lo-Fr(5,100)*d2, d2)
for name,q in [("a=0,b=3/20",[Fr(0),Fr(3,20),Fr(17,40),Fr(17,40)]),
               ("a=613/8000,b=3/20",[Fr(613,8000),Fr(3,20),Fr(6187,16000),Fr(6187,16000)])]:
    lo,hi,d2=M_bounds(q)
    print(f"M {name}: d2={float(d2):.9f} M in [{float(lo):.9f},{float(hi):.9f}]")

print("== DE verification two-small margin, seed 42 ==")
random.seed(42)
def Bf(x,r): return r if x==0 else x*math.log(x/r)-x+r
def Ff(q):
    D=sum(Bf(x,0.25) for x in q); pairs=[q[i]+q[j] for i,j in itertools.combinations(range(4),2)]
    return -0.098*D+sum(Bf(x,0.5) for x in pairs)/6
Fstar=Ff([1/3,1/3,0,1/3])
def margin(q):
    d2=sum(x*x for x in q)+2*min(q)/3-1/3
    return Ff(q)-Fstar-0.05*d2
try:
    from scipy.optimize import differential_evolution
    def obj(x):
        a,b,s=x; L=1-a-b; t=L-s
        if t<s or s<b or b<a: return 1.0
        return margin([a,b,s,t])
    res=differential_evolution(obj,[(0,0.076625),(0,0.15),(0,0.5)],seed=42,popsize=40,maxiter=600,polish=True)
    print("DE min margin",res.fun,"at a,b,s=",res.x)
    # boundaries a=b, s=t, t extreme (s=b)
    for name,bnds in [("a=b",None),("s=t",None),("s=b",None)]:
        pass
    def obj_ab(x):
        a,s=x; b=a; L=1-a-b; t=L-s
        if t<s or s<b: return 1.0
        return margin([a,b,s,t])
    r=differential_evolution(obj_ab,[(0,0.076625),(0,0.5)],seed=42,popsize=30,maxiter=400,polish=True)
    print("DE a=b min",r.fun,r.x)
    def obj_st(x):
        a,b=x; L=1-a-b
        if b<a: return 1.0
        return margin([a,b,L/2,L/2])
    r=differential_evolution(obj_st,[(0,0.076625),(0,0.15)],seed=42,popsize=30,maxiter=400,polish=True)
    print("DE s=t min",r.fun,r.x)
    def obj_sb(x):
        a,b=x; s=b; L=1-a-b; t=L-s
        if t<s or b<a: return 1.0
        return margin([a,b,s,t])
    r=differential_evolution(obj_sb,[(0,0.076625),(0,0.15)],seed=42,popsize=30,maxiter=400,polish=True)
    print("DE s=b (t extreme) min",r.fun,r.x)
except Exception as e:
    print("scipy unavailable",e)

print("== Regime 0 phi enclosures ==")
for p,q in [(1814,5907),(613,2000)]:
    lo,hi=log_bounds(p,q); t=Fr(p,q)
    print(f"phi({p}/{q}) in [{float(t*lo-t+1):.9f},{float(t*hi-t+1):.9f}]")
t1=Fr(1814,5907); lo,hi=log_bounds(1814,5907)
phi_lo=t1*lo-t1+1
print("delta*phi(t1)/(1-t0)^2 >=", float(Fr(9,20000)*phi_lo/(1-Fr(613,2000))**2), "excess", float(Fr(7009,60000000)))
t0=Fr(613,2000); lo,hi=log_bounds(613,2000)
print("delta*phi(t0)/0.060467 >=", float(Fr(9,20000)*(t0*lo-t0+1)/Fr(60467,1000000)))
