#!/usr/bin/env python3
"""Cycle2 15th pass child A: det>=0 outside tight box (in fact global, s<=0.95).

Proof skeleton verified here:
 det = qq*eps - v^2, eps=fppd+th2/3, v=vf+vG (given decomposition, FD-checked)
 A=vf^2/fppd <= Phi+delta/q, Phi=(2b/3)L^2/F <= (2b/3)d/q   [exact algebra]
 B=vG^2/(th2/3) <= S/3-2b/3  <=>  E:=(S-2b)th2-(S+c)^2>=0
 E>=0 via dE/dr sign: Er/kappa >= N/(4 phi_r^2 w^2), N>=0 by exact
 rational Bernstein subdivision (4 sign cases, s in [31/1000,19/20], r in [0,1]).
 th2>0 for kappa!=0 via corrected Pade LB1/LB2 + exact Bernstein (P,Q<0 interior).
 A+B<=qq then gives det>=eps*(qq-A-B)>=0. Seed 42 scans are sanity only.
"""
import math, random
from fractions import Fraction
from math import comb
from collections import deque
import sympy as sp

b_sym, s, r, L, x = sp.symbols('b s r L x')
b = sp.Rational(5907, 10000); delta = sp.Rational(9, 20000)
w = s*(1-s); ph = r*(1-r); k = r-s; t = ph/w
a = (1-b_sym)/2 + b_sym*s
S = a/r + (1-a)/(1-r)
c0 = -2*b_sym - (1-b_sym)/(2*w)
Rr = (2*b_sym*(2-r/s-(1-r)/(1-s)) + a*r/s**2 + (1-a)*(1-r)/(1-s)**2 - 2
      + 2*(-a/s-(1-a)/(1-s)+2) + S - 2)
R0 = sp.together(Rr - S)
m_ = 1-b_sym-2*b_sym*w
R0_simple = -(1-b_sym+4*b_sym*w)/(2*w) - k*(2*s-1)*m_/(2*w**2)
assert sp.cancel(R0 - R0_simple) == 0
print("[exact] R0 = -(1-b+4bw)/(2w) - k(2s-1)m/(2w^2), m=1-b-2bw")

# E = E0 + E1*L - b^2 L^2, L=log t
E0 = sp.together((S-2*b_sym)*(S+R0_simple) - (S+c0)**2)
C1 = 4*b_sym*w*(1-b_sym)*(2*s-1)
C2 = 1-4*b_sym+3*b_sym**2 + (12*b_sym-8*b_sym**2)*w - 16*b_sym**2*w**2
C3 = -4*b_sym*(2*s-1)*m_
E0_simple = (k*C1 + k**2*C2 + k**3*C3)/(4*ph*w**2)
assert sp.cancel(E0 - E0_simple) == 0
print("[exact] E0 = (kC1+k^2C2+k^3C3)/(4 phi_r w^2) with C1,C2,C3 as in report")
assert sp.simplify(S.subs(r, s) + c0) == 0
print("[exact] S(s,s)+c0=0, so E(s,s)=0 (th2=0 at kappa=0)")

# Er formula: differentiate E0 + E1 L - b^2 L^2, L'=(1-2r)/phi_r
E1 = b_sym*(1-b_sym)/w
Er = sp.together(sp.diff(E0_simple, r) + (E1-2*b_sym**2*L)*(1-2*r)/ph)
num, den = sp.fraction(Er)
polyL = sp.Poly(sp.expand(num), L)
P_from_Er = sp.cancel(polyL.nth(0)/(r-s))
assert sp.denom(P_from_Er) == 1
d_ = 2*s-1
P_closed = (2*w*((1-b_sym)**2+4*b_sym**2*w-16*b_sym**2*w**2)
            + d_*k*(40*b_sym**2*w**2+4*b_sym**2*w-3*b_sym**2-8*b_sym*w+4*b_sym-1)
            + 8*b_sym*k**2*(8*b_sym*w**2+(b_sym-3)*w+1-b_sym)
            + 4*b_sym*d_*k**3*m_)
assert sp.expand(P_from_Er - P_closed) == 0
# L coefficient: Er = kP/(4 phi^2 w^2) + 2b^2(2r-1)L/phi
Er_claim = k*P_closed/(4*ph**2*w**2) + 2*b_sym**2*(2*r-1)*L/ph
assert sp.cancel(Er - Er_claim) == 0
print("[exact] Er = kP/(4 phi_r^2 w^2) + 2b^2(2r-1)L/phi_r, P closed form as in report")
assert sp.expand(ph - w - k*(1-s-r)) == 0
print("[exact] phi_r-w = k(1-s-r)")

# Phi bound: D(x)=(1-1/x)F-L^2, F=x-1/x-2logx, L=logx+1/x-1, D'=F/x
F_ = x-1/x-2*sp.log(x); L_ = sp.log(x)+1/x-1
D_ = (1-1/x)*F_ - L_**2
assert sp.simplify(sp.diff(D_, x) - F_/x) == 0
print("[exact] D'(x)=F/x>=0 for x>=1, D(1)=0 => L^2<=(1-1/x)F => Phi<=(2b/3)d/q")

# th2>0 for kappa!=0: corrected Pade LB factorisations + Bernstein P,Q
Pb = {(3,3):4,(2,3):-6,(0,3):1,(3,2):-6,(2,2):9,(0,2):-2,(5,1):-4,(4,1):10,
      (3,1):-8,(2,1):2,(1,1):-1,(0,1):1,(5,0):2,(4,0):-7,(3,0):9,(2,0):-5,(1,0):1}
P0d = {(1,3):2,(0,3):-1,(2,2):1,(1,2):-4,(0,2):2,(3,1):2,(2,1):-4,(1,1):3,
       (0,1):-1,(4,0):1,(3,0):-3,(2,0):3,(1,0):-1}
Qb = {(2,2):2,(1,2):-2,(2,1):-2,(1,1):4,(0,1):-1,(4,0):-2,(3,0):4,(2,0):-1,(1,0):-2,(0,0):1}
Q0d = {(1,1):-2,(0,1):1,(2,0):-1,(1,0):2,(0,0):-1}
def poly_from(cb, c0d):
    return sum((b_sym*cb.get(key,0)+c0d.get(key,0))*s**key[0]*r**key[1]
               for key in set(cb)|set(c0d))
Ppoly, Qpoly = poly_from(Pb,P0d), poly_from(Qb,Q0d)
LB1 = 4*b_sym*(t-1)/(t+1) + Rr
LB1_claim = -(r-s)**2*Ppoly/(2*r*s**2*(r-1)*(s-1)**2*(r**2-r+s**2-s))
assert sp.cancel(LB1-LB1_claim) == 0
LB2 = b_sym*(t-1/t) + Rr
LB2_claim = -(r-s)**2*Qpoly/(-2*r*s**2*(r-1)*(s-1)**2)
assert sp.cancel(LB2-LB2_claim) == 0
print("[exact] LB1,LB2 factorisations (t>=1 / t<1 corrected Pade)")
bf = Fraction(5907,10000)
def bern_coeffs_unit(cb, c0d, ds, dr):
    coeffs = {}
    for key in set(cb)|set(c0d):
        i,j = key; c = bf*cb.get(key,0)+c0d.get(key,0)
        for mm in range(i, ds+1):
            for nn in range(j, dr+1):
                wt = Fraction(comb(mm,i)*comb(nn,j), comb(ds,i)*comb(dr,j))
                coeffs[(mm,nn)] = coeffs.get((mm,nn), Fraction(0)) + c*wt
    return coeffs
for name, cb, c0d in [('P',Pb,P0d),('Q',Qb,Q0d)]:
    co = bern_coeffs_unit(cb,c0d,5,3)
    mx, mn = max(co.values()), min(co.values())
    print(f"[exact] {name} Bernstein(5,3) max={mx} ({float(mx):.3g}) min={float(mn):.6g}")
    assert mx <= 0 and mn < 0
print("=> P,Q<0 on (0,1)^2 (Bernstein basis>0 interior, coeffs<=0, some<0)")
print("=> th2>=LB>0 for kappa!=0, s,r in (0,1)")

# N>=0 exact Bernstein subdivision, 4 sign cases
P_num = sp.expand(P_closed.subs(b_sym, b))
def bern_init(M, s0, s1):
    """Bernstein coeffs on [s0,s1]x[0,1], exact Fractions. s0,s1 Fraction."""
    poly = sp.Poly(M, s, r); ds, dr = poly.degree(0), poly.degree(1)
    hs = s1-s0
    A = [[Fraction(0)]*(dr+1) for _ in range(ds+1)]
    for (i,j), c in poly.terms():
        cf = Fraction(c.p, c.q)
        for mm in range(i+1):
            A[mm][j] += cf*comb(i,mm)*(s0**(i-mm))*(hs**mm)
    B = [[Fraction(0)]*(dr+1) for _ in range(ds+1)]
    for mm in range(ds+1):
        for nn in range(dr+1):
            tot = Fraction(0)
            for i in range(mm+1):
                for j in range(nn+1):
                    tot += A[i][j]*Fraction(comb(mm,i)*comb(nn,j), comb(ds,i)*comb(dr,j))
            B[mm][nn] = tot
    return B
def split(B, axis):
    ds, dr = len(B)-1, len(B[0])-1
    Lft = [[Fraction(0)]*(dr+1) for _ in range(ds+1)]
    Rgt = [[Fraction(0)]*(dr+1) for _ in range(ds+1)]
    if axis == 0:
        for mm in range(ds+1):
            for nn in range(dr+1):
                Lft[mm][nn] = sum(comb(mm,i)*B[i][nn] for i in range(mm+1))/2**mm
                Rgt[mm][nn] = sum(comb(ds-mm,i-mm)*B[i][nn] for i in range(mm,ds+1))/2**(ds-mm)
    else:
        for mm in range(ds+1):
            for nn in range(dr+1):
                Lft[mm][nn] = sum(comb(nn,j)*B[mm][j] for j in range(nn+1))/2**nn
                Rgt[mm][nn] = sum(comb(dr-nn,j-nn)*B[mm][j] for j in range(nn,dr+1))/2**(dr-nn)
    return Lft, Rgt
total_cert = total_disc = 0
for sg1 in (1,-1):
    for sg2 in (1,-1):
        N = sp.expand(P_num - 4*b**2*w*sg1*(2*r-1)*sg2*(1-s-r)*(ph+w))
        B0 = bern_init(N, Fraction(31,1000), Fraction(19,20))
        q = deque([(B0, Fraction(31,1000), Fraction(19,20), Fraction(0), Fraction(1), 0)])
        cert = disc = 0; worst = None; maxd = 0
        while q:
            B,s0,s1,r0,r1,depth = q.popleft(); maxd = max(maxd,depth)
            if sg1==1 and r1 < Fraction(1,2): disc+=1; continue
            if sg1==-1 and r0 > Fraction(1,2): disc+=1; continue
            if sg2==1 and s0+r0 > 1: disc+=1; continue
            if sg2==-1 and s1+r1 < 1: disc+=1; continue
            mn = min(min(row) for row in B)
            if mn >= 0:
                cert+=1; worst = mn if worst is None else min(worst,mn); continue
            assert cert+disc+len(q) < 10000, "box cap"
            if (s1-s0) >= (r1-r0):
                Lft,Rgt = split(B,0); sm=(s0+s1)/2
                q.append((Lft,s0,sm,r0,r1,depth+1)); q.append((Rgt,sm,s1,r0,r1,depth+1))
            else:
                Lft,Rgt = split(B,1); rm=(r0+r1)/2
                q.append((Lft,s0,s1,r0,rm,depth+1)); q.append((Rgt,s0,s1,rm,r1,depth+1))
        total_cert += cert; total_disc += disc
        print(f"[exact] N sigma=({sg1:+d},{sg2:+d}): certified={cert} discarded={disc} "
              f"maxdepth={maxd} worst Bernstein coeff={float(worst):.6g} (>0: {worst>0})")
        assert worst > 0
print(f"[exact] N>0 on s in [31/1000,19/20], r in [0,1]: {total_cert} certified boxes, "
      f"{total_disc} discarded (outside sign region)")

# Numeric sanity: FD Hessian + decomposition + regime scans, seed 42
bfloat, dfloat = 5907/10000, 9/20000
def Bf(x_,r_): return x_*math.log(x_/r_)-x_+r_
def gE(P,q2,p,q):
    ss,rr = P+p, q2+q; aa=(1-bfloat)/2+bfloat*ss
    return (q-p)**2/3-(2*bfloat/3)*p*Bf(q,p)+dfloat*Bf(q,p) \
           + (aa*Bf(rr,ss)+(1-aa)*Bf(1-rr,1-ss)-(rr-ss)**2)/3
def vals(P,q2,p,d):
    q=p+d; ss=P+p; rr=q2+q; aa=(1-bfloat)/2+bfloat*ss; kap=rr-ss
    qq=dfloat/q+(aa/rr+(1-aa)/(1-rr)-2*bfloat*p/q)/3
    xx=q/p; tt=rr*(1-rr)/(ss*(1-ss))
    vf=-(2*bfloat/3)*(math.log(xx)+1/xx-1)-dfloat*d/(p*q)
    fppd=(2*bfloat/3)*(xx-1/xx-2*math.log(xx))+dfloat*d*d/(p*p*q)
    vG=(aa/rr+(1-aa)/(1-rr)-2*bfloat-(1-bfloat)/(2*ss*(1-ss))+bfloat*math.log(tt))/3
    Rr_=(2*bfloat*(2-rr/ss-(1-rr)/(1-ss))+aa*rr/ss**2+(1-aa)*(1-rr)/(1-ss)**2-2
         +2*(-aa/ss-(1-aa)/(1-ss)+2)+aa/rr+(1-aa)/(1-rr)-2)
    th2=2*bfloat*math.log(tt)+Rr_
    eps=fppd+th2/3; v=vf+vG; det=qq*eps-v*v
    A=vf*vf/fppd if fppd>0 else 0.0
    Bv=vG*vG/(th2/3) if th2>0 else 0.0
    return dict(det=det,qq=qq,eps=eps,v=v,A=A,B=Bv,kap=kap,s=ss,r=rr)
for (P,q2,p,q) in [(0.031,0.00279,0.7,0.727),(0.1,0.005,0.4,0.45),(0.3,0.02,0.2,0.5)]:
    h=1e-5
    pp=(gE(P,q2,p+h,q)-2*gE(P,q2,p,q)+gE(P,q2,p-h,q))/h**2
    qq_=(gE(P,q2,p,q+h)-2*gE(P,q2,p,q)+gE(P,q2,p,q-h))/h**2
    pq=(gE(P,q2,p+h,q+h)-gE(P,q2,p+h,q-h)-gE(P,q2,p-h,q+h)+gE(P,q2,p-h,q-h))/(4*h**2)
    v=vals(P,q2,p,q-p)
    print(f"FD check P={P} p={p} q={q}: detFD={pp*qq_-pq**2:.8g} det={v['det']:.8g} "
          f"qqFD={qq_:.8g} qq={v['qq']:.8g}")
random.seed(42); rows=[]
for _ in range(300000):
    P=random.uniform(0.031,0.47); q2=random.uniform(0,0.09*P)
    p=10**random.uniform(-4,math.log10(min(0.7,1-P))) if random.random()<0.5 \
      else random.uniform(0.001,min(0.7,1-P))
    d=10**random.uniform(-5,math.log10(0.9)) if random.random()<0.5 else random.uniform(0,0.9)
    if P+p>0.95 or p+d>=1-q2: continue
    v=vals(P,q2,p,d); v.update(P=P,p=p,d=d); rows.append(v)
print(f"scan n={len(rows)} seed42")
for name,filt in [('P>0.25',lambda v:v['P']>0.25),('p<0.3',lambda v:v['p']<0.3),
                  ('d>0.12',lambda v:v['d']>0.12),('|kap|>0.05',lambda v:abs(v['kap'])>0.05),
                  ('tight',lambda v:v['P']<=0.25 and v['p']>=0.3 and v['d']<=0.12 and abs(v['kap'])<=0.05),
                  ('all',lambda v:True)]:
    sub=[v for v in rows if filt(v)]
    md=min(sub,key=lambda v:v['det']); mr=max(sub,key=lambda v:v['A']+v['B']-v['qq'])
    print(f" {name}: n={len(sub)} detmin={md['det']:.4g} max(A+B-qq)={mr['A']+mr['B']-mr['qq']:.4g}")
print("DONE")
