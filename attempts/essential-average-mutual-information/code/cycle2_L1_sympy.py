#!/usr/bin/env python3
import sympy as sp
# constants
c=sp.Rational(299,500); b=sp.Rational(5907,10000)
h=sp.log(2)/(3*sp.log(sp.Rational(4,3))); cstar=1-h/2
print("c* numeric",sp.N(cstar,12),"1-h",sp.N(1-h,12),"2c*-1-(1-h)",sp.simplify(2*cstar-1-(1-h)))
# F(U,q) identity coefficients: F=(1/2-c)D+(1/6)sum B(qR,1/2); DT=(1/3)sum B
# claim F=(c*-c)D+1/2(DT-(1-h)D): coeff D: c*-c-(1-h)/2 = 1/2-c ?
print("coeff identity",sp.simplify(cstar-c-(1-h)/2-(sp.Rational(1,2)-c)))
# local smooth gradient support component
expr=(sp.log(sp.Rational(2,3))+2*sp.log(sp.Rational(4,3)))/3-(1-h)*sp.log(sp.Rational(4,3))
print("grad support simplify",sp.simplify(expr),sp.N(expr,12))
print("grad bad",sp.log(sp.Rational(2,3)),sp.N(sp.log(sp.Rational(2,3)),12))
# face Gap Hessian coeff: A=2*a1-2(c*-c), a1=1/6-(c-1/2); B=1/3; min (sqrtA+sqrtB)^2
a1=sp.Rational(1,6)-(c-sp.Rational(1,2)); A=2*a1-2*(cstar-c)
print("a1",a1,"A numeric",sp.N(A,12),"face quad coeff min",sp.N((sp.sqrt(A)+sp.sqrt(sp.Rational(1,3)))**2,12),
      "Gap>= coeff/2 d2",sp.N((sp.sqrt(A)+sp.sqrt(sp.Rational(1,3)))**2/2,12))
# epsilon bracket min at eps=0.076625
eps=sp.Rational(76625,1000000)
m=sp.log(sp.Rational(2,3))+(1-h)*(1-sp.log(4*eps))
print("eps bracket at max",sp.N(m,12))
# D floor B(0.076625,1/4)
x=eps; Bval=x*sp.log(x/sp.Rational(1,4))-x+sp.Rational(1,4)
print("B(BAD,1/4)",sp.N(Bval,12),"(c*-c)*(D*-Bfloor)",sp.N((cstar-c)*(sp.log(sp.Rational(4,3))-Bval),12))
# tradeoff kappa needed exact-ish via mpmath? numeric in L1 log; recompute high precision scan
import mpmath as mp
mp.mp.dps=30
Fstar=(cstar-c)*sp.log(sp.Rational(4,3)); print("F*",sp.N(Fstar,12))
