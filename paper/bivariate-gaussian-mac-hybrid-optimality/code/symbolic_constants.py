"""Exact symbolic checks (sympy) of the closed forms printed in the manuscript (Section IV and
Appendix B), in the normalisation sigma^2 = N = 1, p = P/N, r = rho, a = 1+r, b = 1-r,
C = a(1+2p), u = sqrt(aC/b), t* = C/(r+u), v = (t*-1)/2.

Checks:
 (K1) c^2 = p - v = b u^2 (u-1) / (2 a^2 (r+u)),  2v = (b u^2 - a u - a r)/(a (r+u)).
 (K2) K0 + gamma = (u-1)/a,  K0 - gamma = 2v/b,  gamma = r(2r+(3-r)u)/(2ab(r+u)).
 (K3) posterior precision diagonal: 1/a + K0 + gamma = u/a and 1/b + K0 - gamma = t*/b;
      (a/u + b/t*)/2 = sqrt(ab/C) + b r/(2C)   (using a/u = b u/C = sqrt(ab/C)).
 (K4) reduced power identity: with Sigma = s0*c, g1+g2 = Sigma, g1 g2 = gamma, q_i = K0 - g_i^2,
        (c-g1)^2 q2 + (c-g2)^2 q1 - 2 v q1 q2
      = K0 (2c^2 - 2 c Sigma + Sigma^2 - 2 gamma) - c^2 (Sigma^2 - 2 gamma) + 2 c gamma Sigma
        - 2 gamma^2 - 2 v (K0^2 - K0 (Sigma^2 - 2 gamma) + gamma^2)
      and the right-hand side vanishes identically in Q(r,u).
 (K5) received power of the scheme equals C - r t* = u C/(r+u) = a b * (u/a)(t*/b).
 (K6) p_unc: the larger root of T^2 = aC/b equals (3r-1+sqrt((1+r)(1+5r-4r^2)))/(4(1-r^2)).
 (K7) b u >= 2  <=>  (1+r)^2 (1-r) (1+2p) >= 4, and b u^2 - a u - a r = 2 - r - r^2 at u = 2/b.
Run: python3 symbolic_constants.py > symbolic_constants_output.txt   (a few seconds)
"""
import sympy as sp

r, u, p, cs = sp.symbols('r u p c', positive=True)
a, b = 1 + r, 1 - r
C = b*u**2/a
pp = (C/a - 1)/2
ts = C/(r + u)
v = (ts - 1)/2


def ok(e):
    """exact zero test for a rational function of (r,u): numerator of cancel() is 0"""
    return sp.numer(sp.cancel(sp.together(e))) == 0


def show(*x):
    print(*x, flush=True)


c2 = sp.cancel(pp - v)
show("(K1) c^2 closed form:", ok(c2 - b*u**2*(u - 1)/(2*a**2*(r + u))),
     "; 2v closed form:", ok(2*v - (b*u**2 - a*u - a*r)/(a*(r + u))))
K0 = ((u - 1)/a + 2*v/b)/2
gam = ((u - 1)/a - 2*v/b)/2
show("(K2) gamma closed form:", ok(gam - r*(2*r + (3 - r)*u)/(2*a*b*(r + u))))
show("(K3) 1/a+K0+gamma = u/a:", ok(1/a + K0 + gam - u/a), "; 1/b+K0-gamma = t*/b:", ok(1/b + K0 - gam - ts/b),
     "; (a/u+b/t*)/2 = a/u + br/(2C):", ok((a/u + b/ts)/2 - (a/u + b*r/(2*C))), "; a/u = bu/C:", ok(a/u - b*u/C))
s0 = 2*a*(r + u)/(b*u**2)
Sig = s0*cs
# (K4) reduced power identity: substitute c^2 -> c2 (polynomial in c reduced mod c^2 - c2)
expr = (K0*(2*cs**2 - 2*cs*Sig + Sig**2 - 2*gam) - cs**2*(Sig**2 - 2*gam) + 2*cs*gam*Sig
        - 2*gam**2 - 2*v*(K0**2 - K0*(Sig**2 - 2*gam) + gam**2))
P = sp.Poly(sp.expand(expr), cs)
red = 0
for (k,), coef in zip(P.monoms(), P.coeffs()):
    red += coef*(c2**(k//2))*(cs**(k % 2))
Pr = sp.Poly(sp.expand(red), cs)
show("(K4) reduced power identity vanishes:", all(ok(co) for co in Pr.coeffs()) if Pr.coeffs() else True)
# symmetric reduction of the direct expression
g1, g2, e1, e2 = sp.symbols('g1 g2 e1 e2')
direct = (cs - g1)**2*(K0 - g2**2) + (cs - g2)**2*(K0 - g1**2) - 2*v*(K0 - g1**2)*(K0 - g2**2)
from sympy.polys.polyfuncs import symmetrize
sy, rem, mp_ = symmetrize(sp.expand(direct), g1, g2, formal=True)
subs = {}
for sym, val in mp_:
    subs[sym] = Sig if sp.expand(val - (g1 + g2)) == 0 else gam
show("     symmetric-reduction remainder:", rem, "; matches displayed scalar form:",
     ok(sy.subs(subs) - expr))
Hs = 1 + 2*a*c2 + 2*v
show("(K5) received power = C - r t* = uC/(r+u) = ab (u/a)(t*/b):",
     ok(Hs - (C - r*ts)), ok(C - r*ts - u*C/(r + u)), ok(u*C/(r + u) - a*b*(u/a)*(ts/b)))
# (K6) p_unc satisfies b(T^2 - aC/b) = 0 with the + root
T = 1 + 2*a*p; CC = a*(1 + 2*p)
quad = sp.expand(b*T**2 - a*CC)
claimed = (3*r - 1 + sp.sqrt((1 + r)*(1 + 5*r - 4*r**2)))/(4*(1 - r**2))
val = sp.expand(quad.subs(p, claimed))
show("(K6) p_unc is a root of b T^2 - a C:", sp.simplify(sp.radsimp(val)) == 0,
     "; leading coeff in p:", sp.factor(sp.Poly(quad, p).LC()), "; p_unc(1/2) =", sp.nsimplify(claimed.subs(r, sp.Rational(1, 2))))
uu2 = a*CC/b
show("(K7) (b u)^2 = a^2 b (1+2p):", ok(b**2*uu2 - a**2*b*(1 + 2*p)),
     "; b u^2 - a u - a r at u = 2/b:", sp.factor(sp.cancel((b*u**2 - a*u - a*r).subs(u, 2/b))))
Fv = (sp.sqrt(a*b/CC) + b*r/(2*CC)).subs({r: sp.Rational(1, 2), p: 5})
show("Test case r=1/2, p=5: u^2 =", sp.nsimplify(uu2.subs({r: sp.Rational(1, 2), p: 5})),
     "; (b u)^2 =", (b**2*uu2).subs({r: sp.Rational(1, 2), p: 5}),
     "; F(t*) - (1/sqrt(22)+1/132) =", sp.simplify(Fv - (1/sp.sqrt(22) + sp.Rational(1, 132))))
