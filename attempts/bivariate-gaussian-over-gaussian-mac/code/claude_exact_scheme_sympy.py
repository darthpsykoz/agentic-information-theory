"""Symbolic verification (sympy) for attempts/bivariate-gaussian-over-gaussian-mac/
2026-12-13-claude-opus-5-5-asymmetric-hybrid-exact.md.

Normalisation: sigma^2 = N = 1, p = P/N, r = rho in (0,1), a = 1+r, b = 1-r,
C = a(1+2p).  Parametrise by u = sqrt(aC/b) > 1, so C = b u^2/a, p = (b u^2/a^2 - 1)/2,
t* = C/(r+u), v = (t*-1)/2, c^2 = p - v, H = C - r t*.

Scheme (one role; the other role swaps users 1 and 2):
  U_i = sqrt(q_i) S_i + W_i,   X_i = c S_i + d_i W_i,   W_i ~ N(0,1) iid,
  g_i := c - d_i sqrt(q_i)   (so X_i = g_i S_i + d_i U_i).
Posterior precision of (S1,S2) given (U1,U2,Y) is Sigma^{-1} + diag(q) + g g^T.
Equations (E1)-(E3) of the attempt reduce to q_i = K0 - g_i^2, g_1 g_2 = gamma.
The power equation d1^2 + d2^2 = 2v is N(s) = 0, N defined below.

Checks performed:
 (I1)  N(s) == kappa (s^2 - sigma s + gamma)^2 identically      [exact power fit]
 (I2)  sigma^2 - 4 gamma = (positive)                            [real g_1 != g_2]
 (I3)  q1+q2, q1*q2 closed forms; q1*q2 > 0  <=>  b u > 2         [feasibility]
 (I4)  individual MLK conditions Var(U_j|Y) >= 1 reduce to L > 0 and Q >= 0,
       Q is a perfect square ratio, L > 0 <=> Pm < 0, and Pm has a sign-definite
       numerator after the substitution m^2 = y0 + (b/2 - y0) s, r = t/(1+t).
Run:  python3 -m pip install sympy ; python3 claude_exact_scheme_sympy.py
"""
import sympy as sp

r, u, s, c = sp.symbols('r u s c', positive=True)
a, b = 1 + r, 1 - r
C = b*u**2/a
p = (C/a - 1)/2
ts = C/(r + u)
J = ts
v = sp.factor((J - 1)/2)
c2 = sp.factor(p - v)
H = sp.factor(C - r*J)
K0 = sp.factor((2*v/b + (H - J)/(a*J))/2)
gam = sp.factor(((H - J)/(a*J) - 2*v/b)/2)
kap = sp.factor(K0*(1 + 2*v) - c2)
print("v      =", v)
print("c^2    =", c2)
print("H      =", H)
print("K0     =", K0, "   K0+gamma =", sp.factor(K0 + gam), "   K0-gamma =", sp.factor(K0 - gam))
print("gamma  =", gam)
print("kappa  =", kap)

# (I1) quartic identity, with c treated symbolically and c^2 -> c2 afterwards
sigma = c*(K0 - gam)/kap
Ns = (c - s)**2*(K0*s**2 - gam**2) + (c*s - gam)**2*(K0 - s**2) - 2*v*(K0 - s**2)*(K0*s**2 - gam**2)
diff = sp.expand(Ns - kap*(s**2 - sigma*s + gam)**2)
def reduce_c(e):
    """replace c^k by c2^(k//2) c^(k%2), exactly (c^2 = c2)."""
    P = sp.Poly(sp.expand(e), c)
    out = 0
    for (k,), co in P.terms():
        out += co*c2**(k//2)*c**(k % 2)
    return out
diff = sp.Poly(diff, s)
res = []
for co in diff.all_coeffs():
    co = reduce_c(co)
    res.append(sp.simplify(sp.together(co)))
print("(I1) coefficients of N(s) - kappa (s^2 - sigma s + gamma)^2 :", res)
assert all(x == 0 for x in res)

# (I2) discriminant
sig2 = sp.factor(sp.together((c2*(K0 - gam)**2/kap**2)))
disc = sp.factor(sp.together(sig2 - 4*gam))
print("(I2) sigma^2 =", sig2)
print("     sigma^2 - 4 gamma =", disc)

# (I3) q1+q2 = 2K0 - (sigma^2 - 2 gamma), q1 q2 = K0^2 - K0(sigma^2 - 2 gamma) + gamma^2
qs = sp.factor(sp.together(2*K0 - (sig2 - 2*gam)))
qp = sp.factor(sp.together(K0**2 - K0*(sig2 - 2*gam) + gam**2))
print("(I3) q1+q2 =", qs)
print("     q1*q2 =", qp)
Pi = sp.expand(r**2 + r*u**2 + r*u + r - u**2 + u)
print("     check Pi == -2 a (r+u) v :", sp.simplify(Pi + 2*a*(r + u)*v) == 0)

# (I4) individual conditions.  Rational parametrisation m^2 = b(u-1)/(2(r+u)), c = u m / a.
m, x, y, t = sp.symbols('m x y t', positive=True)
uu = (b + 2*r*m**2)/(b - 2*m**2)
sub = {u: uu}
Hm, vm, K0m, gm = [sp.factor(e.subs(sub)) for e in (H, v, K0, gam)]
cm = sp.factor(uu*m/a)
assert sp.simplify(cm**2 - c2.subs(sub)) == 0
sigm = sp.factor(2*a*cm*(r + uu)/(b*uu**2))
assert sp.simplify(sigm**2 - sig2.subs(sub)) == 0
discm = sp.factor(sigm**2 - 4*gm)
q = K0m - x**2
A = sp.together(q**2*Hm - (cm*(1 + a*q) - x)**2)      # A_j >= 0  <=>  Var(U_j|Y) >= 1
num, den = sp.fraction(A)
modpoly = sp.Poly(sp.expand(sp.together(x**2 - sigm*x + gm)*sp.denom(sp.together(x**2 - sigm*x + gm))), x)
R = sp.rem(sp.Poly(sp.expand(num), x), modpoly).all_coeffs()
beta, alpha = R
alpha, beta = sp.factor(alpha/den), sp.factor(beta/den)
Lx = sp.factor(sp.together(alpha + beta*sigm/2))
Qx = sp.factor(sp.together((alpha + beta*sigm/2)**2 - beta**2*discm/4))
print("(I4) A_j = alpha + beta g_j ;  alpha + beta sigma/2 =", Lx)
print("     (alpha+beta sigma/2)^2 - beta^2 (sigma^2-4gamma)/4 =", Qx)
Pm = sp.expand(8*m**6*r**3 + 4*m**4*r**3 + 12*m**4*r**2 - 8*m**4*r - 8*m**4 + 4*m**2*r**4 - 2*m**2*r**3
               - 4*m**2*r**2 - 2*m**2*r + 4*m**2 + r**3 - 3*r**2 + 3*r - 1)
facs = [f for f, _ in sp.factor_list(sp.numer(Lx))[1]]
print('     Pm is a factor of numer(L):', any(sp.expand(f - Pm) == 0 or sp.expand(f + Pm) == 0 for f in facs))
Py = sp.expand(Pm.subs(m, sp.sqrt(y)))
y0 = a*b/(2*(2 + r*b))
print("     Pm(y=b/2) =", sp.factor(Py.subs(y, b/2)), " ; Pm(y=y0) =", sp.factor(Py.subs(y, y0)))
Ps = sp.factor(Py.subs(y, y0 + (b/2 - y0)*s))
numt = sp.factor(sp.numer(sp.together(Ps.subs(r, t/(1 + t)))))
dent = sp.factor(sp.denom(sp.together(Ps.subs(r, t/(1 + t)))))
print("     numerator after r=t/(1+t), y=y0+(b/2-y0)s :", numt)
print("     denominator                                :", dent)
