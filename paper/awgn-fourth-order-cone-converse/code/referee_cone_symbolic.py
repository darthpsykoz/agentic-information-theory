#!/usr/bin/env python3
"""Exact symbolic check (sympy) of the algebra in Appendix D (cone-bound expansion).

Recomputes from the Gaussian integrals of Step 3: p(Bz), w_2, e, lambda_* e and
(1/2) zeta''(c_*) tau^2, and verifies that the constant term of j_n - L_n equals U(P, eps).
"""
import sympy as sp

P = sp.Symbol('P', positive=True)
z = sp.Symbol('z', real=True)
x = sp.Symbol('x', real=True)
u = sp.Symbol('u', real=True)
phi = lambda t: sp.exp(-t ** 2 / 2) / sp.sqrt(2 * sp.pi)
sig = sp.sqrt(P / 2); B = sp.sqrt(1 + P / 2)

# p(u) directly from its definition: E[phi(u+sig N) r(N)] + (sqrt2/3) E[Phi(u+sig N) He3(N)]
r = -sp.sqrt(P) / 2 - sp.sqrt(P) * x ** 2 / 4 + u * x / sp.sqrt(2)
term1 = sp.integrate(phi(u + sig * x) * r * phi(x), (x, -sp.oo, sp.oo))
v = u / B
edg = sp.sqrt(2) / 3 * sig ** 3 * (v ** 2 - 1) * phi(v) / B ** 3  # = (sqrt2/3) sig^3 E phi''(u+sig N)
p_Bz = sp.simplify((term1 + edg).subs(u, B * z) / phi(z))
claimed_p = -sp.sqrt(2 * P) * ((5 * P + 12) * z ** 2 + 10 * P + 18) / (12 * (P + 2) ** sp.Rational(3, 2))
assert sp.simplify(p_Bz - claimed_p) == 0
w2 = sp.simplify(-B * p_Bz)
assert sp.simplify(w2 - sp.sqrt(P) * ((5 * P + 12) * z ** 2 + 10 * P + 18) / (12 * (P + 2))) == 0
lam = sp.sqrt(P * (1 + P)); tau = B * (1 + P) ** sp.Rational(-3, 2)
e = w2 / (1 + P) ** sp.Rational(3, 2) - 3 * sp.sqrt(P) * (1 + P / 2) / (2 * (1 + P) ** sp.Rational(5, 2)) * z ** 2
le = sp.expand(sp.simplify(lam * e))
assert sp.simplify(le - (P * (5 * P + 9) / (6 * (1 + P) * (2 + P)) - P * (4 * P ** 2 + 19 * P + 24) * z ** 2 / (12 * (1 + P) ** 2 * (2 + P)))) == 0
half = sp.simplify((1 + 2 * P) * (1 + P) * tau ** 2 / 2)
assert sp.simplify(half - (P + 2) * (2 * P + 1) / (4 * (1 + P) ** 2)) == 0
assert sp.simplify(lam * tau - sp.sqrt(P * (P + 2) / 2) / (1 + P)) == 0  # = sqrt(V)
S = (6 + 6 * P + 4 * P ** 2 + P ** 3) / (6 * (1 + P) ** 2 * (2 + P))
logpart = sp.log(2 * sp.pi) / 2 + sp.log(lam) - 3 * sp.log(1 + P) / 2
assert sp.simplify(sp.expand_log(logpart - sp.log(2 * sp.pi * P / (1 + P) ** 2) / 2, force=True)) == 0
total = logpart + le + half * z ** 2
U = S * z ** 2 + P * (5 * P + 9) / (6 * (1 + P) * (2 + P)) + sp.log(2 * sp.pi * P / (1 + P) ** 2) / 2
assert sp.simplify(sp.expand_log(total - U, force=True)) == 0
print("Appendix D algebra verified: lim (j_n - L_n) = U(P, eps) exactly.")
