#!/usr/bin/env python3
"""Independent referee checks (exact / symbolic where possible) for Claims 3, 5, 6 of
attempts/gaussian-ic-feedback-capacity/2026-12-13-claude-opus-5-5-epi-slack-anatomy.md

Needs sympy, mpmath, numpy, scipy.  Exact (sympy) items are marked EXACT; others are
floating-point evidence only.
"""
import sympy as sp
import numpy as np
from scipy.optimize import minimize_scalar

P, s, g, eps, r = sp.symbols('P s g epsilon rho', positive=True)

print("[1] EXACT: blended-gain fixed point (gemini Step 1.2, re-derived)")
# symmetric 1-tap: E = (I-gH)X - gZ, Cov(X)=P[[1,rho],[rho,1]], A=diag(a,-a).
H = sp.Matrix([[1, s], [s, 1]])
K = P*sp.Matrix([[1, 1-eps], [1-eps, 1]])
M = sp.eye(2) - g*H
CE = M*K*M.T + g**2*sp.eye(2)
u, v = sp.simplify(CE[0, 0]), sp.simplify(CE[0, 1])
# fixed point A CE A^T = K with A = diag(a,-a): a^2 u = P, -a^2 v = P(1-eps)  <=>  u(1-eps)+v=0
quad = sp.expand(u*(1-eps) + v)
gb = P/(1+(1+s)*P)
qb = sp.factor(sp.simplify(quad.subs(g, gb)*(1+(1+s)*P)**2))
print("   u(1-eps)+v at blended gain, times (1+(1+s)P)^2 =", qb)
eps_b = 2*(2+P)/((2+P)+sp.sqrt((2+P)**2+8*s*P*(1+s*P)*(2+P)))
chk = sp.simplify(qb.subs(eps, eps_b))
print("   residual at gemini's closed-form epsilon:", sp.simplify(sp.radsimp(chk)))
a2_b = sp.simplify(P/u.subs({g: gb, eps: eps_b}))
Xblend = 2*(1+(1+s)*P)**2/(P+sp.sqrt((2+P)**2+8*s*P*(1+s*P)*(2+P)))
for PP, ss in [(10, sp.Rational(1, 3)), (sp.Rational(7, 2), 2), (1000, sp.Rational(1, 10))]:
    print(f"   P={PP}, s={ss}: a^2 - X_blend =", sp.N(a2_b.subs({P: PP, s: ss}) - Xblend.subs({P: PP, s: ss}), 40))

print("[2] EXACT: low-SNR slopes, in units of P/(2 ln 2)  (rate ~ slope * P/(2 ln 2))")
def slope(expr_inside):   # rate = 1/2 log2(expr_inside); slope = d/dP expr_inside at P=0
    return sp.simplify(sp.limit(sp.diff(expr_inside, P), P, 0))
XDF = ((1+s)*sp.sqrt(1+s**2*P)-1)/s
print("   DF slope:", sp.factor(slope(XDF)))
print("   blended 1-tap slope:", slope(Xblend))
# outer: U slope (1+s^2)(1-rho^2); EPI slope: R(1+s^2/(1+s^2)) <= (1+s^2+2 s rho) P/(2ln2)
Usl = (1+s**2)*(1-r**2)
Esl = (1+s**2+2*s*r)*(1+s**2)/(1+2*s**2)
rho_star = [x for x in sp.solve(sp.Eq(Usl, Esl), r) if sp.simplify(x.subs(s, 1)) > 0][0]
print("   U/EPI crossing rho* =", sp.simplify(rho_star), " attempt:", "s(sqrt(2+2s^2)-1)/(1+2s^2)",
      " diff =", sp.simplify(rho_star - s*(sp.sqrt(2+2*s**2)-1)/(1+2*s**2)))
print("   outer slope at s=1 =", sp.nsimplify(sp.simplify(Usl.subs(r, rho_star).subs(s, 1))))
print("   DF slope s(1+s)/2 at s=5/4, 3, 10:", [sp.Rational(5, 4)*sp.Rational(9, 4)/2, 6, 55])

print("[3] float: best symmetric 1-tap low-SNR slope (optimised over g), confirms 'slope 1' sketch")
def lin1(P, s, g):
    Aq = 2*P*(1-g)*g*s; Bq = 2*P*(1-g-g*s)**2 + g*g
    e = 2*Bq/(Bq+np.sqrt(Bq*Bq+4*Aq*Bq)) if Aq > 0 else 1.0
    uu = P*((1-g-g*s)**2 + 2*(1-g)*g*s*e) + g*g
    return 0.5*np.log2(P/uu)
for ss in [0.5, 1.0, 3.0, 10.0]:
    for PP in [1e-4, 1e-6, 1e-8]:
        best = max(lin1(PP, ss, gg) for gg in np.concatenate([np.logspace(-12, -0.0001, 4000)]))
        print(f"   s={ss} P={PP:g}: best 1-tap slope = {best/(PP/(2*np.log(2))):.6f}")

print("[4] EXACT: codex Claim 1 example (P,Q,s,t)=(24,3,1,1/2): K=[[24,6],[6,3]], det V")
Hc = sp.Matrix([[1, 1], [sp.Rational(1, 2), 1]]); Kc = sp.Matrix([[24, 6], [6, 3]])
print("   D = det(I + H K H^T) =", (sp.eye(2) + Hc*Kc*Hc.T).det(), "  (2^(2*3) = 64)")
