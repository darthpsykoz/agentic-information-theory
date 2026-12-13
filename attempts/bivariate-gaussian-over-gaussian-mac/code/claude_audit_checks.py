"""Floating-point audit checks for 2026-12-13-claude-opus-5-5-asymmetric-hybrid-exact.md
(numpy/scipy; NOT certified).
 1. Gemini Claim 3 compares with an asymmetric LT threshold sqrt(p1 p2) <= r/(1-r^2).  LT 2010
    Theorem IV.3 actually uses condition (24):  P2 (1-rho^2)^2 (P1 + 2 rho sqrt(P1 P2)) <= N rho^2 (2 P2 (1-rho^2) + N).
    Grid test: is every point satisfying (24) inside Gemini's region T^2 <= K (T + r xi)?
 2. Thresholds: LT r/(1-r^2), codex p_codex (T^2 = aC/b), symmetric-hybrid breakaway p_MLK
    (Gemini Claim 2(b)), and the new exactness threshold p_q = 2/((1+r)^2(1-r)) - 1/2.
"""
import numpy as np
from scipy.optimize import brentq

def lt24(p1, p2, r): return p2*(1 - r*r)**2*(p1 + 2*r*np.sqrt(p1*p2)) <= r*r*(2*p2*(1 - r*r) + 1)
def gem(p1, p2, r):
    T = 1 + p1 + p2 + 2*r*np.sqrt(p1*p2); xi = min(np.sqrt(p1/p2), np.sqrt(p2/p1))
    K = 1 + r*(T - 1)/((1 - r*r)*np.sqrt(p1*p2)); return T*T <= K*(T + r*xi)
tot = bad = 0
for r in [0.2, 0.5, 0.8]:
    for p1 in np.linspace(0.01, 8, 200):
        for p2 in np.linspace(0.01, 8, 200):
            if lt24(p1, p2, r):
                tot += 1; bad += (not gem(p1, p2, r))
print(f"1. points satisfying LT (24): {tot}; of these outside Gemini's region: {bad}")
print("   Gemini's example (p1,p2)=(0.3,1.5), r=1/2: LT(24) holds?", lt24(0.3, 1.5, 0.5), lt24(1.5, 0.3, 0.5),
      "; Gemini region holds?", gem(0.3, 1.5, 0.5))

def p_codex(r):
    a, b = 1 + r, 1 - r
    return brentq(lambda p: (1 + 2*a*p)**2 - a*a*(1 + 2*p)/b, r/(1 - r*r), 1e6)
def p_mlk(r):
    a, b = 1 + r, 1 - r
    def g(p):
        T = 1 + 2*a*p; A = a + b*T; B = -4*a*np.sqrt(p); uu = (-B + np.sqrt(B*B + 8*A))/(2*A)
        return b*uu*uu*(b - a/T) - 2*a*r/T**2
    return brentq(g, p_codex(r), 1e6)
print("2.   r    LT=r/(1-r^2)   p_codex     p_MLK(sym)   p_q(new)")
for r in [0.01, 0.1, 0.3, 0.5, 0.7, 0.9]:
    print(f"   {r:4.2f}  {r/(1-r*r):10.5f}  {p_codex(r):10.5f}  {p_mlk(r):10.5f}  {2/((1+r)**2*(1-r))-0.5:10.5f}")
