#!/usr/bin/env python3
"""Heuristic check for Claim 8: correlation shaping in the noiseless binary adder MAC.

User 1 sends pairs (a1,a2) of uniform bits with P(a1=a2)=(1+rho)/2; user 2 sends pairs
(b1,b2) with P(b1=b2)=(1-rho)/2 (opposite correlation).  Then the +-1 cross term
s1 t1 + s2 t2 has variance 2(1 - rho^2) (reduced), the outputs Y_i = a_i + b_i are
uncorrelated, yet H(Y1,Y2) < 3 bits.  We print the per-pair sum-rate loss 3 - H(Y1,Y2)
and the variance reduction 2 rho^2 (in units of s.t), and the ratios loss/rho^2, loss/rho^4 as rho -> 0 (the loss is QUARTIC in rho).
Usage: python3 pair_correlation.py
"""
import itertools, math

def H(d):
    return -sum(p * math.log2(p) for p in d.values() if p > 0)

for rho in [0.4, 0.2, 0.1, 0.05, 0.02, 0.01]:
    pa = {(a1, a2): ((1 + rho) / 4 if a1 == a2 else (1 - rho) / 4) for a1, a2 in itertools.product((0, 1), repeat=2)}
    pb = {(b1, b2): ((1 - rho) / 4 if b1 == b2 else (1 + rho) / 4) for b1, b2 in itertools.product((0, 1), repeat=2)}
    py = {}
    for (a, pa_) in pa.items():
        for (b, pb_) in pb.items():
            y = (a[0] + b[0], a[1] + b[1])
            py[y] = py.get(y, 0) + pa_ * pb_
    loss = 3 - H(py)
    print(f"rho={rho:5.2f}: sum-rate loss per pair = {loss:.3e} bits; cross-variance reduction = {2*rho*rho:.3e}; "
          f"loss/rho^2 = {loss/rho**2:.4f}; loss/rho^4 = {loss/rho**4:.4f} (1/(2 ln 2) = {1/(2*math.log(2)):.4f})")


# Exact constant-composition (SMG) sum dispersion of the super-letter (pair) MAC:
# V_cc = Var(g) - Var(E[g|a]) - Var(E[g|b]),  g(a,b) = -log2 P_{Y1Y2}(a+b),  a~pa, b~pb.
print("\nsuper-letter MAC with inputs (pa, pb): sum rate H(Y1Y2) and cc sum dispersion per pair (bits^2)")
for rho in [0.0, 0.1, 0.2, 0.4, 0.6]:
    pa = {(a1, a2): ((1 + rho) / 4 if a1 == a2 else (1 - rho) / 4) for a1, a2 in itertools.product((0, 1), repeat=2)}
    pb = {(b1, b2): ((1 - rho) / 4 if b1 == b2 else (1 + rho) / 4) for b1, b2 in itertools.product((0, 1), repeat=2)}
    py = {}
    for a, x in pa.items():
        for b, y_ in pb.items():
            y = (a[0] + b[0], a[1] + b[1]); py[y] = py.get(y, 0) + x * y_
    g = {(a, b): -math.log2(py[(a[0] + b[0], a[1] + b[1])]) for a in pa for b in pb}
    m = sum(pa[a] * pb[b] * g[(a, b)] for a in pa for b in pb)
    var = sum(pa[a] * pb[b] * (g[(a, b)] - m) ** 2 for a in pa for b in pb)
    ga = {a: sum(pb[b] * g[(a, b)] for b in pb) for a in pa}
    gb = {b: sum(pa[a] * g[(a, b)] for a in pa) for b in pb}
    va = sum(pa[a] * (ga[a] - m) ** 2 for a in pa); vb = sum(pb[b] * (gb[b] - m) ** 2 for b in pb)
    print(f"rho={rho:4.2f}: H(Y1Y2)={H(py):.6f} (max 3), V_cc per pair={var-va-vb:.6f} (rho=0: 0.5), "
          f"Var(g)={var:.6f}")
