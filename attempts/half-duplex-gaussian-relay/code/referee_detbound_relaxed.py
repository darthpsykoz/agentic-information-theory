"""Referee: relaxed deterministic cut-set bound C_det <= max_g min{A_{a+d}(g), B_rr(g)} + d/2
(rr=(sqrt d+sqrt r)^2), certified with an exact-rational bisection bracket in Arb, plus the
unrelaxed bound on a refined rational grid around the crossing (monotone cell bounds)."""
import sys
from fractions import Fraction
from flint import arb, fmpq, ctx
ctx.prec = 128
LN2 = arb(2).log()
c = lambda z: (1 + z).log() / 2
ed = lambda u, z: arb(0) if u == 0 else arb(u) * c(arb(z) / arb(u))
def q(s):
    f = Fraction(s); return fmpq(f.numerator, f.denominator)
a, d, r = q(sys.argv[1]), q(sys.argv[2]), q(sys.argv[3])
rr = (arb(d).sqrt() + arb(r).sqrt()) ** 2
F = lambda g: ed(g, a + d)
G = lambda g: (1 - arb(g)) * c(rr / (1 - arb(g)))
lo, hi = fmpq(1, 10**9), fmpq(10**9 - 1, 10**9)
for _ in range(120):
    m = (lo + hi) / 2
    if F(m) < G(m): lo = m
    elif F(m) > G(m): hi = m
    else: break
assert F(lo) < G(lo) and F(hi) > G(hi)
ub1 = min(F(hi).upper(), G(lo).upper()) + arb(d) / 2
print("relaxed  C_det <=", (ub1 / LN2).str(12), "bits; crossing g ~", float(lo))
# unrelaxed, refined grid: coarse cells away from crossing, fine near it
g0 = lo
def cellbound(gl, gh):
    Fc = ed(gh, a + d) + ed(1 - gl, d)
    Gc = ed(gh, d) + (1 - arb(gl)) * c(rr / (1 - arb(gl)))
    return min(Fc.upper(), Gc.upper())
pts = [fmpq(i, 1000) for i in range(0, 1001)]
lo_w, hi_w = g0 - fmpq(1, 100), g0 + fmpq(1, 100)
pts = [p for p in pts if p < lo_w or p > hi_w] + [lo_w + (hi_w - lo_w) * fmpq(j, 20000) for j in range(20001)]
pts = sorted(set(pts))
best = max(cellbound(pts[i], pts[i + 1]) for i in range(len(pts) - 1))
print("unrelaxed C_det <=", (arb(best) / LN2).str(12), "bits (refined rational grid)")
