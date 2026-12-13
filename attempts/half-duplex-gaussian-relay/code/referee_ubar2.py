"""Referee: rigorous (Arb) upper bound on the line-network envelope
Ubar2(a,r) = max_g min{A(g), B(g)+h(g), c(r)} >= C_rand(a,0,r)   (attempt's Claim 2),
on a rational partition of [0,1]: A <= A(g_hi), B <= B(g_lo), h <= max of the concave h on the cell.
Also a sign scan of kappa(p) (Claim 5) in mpmath."""
import sys
from fractions import Fraction
from flint import arb, fmpq, ctx
import mpmath as mp
ctx.prec = 128
LN2 = arb(2).log()
c = lambda z: (1 + z).log() / 2
def h(g):
    g = arb(g)
    if g == 0 or g == 1: return arb(0)
    return -(g * g.log() + (1 - g) * (1 - g).log())
def hmax(gl, gh):
    if gl <= fmpq(1, 2) <= gh: return h(fmpq(1, 2))
    return max(h(gl).upper(), h(gh).upper())
a, r = fmpq(int(sys.argv[1])), fmpq(int(sys.argv[2]))
A = lambda g: arb(0) if g == 0 else arb(g) * c(arb(a) / arb(g))
B = lambda g: arb(0) if g == 1 else (1 - arb(g)) * c(arb(r) / (1 - arb(g)))
N = 20000
best = None
for i in range(N):
    gl, gh = fmpq(i, N), fmpq(i + 1, N)
    v = min(A(gh).upper(), (B(gl) + arb(hmax(gl, gh))).upper(), c(arb(r)).upper())
    best = v if best is None else max(best, v)
print("Ubar2(%s, %s) <= %s bits (Arb, %d rational cells)" % (sys.argv[1], sys.argv[2], (arb(best) / LN2).str(10), N))
mp.mp.dps = 30
def kappa(p):
    q = 1 - p; hh = -(p*mp.log(p) + q*mp.log(q)); hp = mp.log(q/p)
    Psi = (p*mp.log(p) - q*mp.log(q))/2; Psip = mp.log(p*q)/2 + 1
    return q*p*(hp*(Psi+hh) + Psip*hh) - p*hh/2*(mp.log(p)+1)
ps = [mp.mpf(i)/1000 for i in range(1, 1000)]
bad = [p for p in ps if (p < 0.5 and kappa(p) <= 0) or (p > 0.5 and kappa(p) >= 0)]
print("kappa sign violations on p = 0.001..0.999 (step 0.001):", len(bad), "; kappa(1/2) =", mp.nstr(kappa(mp.mpf(1)/2), 5))
