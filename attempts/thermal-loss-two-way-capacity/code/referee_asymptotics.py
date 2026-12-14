"""Referee check (2026-12-14) of Claims 1 (data-processing part) and 3 of
2026-12-13-claude-opus-5-5-squashing-barrier.md.  Written independently of gaussian_squash.py.

(A) Exact series (sympy) of the Davis-Shirokov-Wilde unconstrained squashed bound
    [DSW18, arXiv:1801.08102v3, Eqs. (174),(175),(178)] and of the PLOB bound U,
    in t = 1 - (1-eta) N_B / eta, at fixed symbolic eta.
(B) Interval (mpmath.iv) enclosures of DSW/U at small t, showing the ratio -> 8/3.
(C) Elementary proof check that the data-processing bound -log2(1-eta/G),
    G = 1 + (1-eta) N_B, exceeds U on the whole non-EB region (independent of
    Barber-Pirandola): with a = 1-eta, x = N_B,
        ln 2 * (DP - U) = h(a) := ln(1+a x) + x ln(1-a) + x ln(1+1/x),
    h'(a) = x/(1+ax) - x/(1-a) < 0 for a > 0, and h(1/(1+x)) = ln((1+2x)/(1+x)) > 0.
(D) GEW16 thermal-state bound at the EB threshold (stays positive) and the
    'other-order' bottleneck bound min{-log2(1-T), log2(G/(G-1))} of DSW's decomposition.
Run: python3 referee_asymptotics.py   (needs sympy, mpmath; < 10 s)
"""
import sympy as sp
import mpmath as mp
from mpmath import iv

eta, t, x, a = sp.symbols('eta t x a', positive=True)

# ---------- (A) exact series ----------
T = eta*t            # loss transmissivity of DSW decomposition, Eq. (174): T = eta - (1-eta) N_B
G = 1/t              # amplifier gain, Eq. (175): G = eta/T
num = (1-T**2)*G*sp.log((1+T)/(1-T)) - (G**2-1)*T*sp.log((G+1)/(G-1))
B_nats = num/(1-G**2*T**2)       # Eq. (178) in nats
serB = sp.expand(sp.series(B_nats, t, 0, 6).removeO())
print("(A) DSW*ln2 series in t:", sp.factor(sp.expand(serB)))
NB = eta*(1-t)/(1-eta)
g = lambda y: (y+1)*sp.log(y+1) - y*sp.log(y)
V = -sp.log((1-eta)*eta**NB) - g(NB)          # U * ln 2
# U*ln2 = V(t): prove V(0) = V'(0) = 0 and V'' = eta/((1-t)(1-eta t)) symbolically,
# hence V = eta t^2/2 + O(t^3) by Taylor's theorem (V'' -> eta as t -> 0).
s_ = sp.symbols('s', positive=True)   # eta = 1/(1+s) makes 1-eta > 0 manifest to sympy
Vexp = sp.expand_log(V.subs(eta, 1/(1+s_)), force=True)
V0 = sp.simplify(sp.expand_log(Vexp.subs(t, 0), force=True))
V1 = sp.simplify(sp.expand_log(sp.diff(Vexp, t).subs(t, 0), force=True))
print("    V(0) =", V0, ";  V'(0) =", V1)
assert V0 == 0 and V1 == 0
Vpp = sp.simplify(sp.diff(Vexp, t, 2) - (eta/((1-t)*(1-eta*t))).subs(eta, 1/(1+s_)))
print("    V''(t) - eta/((1-t)(1-eta t)) simplifies to", Vpp)
assert Vpp == 0
cB = sp.simplify(serB.coeff(t, 2)); cV = sp.Rational(1, 2)*eta
print("    t^2 coefficients: DSW", cB, " U", cV, " ratio", sp.simplify(cB/cV))
assert sp.simplify(cB/cV - sp.Rational(8, 3)) == 0 and serB.coeff(t, 3) == 0

# ---------- (B) interval enclosures ----------
iv.dps = 40
def Biv(e, tt):
    e = iv.mpf(e); tt = iv.mpf(tt)
    TT = e*tt; GG = 1/tt
    n = (1-TT**2)*GG*iv.log((1+TT)/(1-TT)) - (GG**2-1)*TT*iv.log((GG+1)/(GG-1))
    return n/(1-e**2)/iv.log(2)
def Uiv(e, tt):
    e = iv.mpf(e); tt = iv.mpf(tt)
    nb = e*(1-tt)/(1-e)
    return (-iv.log(1-e) - nb*iv.log(e) - (nb+1)*iv.log(nb+1) + nb*iv.log(nb))/iv.log(2)
print("(B) interval enclosures of DSW/U (bits/bits)")
for e in ['0.2', '0.5', '0.9']:
    for tt in ['1e-1', '1e-2', '1e-3', '1e-4']:
        r = Biv(e, tt)/Uiv(e, tt)
        print(f"    eta={e} t={tt}  DSW/U in {iv.nstr(r, 15)}")

# ---------- (C) data-processing vs U ----------
h = sp.log(1+a*x) + x*sp.log(1-a) + x*sp.log(1+1/x)
G2 = 1 + a*x
DPmU = (-sp.log(1-(1-a)/G2)) - (-sp.log(a*(1-a)**x) - g(x))
print("(C) symbolic check ln2*(DP-U) - h(a) =", sp.simplify(sp.expand_log(DPmU - h, force=True)))
hp = sp.simplify(sp.diff(h, a))
print("    h'(a) =", hp, " (= -a x (1+x)/((1-a)(1+a x)) < 0)")
assert sp.simplify(hp + a*x*(1+x)/((1-a)*(1+a*x))) == 0
hthr = sp.simplify(sp.expand_log(h.subs(a, 1/(1+x)), force=True))
print("    h at threshold a = 1/(1+x):", hthr)
# interval grid confirmation
mn = None
for e in ['0.01', '0.1', '0.3', '0.5', '0.7', '0.9', '0.99', '0.999']:
    for nb in ['0.001', '0.01', '0.1', '0.5', '1', '2', '5', '10', '100']:
        ee, nn = iv.mpf(e), iv.mpf(nb)
        if not (nn < ee/(1-ee)):
            continue
        Gv = 1 + (1-ee)*nn
        dp = -iv.log(1-ee/Gv)/iv.log(2)
        u = (-iv.log(1-ee) - nn*iv.log(ee) - (nn+1)*iv.log(nn+1) + nn*iv.log(nn))/iv.log(2)
        d = dp - u
        assert d.a > 0
        mn = d.a if mn is None or d.a < mn else mn
print("    interval grid: DP - U > 0 everywhere; min lower endpoint =", iv.nstr(mn, 6))

# ---------- (D) GEW at threshold, bottleneck bound ----------
mp.mp.dps = 30
def gew(e, nb):
    Gg = 1 + (1-e)*nb; Tt = e/Gg
    return ((1-Tt**2)*Gg*mp.log((1+Tt)/(1-Tt), 2) - (Gg**2-1)*Tt*mp.log((Gg+1)/(Gg-1), 2))/(1-Gg**2*Tt**2)
print("(D) GEW16 bound at the EB threshold N_B = eta/(1-eta):")
for e in [mp.mpf('0.2'), mp.mpf('0.5'), mp.mpf('0.9')]:
    print(f"    eta={e}: GEW = {mp.nstr(gew(e, e/(1-e)), 8)} bits (> 0)")
print("    bottleneck min{-log2(1-eta t), log2(1/(1-t))} / U near threshold (order t vs t^2):")
for e in [mp.mpf('0.5')]:
    for tt in [mp.mpf('0.1'), mp.mpf('0.01')]:
        nb = e*(1-tt)/(1-e)
        U = -mp.log((1-e)*e**nb, 2) - ((nb+1)*mp.log(nb+1, 2) - nb*mp.log(nb, 2))
        bn = min(-mp.log(1-e*tt, 2), -mp.log(1-tt, 2))
        print(f"    eta={e} t={tt}: bottleneck/U = {mp.nstr(bn/U, 6)}")

# ---------- (E) constants quoted in the attempt's audit of the 2026-12-12 attempt ----------
mp.mp.dps = 30
p = mp.findroot(lambda q: q**4 + 4*q - 1, 0.25)
alpha = mp.log(4/(1+p**2))/mp.log(mp.sqrt(2))
det = (1-p)*(1+p)**2/2
print("(E) p (root of p^4+4p=1) =", mp.nstr(p, 12), "; alpha =", mp.nstr(alpha, 8),
      "; det =", mp.nstr(det, 12), "(2-sqrt2 =", mp.nstr(2-mp.sqrt(2), 12), "); |eig| =",
      mp.nstr(mp.sqrt(det), 6))
