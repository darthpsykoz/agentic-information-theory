"""Referee float/mpmath cross-checks (2026-12-13), independent of the attempt's code.
(i)  max_p (1-p)h(p) and kappa(p*) of Claim 5, and the 1/Lambda coefficient of
     Ubar - C_det on the line a=R^k, r=R, extracted numerically at very large R (mpmath),
     compared with the closed-form kappa(p).
(ii) Ubar2 = max_g min{A, B+h, c(r)} at (8.5e7, 0, 3162)  (Claim 8 upper end).
(iii) Grid scan of Ubar2 - C_det (Claim 2 numerical statement), vectorised numpy, finer g grid.
"""
import numpy as np
import mpmath as mp
mp.mp.dps = 60
ln2 = mp.log(2)
h = lambda g: -(g*mp.log(g) + (1-g)*mp.log(1-g))
def kappa(p):
    q = 1-p; hh = h(p); hp = mp.log(q/p)
    Psi = (p*mp.log(p) - q*mp.log(q))/2; Psip = mp.log(p*q)/2 + 1
    return q*p*(hp*(Psi+hh) + Psip*hh) - p*hh/2*(mp.log(p)+1)
pst = mp.findroot(lambda p: mp.diff(lambda t: (1-t)*h(t), p), 0.3)
print("p* =", mp.nstr(pst, 12), " max (1-p)h(p) =", mp.nstr((1-pst)*h(pst)/ln2, 12), "bits",
      " kappa(p*) =", mp.nstr(kappa(pst)/ln2, 10), "bits")

def maxmin(Af, Bf, g0):
    g = mp.findroot(lambda g: Af(g) - Bf(g), g0)
    return Af(g), g

for k in [mp.mpf(1)/pst - 1, mp.mpf('1.0'), mp.mpf('4.0'), mp.mpf('0.5')]:
    p = 1/(1+k)
    for Lam in [mp.mpf(10)**3, mp.mpf(10)**4, mp.mpf(10)**5]:
        R = mp.exp(2*Lam); a = R**k
        A = lambda g: g*mp.log(1 + a/g)/2
        B = lambda g: (1-g)*mp.log(1 + R/(1-g))/2
        cd, _ = maxmin(A, B, p)
        cu, _ = maxmin(A, lambda g: B(g) + h(g), p)
        print(f"k={mp.nstr(k,6)} Lam=1e{int(mp.log10(Lam))}: (Ubar-Cdet-qh)*Lam = "
              f"{mp.nstr((cu-cd-(1-p)*h(p))*Lam/ln2, 10)} bits;  kappa(p) = {mp.nstr(kappa(p)/ln2, 10)} bits")

a, r = mp.mpf(85000000), mp.mpf(3162)
A = lambda g: g*mp.log(1 + a/g)/2
B = lambda g: (1-g)*mp.log(1 + r/(1-g))/2
cap = mp.log(1+r)/2
cd, gd = maxmin(A, B, 0.3)
cu, gu = maxmin(A, lambda g: B(g) + h(g), 0.35)
print("(ii) C_det(8.5e7,0,3162) =", mp.nstr(cd/ln2, 12), "bits at g =", mp.nstr(gd, 10),
      "; Ubar2 =", mp.nstr(min(cu, cap)/ln2, 12), "bits at g =", mp.nstr(gu, 10),
      "; c(r) =", mp.nstr(cap/ln2, 8))

def A_(g, a): return 0.5*g*np.log1p(a/g)
def B_(g, r): return 0.5*(1-g)*np.log1p(r/(1-g))
gs = np.linspace(1e-8, 1-1e-8, 200001)
hg = -(gs*np.log(gs) + (1-gs)*np.log1p(-gs))
best = (0, None)
for rdb in np.arange(-10, 80.5, 1.0):
    r = 10**(rdb/10); Bg = B_(gs, r); cap = 0.5*np.log1p(r)
    for adb in np.arange(-10, 160.25, 0.5):
        a = 10**(adb/10); Ag = A_(gs, a)
        cdet = np.max(np.minimum(Ag, Bg))
        ub = np.max(np.minimum(Ag, np.minimum(Bg + hg, cap)))
        if ub - cdet > best[0]:
            best = (ub - cdet, (adb, rdb))
print("(iii) max grid Ubar2 - C_det = %.5f bits at (S12 dB, S23 dB) = %s" % (best[0]/np.log(2), best[1]))
