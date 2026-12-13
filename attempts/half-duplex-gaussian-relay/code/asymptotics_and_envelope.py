"""(i) Check of the second-order expansion (Claim 5) against the entropy-relaxed bound;
(ii) grid scan of Ubar2 - C_det, the line-network gain envelope (Claim 2, numerical).
Floats only (numerical evidence, not a certificate)."""
import numpy as np
from line_gain import A, B, h, crossing, C_det, LOG2

def kappa(p):
    q = 1 - p; hh = -(p*np.log(p) + q*np.log(q)); hp = np.log(q/p)
    Psi = (p*np.log(p) - q*np.log(q))/2; Psip = 0.5*np.log(p*q) + 1
    return q*p*(hp*(Psi + hh) + Psip*hh) - p*hh/2*(np.log(p) + 1), q*hh

print("(i) a = R^k, r = R, Lam = ln(R)/2")
for k in [1.0, 2.4, 4.0]:
    p = 1/(1 + k)
    for lr in [4, 8, 16, 32, 64]:
        R = 10.0**lr; a = R**k; Lam = 0.5*np.log(R)
        cd, _ = crossing(lambda g: float(A(g, a)), lambda g: float(B(g, R)))
        cu, _ = crossing(lambda g: float(A(g, a)), lambda g: float(B(g, R) + h(g)), lo=1e-6, hi=0.999)
        kp, qh = kappa(p)
        print(f"k={k} log10R={lr}: Ubar-Cdet={(cu-cd)/LOG2:.6f}  qh+kappa/Lam={(qh+kp/Lam)/LOG2:.6f}"
              f"  qh={qh/LOG2:.6f}  (resid)*Lam^2={(cu-cd-qh-kp/Lam)*Lam**2:.4f}")
pp = np.linspace(1e-6, 1-1e-6, 200001)
print("max_p (1-p)h(p) =", ((1-pp)*h(pp)).max()/LOG2, "bits at p =", pp[np.argmax((1-pp)*h(pp))])
print("kappa(p*) =", kappa(pp[np.argmax((1-pp)*h(pp))])[0]/LOG2, "bits")

print("(ii) Ubar2 - C_det, Ubar2 = max_g min{A, B+h, c(r)}")
gs = np.linspace(1e-7, 1-1e-7, 40001)
best = (0, None)
for rdb in np.arange(-10, 81, 1.0):
    r = 10**(rdb/10)
    for adb in np.arange(-10, 161, 0.5):
        a = 10**(adb/10)
        cd, _ = C_det(a, r)
        v = np.minimum(A(gs, a), np.minimum(B(gs, r) + h(gs), 0.5*np.log1p(r)))
        gap = (v.max() - cd)/LOG2
        if gap > best[0]:
            best = (gap, (rdb, adb))
print("max over grid r in [-10,80] dB, a in [-10,160] dB:", best)
