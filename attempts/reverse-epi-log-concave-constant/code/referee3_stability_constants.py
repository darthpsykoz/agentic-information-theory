"""Referee-3: checks for Claims 3-5 of 2026-12-13-gemini-4-neon-audit-and-extensions.md.

(A) Arithmetic of the explicit constants (exact rationals / 40-digit mpmath), including the
    constant slip in Step 3.4 (sqrt(8A) <= (384 eta1)^{1/4}, not (48 eta1)^{1/4}).
(B) Step 4.1 bounds on near-extremal pairs: r - 1 <= 14 sqrt(eps), eta_X <= 25 eps,
    eta_Y <= 3 eps, with eps computed by adaptive quadrature for
    X = Gamma(k) (unit-ish scale), Y = -c * Gamma(k') etc.
(C) The Phi(lambda) bounds of Claim 5: lower <= upper on a grid of lambda.

Usage: PYTHONPATH=<dir containing mpmath> python3 referee3_stability_constants.py
"""
from fractions import Fraction as Fr
import math
import mpmath as mp
from scipy import integrate, special
import numpy as np

mp.mp.dps = 40
e = mp.e

# ---------------- (A) constants ----------------
print("(A) constants")
print("  sqrt(2(e-1)) 6^{1/4} =", mp.nstr(mp.sqrt(2 * (e - 1)) * mp.mpf(6) ** 0.25, 8), "(claimed <= 3)")
print("  8 sqrt(8A) with A <= sqrt(6 eta1):  8*(384)^{1/4} =", mp.nstr(8 * mp.mpf(384) ** 0.25, 8),
      " [attempt wrote 8*(48)^{1/4} =", mp.nstr(8 * mp.mpf(48) ** 0.25, 8), "< 22]")
print("  2(2000(e+1))^{1/3} =", mp.nstr(2 * (2000 * (e + 1)) ** (mp.mpf(1) / 3), 8), "(claimed < 40)")
print("  corrected combination: max(35.42, 40) + 3 = 43 <= 45  ->  45 survives")
print("  45 * 240000^{-1/4} =", mp.nstr(45 * mp.mpf(240000) ** -0.25, 8), "(> 2 needed)")
print("  branch-1 ratio (e^2/4)(17689/16393) =", mp.nstr(e**2 / 4 * mp.mpf(17689) / 16393, 10))
print("  (97/16+289/72)(17/12)(13/4) =", float((Fr(97, 16) + Fr(289, 72)) * Fr(17, 12) * Fr(13, 4)))
print("  (1.27^2+1+2*1.09^2)*1.09*2.27 =", (1.27**2 + 1 + 2 * 1.09**2) * 1.09 * 2.27)
print("  sqrt(729/100 * 26) =", math.sqrt(7.29 * 26), "(< 14)")
print("  1 - 145/816 =", 1 - 145 / 816, "(> 4/5)")
print("  225*sqrt5 + 3.3 =", 225 * math.sqrt(5) + 3.3, "; 225*3^{1/4} =", 225 * 3 ** 0.25)
m, s1, s2 = mp.mpf(1) / 2, mp.mpf(3) / 2, mp.mpf(1) / 5
Ep = (m + 2) * mp.e**(-m)
H = mp.log(s1 + s2) + Ep / s1 + (Ep - (2 - m)) / s2
print("  Gibbs test value log(1.7)+E W(Gamma2) =", mp.nstr(H, 12), "(claimed < 1.6232)")
print("  h(Gamma(2)) = 1 + gamma =", mp.nstr(1 + mp.euler, 10), "; h(Laplace) = 1+log 2 =", mp.nstr(1 + mp.log(2), 10))
tau_min = ((1 + mp.log(2) - mp.mpf("1e-4") - mp.mpf("1.6232")) / 20) ** 2
print("  tau lower bound if same orientation:", mp.nstr(tau_min, 6),
      "; 805 eps^{1/4} < tau_min  <=>  eps <", mp.nstr((tau_min / 805) ** 4, 6))
# Var(U) <= G_U^2 check on uniform and exponential
print("  Var/G^2: Exp =", 1.0, "; Unif[0,1] =", (1 / 12) / (1 / 3) ** 2)

# ---------------- (B) Step 4.1 on near-extremal pairs ----------------
print("(B) Step 4.1 bounds on near-extremal pairs")


def gamma_pdf(k, scale, sign):
    def f(x):
        t = sign * x / scale
        return 0.0 if t <= 0 else math.exp((k - 1) * math.log(t) - t - math.lgamma(k)) / scale
    return f


def h_gamma(k, scale):
    return k + math.lgamma(k) + (1 - k) * special.digamma(k) + math.log(scale)


def gini_gamma(k, scale):
    # G = E|X - X'| for Gamma(k): 2 Gamma(k+1/2) / (sqrt(pi) Gamma(k)) * 2 ... use quadrature
    F = lambda x: special.gammainc(k, x / scale)
    return 2 * integrate.quad(lambda x: F(x) * (1 - F(x)), 0, np.inf, limit=400)[0]


def h_sum(fx, fy, lo, hi):
    """entropy of X + Y with f_S(z) = int f_X(x) f_Y(z - x) dx; here X >= 0, Y <= 0"""
    def fs(z):
        a = max(0.0, z)
        return integrate.quad(lambda x: fx(x) * fy(z - x), a, a + 80, limit=400, epsabs=1e-14)[0]
    def integrand(z):
        v = fs(z)
        return -v * math.log(v) if v > 0 else 0.0
    return integrate.quad(integrand, lo, hi, points=[0.0], limit=400, epsabs=1e-12)[0]


for kx, ky, cy in [(1.05, 1.05, 1.0), (1.02, 1.0, 1.0), (1.0, 1.0, 1.05), (1.1, 1.0, 1.02), (1.0, 1.2, 0.9)]:
    fx, fy = gamma_pdf(kx, 1.0, 1), gamma_pdf(ky, cy, -1)
    hs = h_sum(fx, fy, -60, 60)
    hx, hy = h_gamma(kx, 1.0), h_gamma(ky, cy)
    ratio = math.exp(2 * hs) / (math.exp(2 * hx) + math.exp(2 * hy))
    eps = 1 - ratio / 2
    gx, gy = gini_gamma(kx, 1.0), gini_gamma(ky, cy)
    sx, sy = math.exp(hx - 1), math.exp(hy - 1)
    if gx < gy:
        gx, gy, sx, sy = gy, gx, sy, sx
    r = gx / gy
    etaX, etaY = 1 - gx / sx, 1 - gy / sy
    print(f"  X=Gamma({kx}), Y=-{cy}Gamma({ky}): eps={eps:.3e}  r-1={r-1:.3e} (<= {14*math.sqrt(max(eps,0)):.3e})"
          f"  etaX={etaX:.3e} (<= {25*eps:.3e})  etaY={etaY:.3e} (<= {3*eps:.3e})")

# ---------------- (C) Phi(lambda) bounds ----------------
print("(C) Phi(lambda): lower (1+l)^2/(1+l^2) vs claimed upper bound")
for lam in [1e-4, 1e-2, 0.1, 0.3, 0.5, 0.8, 0.87, 0.95, 0.99]:
    a = math.sqrt(1 + 2 / lam) - 1
    inf_val = math.log(1 + 2 / a) + a * lam
    up = min(2 - 2 * min(1e-4, (1 - lam) ** 2 / (225 * lam**2)), math.exp(2 * inf_val) / (1 + lam**2))
    low = (1 + lam) ** 2 / (1 + lam**2)
    print(f"  lambda={lam:<6}: lower {low:.6f}  upper {up:.6f}  gap {up-low:.2e}")
