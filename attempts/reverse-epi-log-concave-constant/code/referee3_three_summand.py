"""Referee-3: independent checks of the k-summand claims in
2026-12-13-gemini-4-neon-audit-and-extensions.md (Claim 5, section 5.3).

(a) h(E1 - E2 + E3) by 50-digit mpmath quadrature of the explicit density versus the
    closed form 1 + log 4 - (sqrt(e)/2) E1(1/2), and the ratio N(S3)/(3 N(E)).
(b) Gamma(5) ratio N(Gamma(5))/(5 N(E)) from the digamma closed form.
(c) The family E1 - a(E2 + E3): the equal-scale alternating point a = 1 is not a
    maximiser, so (16/3)exp(-sqrt(e)E1(1/2)) is only a lower bound for C_{1,3}^*.
(d) The 1D "flip" quantity min(N(X+Y), N(X-Y))/(N(X)+N(Y)) for the opposite-exponential
    witness, relevant to the R^d sharpness claim.

Usage: PYTHONPATH=<dir containing mpmath> python3 referee3_three_summand.py
"""
import math
import mpmath as mp

mp.mp.dps = 50

# ---------- (a) closed form for S3 = E1 - E2 + E3 ----------
def f_s3(z):
    return mp.e**z / 4 if z <= 0 else (2 * z + 1) * mp.e**(-z) / 4

mass = mp.quad(f_s3, [-mp.inf, 0, mp.inf])
h_num = -mp.quad(lambda z: f_s3(z) * mp.log(f_s3(z)), [-mp.inf, 0, mp.inf])
h_closed = 1 + mp.log(4) - mp.sqrt(mp.e) / 2 * mp.e1(mp.mpf(1) / 2)
ratio3 = mp.e**(2 * h_num) / (3 * mp.e**2)        # N(S3)/(3 N(E)), N(E) = e^2/(2 pi e)
ratio3_closed = mp.mpf(16) / 3 * mp.e**(-mp.sqrt(mp.e) * mp.e1(mp.mpf(1) / 2))
print("(a) mass             =", mp.nstr(mass, 30))
print("    h(S3) quadrature =", mp.nstr(h_num, 30))
print("    h(S3) closed     =", mp.nstr(h_closed, 30))
print("    |diff|           =", mp.nstr(abs(h_num - h_closed), 5))
print("    ratio quadrature =", mp.nstr(ratio3, 20), " closed =", mp.nstr(ratio3_closed, 20))
# Gamma(3) (same orientation) for contrast
h_g3 = 3 + mp.log(2) - 2 * mp.digamma(3)
print("    Gamma(3) ratio   =", mp.nstr(mp.e**(2 * h_g3) / (3 * mp.e**2), 15))

# ---------- (b) Gamma(k) ratios ----------
for k in [2, 3, 4, 5, 6, 10, 100, 10000]:
    hk = k + mp.loggamma(k) + (1 - k) * mp.digamma(k)
    print(f"(b) Gamma({k}) ratio N/(k N(E)) = {mp.nstr(mp.e**(2*hk)/(k*mp.e**2), 12)}")
print("    2 pi / e =", mp.nstr(2 * mp.pi / mp.e, 12))

# ---------- (c) one-parameter family S = E1 - a(E2 + E3), exact quadrature ----------
mp.mp.dps = 20
def ratio_a(a):
    def f(z):
        return mp.quad(lambda x: mp.e**(-x) * (x - z) / a**2 * mp.e**(-(x - z) / a),
                       [max(0, z), mp.inf])
    h = -mp.quad(lambda z: f(z) * mp.log(f(z)), [-mp.inf, -5, 0, 5, mp.inf])
    return mp.e**(2 * h) / (mp.e**2 * (1 + 2 * a**2))
for a in ["0.7", "0.8", "0.85", "0.9", "1.0"]:
    print(f"(c) a={a}: N(E1 - a(E2+E3)) / sum N = {mp.nstr(ratio_a(mp.mpf(a)), 12)}")
grid = [mp.mpf(k) / 100 for k in range(82, 89)]
vals = [ratio_a(a) for a in grid]
i = max(range(len(vals)), key=lambda j: vals[j])
print(f"    best on 0.01-grid: a = {mp.nstr(grid[i], 3)}, ratio = {mp.nstr(vals[i], 12)}")
mp.mp.dps = 50

# ---------- (d) min over +/- of the 1D ratio for opposite exponentials ----------
h_gamma2 = 2 - mp.digamma(2)        # = 1 + Euler gamma
print("(d) N(E+E')/(2N(E)) =", mp.nstr(mp.e**(2 * h_gamma2) / (2 * mp.e**2), 12),
      "; N(E-E')/(2N(E)) = 2")
for d in [2, 3, 4, 10]:
    gm = (2**(d - 2) * (mp.e**(2 * h_gamma2) / (2 * mp.e**2))**2) ** (mp.mpf(1) / d)
    print(f"    d={d}: ratio after flipping two coordinates of Y = {mp.nstr(gm, 10)} (< 2)")
