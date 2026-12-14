#!/usr/bin/env python3
"""Second referee (2026-12-14): independent checks of the finite identities and
elementary inequalities on which the Dec 3 / Dec 5 / Dec 2(open-codes) chain rests.

Run with a Python that has mpmath + numpy (e.g. the scratch venv):
    python referee2_identities.py

Every check prints PASS/FAIL. The checks are high-precision numerical tests of
*identities* (which are proved analytically in the referee report); they are
not interval certificates.  Nothing here reuses the authors' scripts.

  A. Dec 3 Claim 1 divergence identity  sum_s W_p ln(W_p/v_s) = -R_n(p)
     at irrational p (the authors' check only compares polynomial parts at
     dyadic p).
  B. Levy-Khintchine representation  K(x) = x H_x
        = int_0^inf (e^{-xt}-1+xt) e^t/(e^t-1)^2 dt   (non-integer x too),
     and K(s) - 1 = h_s, so E X^s = e^{h_s} for the Dec 3 variable X.
  C. Dec 5 variational identity  F_n(t pi) = Z_n + t(ln t - 1 - I(pi))
     for random priors pi and scalars t.
  D. Z_n = sqrt(n pi/(2e)) + 2 sum_s (d_s - beta u_s) + O(n^{-1/2}):
     sqrt(n) * remainder stays bounded for n up to 10^5.
  E. Elementary inequalities used in Dec 5 / Dec 2:
     E(sqrt S - sqrt x)^2 <= 1 (binomial and Poisson),
     Chernoff W_{n,x/n}(s) <= e^{-x/8} for x >= 2(s+1),
     k_s(x) <= C (s+1)^{-1/2} exp(-(sqrt x - sqrt s)^2)  (C reported),
     R_n^L(x/n) <= e^{-x},  0 <= x E_1(x) < e^{-x}.
"""
import math
import random

import mpmath as mp
import numpy as np

mp.mp.dps = 50
OK = True


def report(name, cond, extra=""):
    global OK
    OK &= bool(cond)
    print(f"[{'PASS' if cond else 'FAIL'}] {name} {extra}")


def hvec(n):
    """h_s = s H_{s-1}, s=0..n (mpmath)."""
    H = [mp.mpf(0)]
    for j in range(1, n + 1):
        H.append(H[-1] + mp.mpf(1) / j)
    return [mp.mpf(0)] + [s * H[s - 1] for s in range(1, n + 1)]


def vvec(n):
    h = hvec(n)
    return [mp.binomial(n, s) * mp.e ** (h[s] + h[n - s] - h[n]) for s in range(n + 1)]


def RL(n, p):
    if p == 0:
        return mp.mpf(0)
    return n * p * mp.quad(lambda u: (1 - u) ** (n - 1) / u, [p, 1])


def W(n, p, s):
    return mp.binomial(n, s) * p ** s * (1 - p) ** (n - s)


# ---------------- A ----------------
worst = mp.mpf(0)
for n in (1, 2, 5, 17, 40):
    v = vvec(n)
    for p in (1 / mp.pi, mp.e ** -3, mp.mpf('0.9'), mp.sqrt(2) - 1, mp.mpf(1) / (7 * n)):
        lhs = mp.fsum(W(n, p, s) * mp.log(W(n, p, s) / v[s]) for s in range(n + 1))
        rhs = -(RL(n, p) + RL(n, 1 - p))
        worst = max(worst, abs(lhs - rhs))
report("A  Dec3 divergence identity at irrational p (n<=40)", worst < mp.mpf(10) ** -35, f"max err={mp.nstr(worst, 3)}")
# bound R_n <= (1-p)^n + p^n
okR = all(RL(n, p) + RL(n, 1 - p) <= (1 - p) ** n + p ** n
          for n in (1, 3, 10, 50) for p in (mp.mpf(k) / 37 for k in range(1, 37)))
report("A' R_n(p) <= p^n + (1-p)^n on a grid", okR)

# ---------------- B ----------------
def K_int(x):
    # expm1 avoids cancellation near t=0; tail beyond 400 is < 1e-150
    f = lambda t: (mp.expm1(-x * t) + x * t) * mp.e ** t / mp.expm1(t) ** 2
    return mp.quad(f, [0, mp.mpf('0.01'), mp.mpf('0.1'), 1, 5, 20, 60, 200, 400])


worst = mp.mpf(0)
for x in (mp.mpf('0.37'), mp.mpf('2.5'), mp.mpf(7), mp.pi, mp.mpf(13)):
    worst = max(worst, abs(K_int(x) - x * (mp.digamma(x + 1) + mp.euler)))
report("B  K(x)=x H_x via Levy integral (non-integer x)", worst < mp.mpf(10) ** -30, f"max err={mp.nstr(worst, 3)}")
h = hvec(30)
worst = max(abs(s * (mp.digamma(s + 1) + mp.euler) - 1 - h[s]) for s in range(1, 31))
report("B' K(s)-1 = h_s for s=1..30 (so E X^s = e^{h_s})", worst < mp.mpf(10) ** -40)
# tilt construction: output of the law of X1/(X1+X2) tilted by (X1+X2)^n is
# C(n,s) E X1^s E X2^{n-s} / norm  -- binomial theorem; check v normalisation
n = 12
v = vvec(n)
num = [mp.binomial(n, s) * mp.e ** (h[s] + h[n - s]) for s in range(n + 1)]
ratio = [num[s] / v[s] for s in range(n + 1)]
report("B'' tilted output proportional to v_{n,s}", (max(ratio) - min(ratio)) / max(ratio) < mp.mpf(10) ** -40)

# ---------------- C ----------------
random.seed(1)
worst = mp.mpf(0)
for n in (3, 9, 25):
    v = vvec(n)
    Z = mp.fsum(v)
    for trial in range(4):
        k = random.randint(1, 6)
        ps = [mp.mpf(random.random()) for _ in range(k)]
        ws = [mp.mpf(random.random()) for _ in range(k)]
        sw = mp.fsum(ws)
        ws = [w / sw for w in ws]
        Q = [mp.fsum(ws[i] * W(n, ps[i], s) for i in range(k)) for s in range(n + 1)]
        I = mp.fsum(ws[i] * mp.fsum(W(n, ps[i], s) * mp.log(W(n, ps[i], s) / Q[s])
                                    for s in range(n + 1)) for i in range(k))
        Rbar = mp.fsum(ws[i] * (RL(n, ps[i]) + RL(n, 1 - ps[i])) for i in range(k))
        t = mp.mpf(random.random() * 5)
        Hsum = mp.fsum(t * Q[s] * mp.log(t * Q[s] / v[s]) - t * Q[s] + v[s] for s in range(n + 1))
        Fn = Hsum + t * Rbar
        worst = max(worst, abs(Fn - (Z + t * (mp.log(t) - 1 - I))))
report("C  F_n(t pi) = Z_n + t(ln t - 1 - I(pi))", worst < mp.mpf(10) ** -30, f"max err={mp.nstr(worst, 3)}")

# ---------------- D ----------------
mp.mp.dps = 30
beta = 1 / mp.sqrt(2 * mp.e)
g = mp.euler


def logd(s, Hs1):  # ln d_s with H_{s-1} given
    return s * Hs1 - (1 + g) * s - mp.loggamma(s + 1)


# sum_s e_s with e_s = d_s - beta u_s; tail via e_s ~ -(c/24) s^{-3/2}, c=(2 pi e)^{-1/2}
S = 200000
Hs1 = mp.mpf(0)
logu = mp.mpf(0)
tot = mp.mpf(0)
for s in range(0, S + 1):
    if s >= 1:
        logu += mp.log(mp.mpf(2 * s - 1) / (2 * s))
    ds = mp.e ** logd(s, Hs1) if s > 0 else mp.mpf(1)
    tot += ds - beta * mp.e ** logu
    Hs1 += mp.mpf(1) / s if s > 0 else 0
c = 1 / mp.sqrt(2 * mp.pi * mp.e)
tail = -(c / 24) * (mp.zeta(1.5, S + 1))
sum_e = tot + tail
report("D0 sum_s(d_s - beta u_s) (float, tail-corrected)", abs(sum_e - mp.mpf('0.5476103856')) < 2e-9,
       f"= {mp.nstr(sum_e, 12)} (referee-1 enclosure [0.5476103848, 0.5476103864])")


def logZ(n):
    H = [mp.mpf(0)]
    for j in range(1, n + 1):
        H.append(H[-1] + mp.mpf(1) / j)
    hh = [mp.mpf(0)] + [s * H[s - 1] for s in range(1, n + 1)]
    lg = [mp.loggamma(s + 1) for s in range(n + 1)]
    terms = [lg[n] - lg[s] - lg[n - s] + hh[s] + hh[n - s] - hh[n] for s in range(n + 1)]
    m = max(terms)
    return m + mp.log(mp.fsum(mp.e ** (t - m) for t in terms))


vals = []
for n in (10, 100, 1000, 10000, 100000):
    Z = mp.e ** logZ(n)
    rem = Z - mp.sqrt(n * mp.pi / (2 * mp.e)) - 2 * sum_e
    vals.append((n, rem * mp.sqrt(n)))
    print(f"     n={n:6d}  Z_n={mp.nstr(Z, 15)}  sqrt(n)*remainder={mp.nstr(rem * mp.sqrt(n), 8)}")
report("D  sqrt(n)*(Z_n - sqrt(n pi/2e) - 2 sum e) bounded", all(abs(r) < 1 for _, r in vals))

# ---------------- E ----------------
from math import comb, exp, lgamma, log, sqrt
worst_bin = 0.0
worst_ch = -1.0
for n in (5, 20, 100, 400):
    for x in np.linspace(0.0, n, 401):
        p = x / n
        pm = [comb(n, s) * p ** s * (1 - p) ** (n - s) for s in range(n + 1)]
        e2 = sum(pm[s] * (sqrt(s) - sqrt(x)) ** 2 for s in range(n + 1))
        worst_bin = max(worst_bin, e2)
        for s in range(n + 1):
            if x >= 2 * (s + 1):
                worst_ch = max(worst_ch, pm[s] - exp(-x / 8))
report("E1 E(sqrt S - sqrt x)^2 <= 1 (binomial grid)", worst_bin <= 1 + 1e-12, f"max={worst_bin:.6f}")
report("E2 Chernoff W_{n,x/n}(s) <= e^{-x/8}, x>=2(s+1)", worst_ch <= 1e-15, f"max excess={worst_ch:.2e}")
Cmax = 0.0
for s in range(0, 400):
    for x in np.linspace(1e-9, 4 * s + 40, 800):
        ks = exp(-x + s * log(x) - lgamma(s + 1))
        Cmax = max(Cmax, ks * sqrt(s + 1) / exp(-(sqrt(x) - sqrt(s)) ** 2))
report("E3 k_s(x) <= C (s+1)^{-1/2} e^{-(sqrt x - sqrt s)^2}", Cmax <= 1.0 + 1e-12, f"C ~ {Cmax:.4f}")
okr = True
for x in [mp.mpf(k) / 10 for k in range(1, 400)]:
    r = x * mp.e1(x)
    okr &= (0 < r < mp.e ** -x)
report("E4 0 < x E_1(x) < e^{-x} on (0,40]", okr)
okRL = True
for n in (2, 10, 60):
    for x in (mp.mpf(k) / 7 for k in range(1, 7 * n)):
        okRL &= RL(n, x / n) <= mp.e ** -x
report("E5 R_n^L(x/n) <= e^{-x}", okRL)

print("ALL CHECKS PASSED" if OK else "SOME CHECK FAILED")
