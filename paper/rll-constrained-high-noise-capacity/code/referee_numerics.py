#!/usr/bin/env python3
"""Pass-2 referee spot checks of the NON-certified numerical illustrations
(Sec. VII-C first-order BEC values; Remark 3 memory-budget thresholds).
Floating point (mpmath 50 digits / numpy); written independently of
numerics_illustrations.py.  Not used in any proof.
"""
import math
import mpmath as mp
from scipy.optimize import minimize_scalar

mp.mp.dps = 30
LN2 = math.log(2)


def D(u):
    u = abs(u)
    if u == 1:
        return LN2
    return 0.5 * ((1 + u) * math.log1p(u) + (1 - u) * math.log1p(-u))


# ---- Sec. VII-C: first-order BEC, exact series --------------------------------
def loss_first_order(q, t):
    """Delta = t D(d) + t^2 sum_k (1-t)^{k-1} I(X_0;X_k), first-order chain
    P(0|0)=q, P(0|1)=1."""
    pi0 = 1 / (2 - q)
    pi = (pi0, 1 - pi0)
    d = pi0 - pi[1]
    lam = -(1 - q)
    tot = 0.0
    lk = 1.0
    w = 1.0
    k = 0
    while True:
        k += 1
        lk *= lam
        Ik = 0.0
        for x in (0, 1):
            for y in (0, 1):
                rel = lk * ((1.0 if x == y else 0.0) - pi[y]) / pi[y]
                Pxy = pi[x] * pi[y] * (1 + rel)
                if Pxy > 0:
                    Ik += Pxy * math.log1p(rel)
        tot += w * Ik
        w *= (1 - t)
        if abs(lk) < 1e-12 and Ik < 1e-30:
            break
    return t * D(d) + t * t * tot


print("Sec. VII-C first-order BEC: t, min_q (C0-C1)/t^{5/3}, s*d at optimum")
for e in range(3, 9):
    t = 10.0 ** (-e)
    s = t ** (-1 / 3)
    res = minimize_scalar(lambda a: loss_first_order(2 * a / s, t) / t ** (5 / 3),
                          bounds=(0.05, 3.0), method="bounded",
                          options=dict(xatol=1e-7))
    q = 2 * res.x / s
    d = q / (2 - q)
    print(f"  t=1e-{e}: {res.fun:.5f}  s*d={s*d:.4f}")
print("  paper: 0.37594 0.39138 0.39912 0.40289 0.40468 0.40553; c_s=0.406270")


# ---- Remark 3: memory budgets ------------------------------------------------
def JN(N, ch):
    dl = 1 / (2 * N + 1)
    if ch == "BSC":
        c = 1 - dl
        return 0.5 * (1 - c + c * c / 3) + dl * dl / 10
    f = lambda x: (1 - x + dl * x) if x <= 1 else (2 - x) ** 2 * dl
    return float(mp.quad(lambda x: D(float(f(float(x)))), [0, 1, 2]))


Jc = {"BEC": LN2 - 0.5, "BSC": 1 / 6}
Jsc = {"BEC": LN2 - math.pi ** 2 / 24, "BSC": 0.25}
JNcache = {}


def best(b, ch, Nmax=200):
    out = (1e9, None, None)
    for N in range(1, Nmax):
        if (N, ch) not in JNcache:
            JNcache[(N, ch)] = JN(N, ch)
        A = (N + 7) / (2 * N + 1)
        J = JNcache[(N, ch)]
        lam_free = (A * A / J) ** (1 / 3)
        lam = min(lam_free, b / (N + 1))
        val = A * A / (2 * lam * lam) + lam * J
        if val < out[0]:
            out = (val, N, lam)
    return out


for ch in ("BEC", "BSC"):
    a = (Jc[ch] / 2) ** (1 / 3)
    cst = 1.5 * a * a
    cs = 1.5 * (Jsc[ch] / 2) ** (2 / 3)
    lo, hi = 10.0, 40.0
    for _ in range(50):
        mid = (lo + hi) / 2
        if best(mid, ch)[0] < cs:
            hi = mid
        else:
            lo = mid
    v34 = best(34, ch)
    print(f"Remark 3 {ch}: threshold b = {hi:.3f}; b=34 best {v34[0]:.4f} at N={v34[1]};"
          f" b(kappa-c*) at b=100,400,1600: "
          + ", ".join(f"{b*(best(b, ch, 2000 if b > 500 else 400)[0]-cst):.3f}" for b in (100, 400, 1600)))
