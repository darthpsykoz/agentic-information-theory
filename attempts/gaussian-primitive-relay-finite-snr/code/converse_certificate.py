"""Certified strict converse below the El Gamal-Gohari-Nair / Wu-Barnes-Ozgur bound for the
Gaussian primitive relay channel, via the 'T-only' contradiction with the two refinements of
attempts/gaussian-primitive-relay-finite-snr/2026-12-13-claude-opus-5-5-mmse-orthogonality.md:

  (R1)  i(X;A,B|J) <= i(X;Z|J) + 1/2 ln(1 + w S12/(1+S12))      [mmse(X|Z) <= 1/(1+S12)]
  (R2)  <X, Dhat - D> = 0  and  <X, B - B*> = 0, so the trial-decoder loss is
        <= sqrt(2 S12 q (1 + sigma^2/w) kappa)                    [instead of (1 + 4 sigma^2/w)]

together with the transport-I-MMSE integral inequality (Claim 2 of 2026-12-12-gemini.md):
   k - d >= int_0^T d^2 e^{-2L} e^{2 kappa}(e^{2 kappa}-1) dt.

Usage:  python3 converse_certificate.py            (runs the table of the attempt file)
Floats are used only to *choose* parameters; every inequality that the proof needs is then
re-checked in rigorous interval arithmetic (ivdec.py, stdlib decimal, 80 digits, outward rounding).
"""
import math, sys
from decimal import Decimal as D
from ivdec import I, ln, exp, sqrt, imin

# ---------------------------------------------------------------- float search
def fparams(S12, S13, S23):
    M = (1 + S13) * (1 + S23) - 1
    a = (M + S12 * S23) / (M * (1 + S23))
    rho = math.sqrt(S12 * S13 / (a * M * M))
    alpha = math.sqrt(S12 * S13) * (M + 1) / (M * (1 + S12))
    e2b = (1 + S13) * (1 + S12 * S23 / M)
    v0 = e2b * (1 - rho ** 2) / (1 + S12)
    return M, a, rho, alpha, v0

def fLplus(t, dmin, kmax):
    cap = math.log1p(t)
    f = lambda L: L * L / t + dmin * math.exp(-L)
    if f(cap) <= kmax:
        return cap
    lo, hi = 0.0, cap
    for _ in range(70):
        mid = (lo + hi) / 2
        if f(mid) <= kmax: lo = mid
        else: hi = mid
    return hi * (1 + 1e-12)

def fbin(S12, S13, tl, th, dmin, kmax, beta0, U0):
    """best (kappa, w, L+) for bin [tl, th] in floats."""
    Lp = fLplus(th, dmin, kmax) if th > 0 else 0.0
    slo = dmin * math.exp(-Lp)
    def kap_of(w):
        lhs = 0.5 * math.log1p(min((slo + w) * S12, S13)) - U0 - 0.5 * math.log1p(w * S12 / (1 + S12))
        g = lhs - beta0
        if g <= 0: return 0.0
        k = 0.0
        for _ in range(8):
            shi = min(1 / (1 + tl), kmax * math.exp(2 * k) / (1 + kmax * tl))
            k_new = g * g / (2 * S12 * (shi + w) * (1 + shi / w))
            k = k_new if _ == 0 else min(k, k_new) if k_new < k else k_new
        # final safe value: bisection
        lo, hi = 0.0, 2 * k + 1e-300
        for _ in range(60):
            m = (lo + hi) / 2
            shi = min(1 / (1 + tl), kmax * math.exp(2 * m) / (1 + kmax * tl))
            if g > math.sqrt(2 * S12 * (shi + w) * (1 + shi / w) * m): lo = m
            else: hi = m
        return lo
    # coarse log-grid over w, then golden refinement around the best grid point
    lw = [math.log(1e-5) + j * (math.log(20.0) - math.log(1e-5)) / 96 for j in range(97)]
    if S13 / S12 - slo > 1e-5:
        lw += [math.log((S13 / S12 - slo) * f) for f in (0.9, 0.95, 0.98, 1.0)]
    lw.sort()
    vals = [kap_of(math.exp(x)) for x in lw]
    j = max(range(len(lw)), key=lambda i: vals[i])
    if vals[j] <= 0:
        return 0.0, 1.0, Lp
    a_, b_ = lw[max(j - 1, 0)], lw[min(j + 1, len(lw) - 1)]
    gr = (math.sqrt(5) - 1) / 2
    c = b_ - gr * (b_ - a_); d = a_ + gr * (b_ - a_)
    fc, fd = kap_of(math.exp(c)), kap_of(math.exp(d))
    for _ in range(40):
        if fc < fd:
            a_, c, fc = c, d, fd; d = a_ + gr * (b_ - a_); fd = kap_of(math.exp(d))
        else:
            b_, d, fd = d, c, fc; c = b_ - gr * (b_ - a_); fc = kap_of(math.exp(c))
    w = math.exp((a_ + b_) / 2)
    return kap_of(w), w, Lp

def fcheck(S12, S13, S23, eps, ts):
    M, a, rho, alpha, v0 = fparams(S12, S13, S23)
    dmin = a * math.exp(-2 * eps)
    kmax = (math.sqrt(a) + v0 / (2 * alpha * rho) * (-math.expm1(-2 * eps))) ** 2
    delta = kmax - dmin
    beta0 = 2 * eps + 0.5 * math.log(kmax / a)
    U0 = 0.5 * math.log((1 + S12) / (a * (1 + S23)))
    tot, plan = 0.0, []
    for tl, th in zip(ts[:-1], ts[1:]):
        k, w, Lp = fbin(S12, S13, tl, th, dmin, kmax, beta0, U0)
        plan.append((k, w, Lp))
        if k > 0:
            tot += (th - tl) * dmin ** 2 * math.exp(-2 * Lp) * math.expm1(2 * k) * math.exp(2 * k)
    return tot > delta, tot, delta, plan

def grid(Tmax, N, power=1.5):
    return [Tmax * (i / N) ** power for i in range(N + 1)]

def search_eps(S12, S13, S23, ts, lo=1e-12, hi=1e-2, iters=36):
    for _ in range(iters):
        mid = math.sqrt(lo * hi)
        if fcheck(S12, S13, S23, mid, ts)[0]: lo = mid
        else: hi = mid
    return lo

# ---------------------------------------------------------------- interval verification
def certify(S12s, S13s, S23s, eps_s, ts_float, plan):
    S12, S13, S23, eps = I(D(S12s)), I(D(S13s)), I(D(S23s)), I(D(eps_s))
    M = (1 + S13) * (1 + S23) - 1
    assert S12.lt(M), "not in the non-DF regime"
    a = (M + S12 * S23) / (M * (1 + S23))
    rho = sqrt(S12 * S13 / (a * M * M))
    alpha = sqrt(S12 * S13) * (M + 1) / (M * (1 + S12))
    assert rho.hi < 1 and rho.lo > 0 and alpha.lo > 0
    e2b = (1 + S13) * (1 + S12 * S23 / M)            # e^{2b}, b = C_EGN in nats
    # completed-square constant of the BWO/EGN bound, computed directly (no identity assumed):
    #   ||Y' - alpha Z||^2 <= v0 - 2 alpha rho (<Z,G> - sqrt(a))
    v0 = (sqrt(S13) - alpha * sqrt(S12)) * (sqrt(S13) - alpha * sqrt(S12)) + alpha * alpha + 1 - 2 * alpha * rho * sqrt(a)
    # b - eps <= r <= 1/2 ln((1+S12)(v0 - 2 alpha rho (sqrt k - sqrt a))/(1 - rho^2))
    gapk = (v0 - e2b * exp(-2 * eps) * (1 - rho * rho) / (1 + S12)) / (2 * alpha * rho)
    gapk = I(gapk.hi)  # upper bound on sqrt(k) - sqrt(a)
    sk = sqrt(a) + gapk
    kmax = I((sk * sk).hi)
    dmin = I((a * exp(-2 * eps)).lo)
    delta = kmax - dmin
    beta0 = 2 * eps + I(D("0.5")) * ln(kmax / a)
    U0 = I(D("0.5")) * ln((1 + S12) / (a * (1 + S23)))
    half = I(D("0.5"))
    total = I(0)
    nbins = 0
    for (tl_f, th_f), (k_f, w_f, Lp_f) in zip(zip(ts_float[:-1], ts_float[1:]), plan):
        if k_f <= 0: continue
        tl, th = I(D(repr(tl_f))), I(D(repr(th_f)))
        kap = I(D(repr(k_f * (1 - 1e-6))))
        w = I(D(repr(w_f)))
        # certified L+ >= L(t) on the bin
        Lcap = ln(1 + th)
        Lp = I(D(repr(Lp_f)))
        if th.lo > 0 and Lp.hi < Lcap.lo:
            f = Lp * Lp / th + dmin * exp(-Lp)
            if not f.gt(kmax):
                Lp = I(Lcap.hi)
        else:
            Lp = I(Lcap.hi)
        slo = dmin * exp(-Lp)
        shi = imin(1 / (1 + tl), kmax * exp(2 * kap) / (1 + kmax * tl))
        shi = I(shi.hi)
        qlo, qhi = slo + w, shi + w
        lhs = half * ln(1 + imin(qlo * S12, S13)) - U0 - half * ln(1 + w * S12 / (1 + S12))
        rhs = beta0 + sqrt(2 * S12 * qhi * (1 + shi / w) * kap)
        if not lhs.gt(rhs):
            continue  # bin contributes nothing (safe)
        u = exp(2 * kap)
        total = total + (th - tl) * dmin * dmin * exp(-2 * Lp) * u * (u - 1)
        nbins += 1
    ok = total.gt(delta)
    return ok, total, delta, nbins

def run(pt, Tmax, N, power=1.5, shrink=0.99):
    S12, S13, S23 = (float(x) for x in pt)
    ts = grid(Tmax, N, power)
    e = search_eps(S12, S13, S23, ts) * shrink
    e_s = f"{float(f'{e:.3g}') if float(f'{e:.3g}') <= e else e * 0.995:.3g}"
    ok_f, tot, delta, plan = fcheck(S12, S13, S23, float(e_s), ts)
    ok, T_iv, d_iv, nb = certify(*pt, e_s, ts, plan)
    bits = float(e_s) / math.log(2)
    print(f"S=({pt[0]},{pt[1]},{pt[2]}) eps={e_s} nats = {bits:.3e} bits | float ok={ok_f} | "
          f"INTERVAL {'CERTIFIED' if ok else 'FAILED'}: sum>={T_iv.lo:.6e} vs delta<={d_iv.hi:.6e} ({nb} bins)")
    sys.stdout.flush()
    return ok, e_s

if __name__ == "__main__":
    table = [
        (("1", "1", "1"), 1.5, 300),
        (("0.5", "0.5", "0.5"), 1.5, 300),
        (("2", "2", "2"), 1.5, 300),
        (("3", "3", "3"), 2.0, 300),
        (("10", "10", "10"), 4.0, 300),
        (("1", "1", "5"), 4.0, 300),
        (("1", "2", "1"), 1.5, 300),
        (("2", "1", "1"), 2.0, 300),
        (("1", "0.5", "1"), 2.0, 300),
    ]
    sel = sys.argv[1:]  # optional indices
    for idx, (pt, T, N) in enumerate(table):
        if sel and str(idx) not in sel: continue
        run(pt, T, N)
