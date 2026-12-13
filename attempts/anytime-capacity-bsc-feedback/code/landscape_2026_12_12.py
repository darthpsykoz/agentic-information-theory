"""Rate-reliability landscape for anytime coding over BSC(q) with feedback.

Pure Python 3 standard library; deterministic (no randomness).
Usage: python3 landscape_2026_12_12.py

Curves (all exponents base 2, rates in bits/use):
  conv(R)   = min(F3, E_focus(R))       converse (codex Claim 2 + Sahai 2008 Thm 3.2)
  bzh(R)    = Berlekamp-Zigangirov-Haroutunian straight-line bound on E_f(R)
  codex(R)  = sup_{rho>0,s} E(rho,s) - rho R   (codex Claim 1; rho<1 via gemini Claim 1a)
  wc(R)     = sup{theta : R < R_WC(theta)}     (gemini Claim 2 stack code)
  sahai(R)  = Sahai 2008 Thm 3.5 (time-shared punctuation), parametric
"""
import math


def setup(q):
    p = 1 - q
    g = {'q': q, 'p': p}
    g['ell'] = math.log2(p / q)
    g['L'] = math.log(p / q)
    g['C'] = 1 + p * math.log2(p) + q * math.log2(q)
    g['C1'] = (p - q) * g['ell']
    # E0(rho) = C rho - V rho^2 / 2 + O(rho^3) in bits; V = pq ell^2 ln 2
    g['V'] = p * q * g['ell'] ** 2 * math.log(2)
    g['D'] = -math.log2(2 * math.sqrt(p * q))
    g['F3'] = -math.log2(p ** (2 / 3) * q ** (1 / 3) + p ** (1 / 3) * q ** (2 / 3))
    return g


def E0(g, r):
    p, q = g['p'], g['q']
    return r - (1 + r) * math.log2(p ** (1 / (1 + r)) + q ** (1 / (1 + r)))


def bisect(f, lo, hi, it=200):
    flo = f(lo)
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        fm = f(mid)
        if (fm > 0) == (flo > 0):
            lo, flo = mid, fm
        else:
            hi = mid
    return 0.5 * (lo + hi)


def A(g, s):
    p, q = g['p'], g['q']
    return p ** (1 - s) * q ** s + q ** (1 - s) * p ** s


def logB(g, rho, s):
    p, q = g['p'], g['q']
    eta = s / rho
    # stable form of rho*log2((p^eta+q^eta)/2) = s*log2 p + rho*log2((1+(q/p)^eta)/2)
    return (math.log2(p ** (1 - s) + q ** (1 - s)) + s * math.log2(p)
            + rho * math.log2((1 + (q / p) ** eta) / 2))


def Erhos(g, rho, s):
    return -max(math.log2(A(g, s)), logB(g, rho, s))


def lam2(g, th):
    """Root in (0,1/2) of A(lam) = 2^-th (A is decreasing on [0,1/2])."""
    return bisect(lambda l: math.log2(A(g, l)) + th, 0.0, 0.5)


def min_rho(g, s, th):
    """Smallest rho with E(rho,s) > th (B is decreasing in rho); None if impossible."""
    if -math.log2(A(g, s)) <= th:
        return None
    f = lambda r: -logB(g, r, s) - th
    lo, hi = 1e-9, 1.0
    while f(hi) <= 0:
        hi *= 2
        if hi > 1e9:
            return None
    if f(lo) > 0:
        return lo
    return bisect(f, lo, hi, 120)


def _rwc_at(g, th, lam, s):
    r = min_rho(g, s, th)
    if r is None:
        return 0.0
    r = max(r, s)  # constraint s <= rho; denominator is increasing in rho
    den = r * (1 - lam + lam * lam / s) - lam * lam
    return (1 - 2 * lam) * th / den


def RWC(g, th, ns=400, refine=6):
    """Gemini's R_WC(theta): sup over s of the formula at the minimal feasible rho.

    Coarse s-grid on (0,1), then `refine` rounds of zooming a 41-point grid around the
    incumbent; the feasible s-window shrinks like (F3-theta) near theta = F3, so the
    coarse grid alone can miss it -- we therefore also seed the zoom at s = 2/3+.
    """
    lam = lam2(g, th)
    cands = [i / ns for i in range(1, ns)]
    best_s, best = None, 0.0
    for s in cands:
        v = _rwc_at(g, th, lam, s)
        if v > best:
            best, best_s = v, s
    if best_s is None:
        # seed near 2/3 (zero-rate regime): scan a fine window just above 2/3
        for i in range(1, 2001):
            s = 2 / 3 + i * 5e-3 * (g['F3'] - th)  # window (2/3, 2/3 + 10 (F3-theta)]
            v = _rwc_at(g, th, lam, s)
            if v > best:
                best, best_s = v, s
    if best_s is None:
        return 0.0
    h = 1.0 / ns
    for _ in range(refine):
        for i in range(-20, 21):
            s = best_s + i * h / 20
            if 0 < s < 1:
                v = _rwc_at(g, th, lam, s)
                if v > best:
                    best, best_s = v, s
        h /= 10
    return best


def invert_dec(fun, R, lo, hi, it=60):
    """sup{th in (lo,hi): fun(th) > R} for fun decreasing."""
    if fun(lo) <= R:
        return lo
    for _ in range(it):
        mid = 0.5 * (lo + hi)
        if fun(mid) > R:
            lo = mid
        else:
            hi = mid
    return lo


def focus(g, R):
    eta = bisect(lambda e: E0(g, e) / e - R, 1e-9, 1e4)
    return E0(g, eta)


def conv(g, R):
    return min(g['F3'], focus(g, R))


def dE0(g, r, h=1e-7):
    return (E0(g, r + h) - E0(g, r - h)) / (2 * h)


def Esp(g, R):
    if R >= g['C']:
        return 0.0
    r = bisect(lambda r: dE0(g, r) - R, 1e-6, 1e4)
    return E0(g, r) - r * R


def bzh_params(g):
    rs = bisect(lambda r: E0(g, r) - g['F3'], 1e-9, 1e4)
    return rs, dE0(g, rs), g['F3'] / rs


def bzh(g, R):
    rs, Rtan, _ = bzh_params(g)
    return g['F3'] - rs * R if R <= Rtan else Esp(g, R)


def codex(g, R, ns=200):
    best = 0.0
    for i in range(1, ns):
        s = i / ns
        for j in range(-40, 81):
            rho = 2 ** (j / 8)
            best = max(best, Erhos(g, rho, s) - rho * R)
    return best


def sahai35(g, R):
    E01 = E0(g, 1)
    Ep = lambda r: 1 / (1 / E0(g, r) + 1 / E01)
    r = bisect(lambda r: Ep(r) / r - R, 1e-9, 1e4)
    return Ep(r)


if __name__ == '__main__':
    for q in (0.05, 0.1, 0.2):
        g = setup(q)
        rs, Rtan, R0 = bzh_params(g)
        print(f"q={q}: C={g['C']:.5f} F3={g['F3']:.5f} D={g['D']:.5f} E0(1)={E0(g, 1):.5f} "
              f"C1={g['C1']:.5f} rho*={rs:.5f} R0={R0:.5f} Rtan={Rtan:.5f}")
        k4 = 5 * g['L'] ** 2 / (54 * g['F3'] * math.log(2))
        th = g['F3'] - 1e-3
        slope_num = (g['F3'] - th) / RWC(g, th, ns=2000)
        print(f"  zero-rate deficit slope: claim4 const={k4:.5f}, numeric(family sup)={slope_num:.5f}, rho*={rs:.5f}")
        th = 1e-4
        s_num = th / (g['C'] - RWC(g, th, ns=2000))
        s_claim = 1 / (g['V'] / (2 * g['C']) + g['C'] / g['C1'])
        s_conv = 2 * g['C'] / g['V']
        s_sahai = 1 / (g['V'] / (2 * g['C']) + g['C'] / E0(g, 1))
        print(f"  near-C slope: numeric={s_num:.5f} claim3={s_claim:.5f} sahai3.5={s_sahai:.5f} focus(conv)={s_conv:.5f}")
        print("   R/C    conv     bzh      wc      codex   sahai35  wc/conv")
        thmax = g['F3'] - 1e-9
        for frac in (0.001, 0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7, 0.8, 0.9, 0.95, 0.99):
            R = frac * g['C']
            wc = invert_dec(lambda t: RWC(g, t, ns=300), R, 1e-6, thmax, it=40)
            cv = conv(g, R)
            print(f"  {frac:5.3f} {cv:7.5f} {bzh(g, R):7.5f} {wc:7.5f} {codex(g, R):7.5f} "
                  f"{sahai35(g, R):7.5f} {wc / cv:6.3f}")
