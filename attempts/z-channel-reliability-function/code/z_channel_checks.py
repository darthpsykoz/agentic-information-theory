"""Reproducible checks for
attempts/z-channel-reliability-function/2026-12-12-claude-opus-5-5-shadow-composition-ceiling.md

Run:  python3 z_channel_checks.py            (numpy + scipy; about one to two minutes)

Sections
  A  brute-force check of the shadow identity (Claim 1) and the pair inequality
  B  formula checks: R_cr = t, uniform input optimal for E_0(1,.) and E_x(rho,.),
     closed form of E_ex, E_r = a - R on [0, t]                     (floating point)
  C  ceiling z*: root of R_1(z) = t(z); sign certified with 60-digit
     correctly rounded Decimal arithmetic at bracketing points       (Claim 4)
  D  threshold of the prior attempt's Claim-4 method, lambda = 9/5 and optimized
  E  upper-bound table: SGB straight line, McEliece-Omura-type line, E_ex
  F  composition localization (Claim 3): omega-interval and rate R_pi(p) below
     which the capacity-achieving composition is provably suboptimal
Bits throughout; ln is natural log.
"""
import itertools, math, random
from decimal import Decimal, getcontext
import numpy as np
from scipy.optimize import brentq, minimize_scalar


def h(x):
    x = np.clip(x, 1e-300, 1 - 1e-16)
    return -(x * np.log2(x) + (1 - x) * np.log2(1 - x))


def params(z):
    q = z / (1 + z); a = 1 - np.log2(1 + z); b = -np.log2(z)
    S = 1 - h(q); t = 1 - (1 + z) * h(q) / 2; R1 = h(0.5 - np.sqrt(q * (1 - q)))
    return q, a, b, S, t, R1


def E0(rho, Q1, p):
    s = 1 / (1 + rho); Q0 = 1 - Q1
    return -np.log2((Q0 + Q1 * p ** s) ** (1 + rho) + Q1 ** (1 + rho) * (1 - p))


def Ex(rho, Q1, z):
    Q0 = 1 - Q1
    return -rho * np.log2(Q0 * Q0 + Q1 * Q1 + 2 * Q0 * Q1 * z ** (1 / rho))


def hinv(y):
    if y <= 0: return 0.0
    if y >= 1: return 0.5
    return brentq(lambda x: h(x) - y, 1e-300, 0.5)


def dLP1(R):
    if R <= 0: return 0.5
    if R >= 1: return 0.0
    return brentq(lambda d: h(0.5 - np.sqrt(d * (1 - d))) - R, 1e-15, 0.5 - 1e-15)


# ---------------------------------------------------------------- A
def sectionA(trials=30, seed=1):
    rnd = random.Random(seed); worst = 0.0
    for _ in range(trials):
        n = rnd.randint(4, 9); w = rnd.randint(1, n - 1); p = rnd.uniform(0.05, 0.95)
        allw = list(itertools.combinations(range(n), w))
        M = rnd.randint(2, min(len(allw), 12))
        C = [frozenset(c) for c in rnd.sample(allw, M)]
        err = 0.0; Pe = []
        for x in C:  # exact ML error, ties broken to lowest index
            e = 0.0
            for k in range(w + 1):
                for y in itertools.combinations(sorted(x), k):
                    y = frozenset(y); pr = p ** (w - k) * (1 - p) ** k
                    dec = min(i for i, c in enumerate(C) if y <= c)
                    if C[dec] != x: e += pr
            Pe.append(e); err += e / M
        sh = 0.0
        for k in range(w + 1):
            shadow = set()
            for x in C:
                for y in itertools.combinations(sorted(x), k): shadow.add(frozenset(y))
            sh += p ** (w - k) * (1 - p) ** k * (M * math.comb(w, k) - len(shadow))
        worst = max(worst, abs(sh / M - err))
        for i in range(M):
            for j in range(i + 1, M):
                d = len(C[i] ^ C[j])
                assert Pe[i] + Pe[j] >= p ** (d / 2) - 1e-12
    print(f"A: shadow identity max |difference| over {trials} random codes = {worst:.2e}; pair inequality held")


# ---------------------------------------------------------------- B
def sectionB():
    Qg = np.linspace(0.001, 0.999, 999)
    for z in [0.05, 0.1, 0.3, 0.5, 0.7, 0.9, 0.97]:
        p = z * z; q, a, b, S, t, R1 = params(z)
        eps = 1e-6; Rcr = (E0(1 + eps, 0.5, p) - E0(1 - eps, 0.5, p)) / (2 * eps)
        argE0 = Qg[np.argmax(E0(1.0, Qg, p))]
        argEx = [round(float(Qg[np.argmax(Ex(r, Qg, z))]), 3) for r in (1.0, 2.0, 10.0)]
        dev_ex = 0.0
        for R in np.linspace(0.001, S, 6):
            rr = np.linspace(1, 400, 40000)
            num = np.max(Ex(rr, 0.5, z) - rr * R)
            dev_ex = max(dev_ex, abs(num - b * hinv(1 - R)))
        dev_r = -1.0
        for R in np.linspace(0, t, 9):
            best = max(np.max(E0(r, Qg[::10], p) - r * R) for r in np.linspace(0, 1, 201))
            dev_r = max(dev_r, best - (a - R))
        print(f"B: z={z}: |Rcr-t|={abs(Rcr-t):.1e} argmax_Q E0(1)={argE0:.3f} argmax_Q Ex(rho=1,2,10)={argEx} "
              f"|Eex-b*hinv(1-R)| on [0,S]={dev_ex:.1e} max(Er-(a-R)) on [0,t]={dev_r:.1e}")


# ---------------------------------------------------------------- C
getcontext().prec = 60


def Dh(x):
    return -(x * x.ln() + (1 - x) * (1 - x).ln()) / Decimal(2).ln()


def D_R1_minus_t(z):
    z = Decimal(z); q = z / (1 + z)
    R1 = Dh(Decimal('0.5') - (q * (1 - q)).sqrt())
    t = 1 - (1 + z) * Dh(q) / 2
    return R1 - t


def sectionC():
    f = lambda z: params(z)[5] - params(z)[4]
    zs = np.linspace(1e-3, 0.999, 20000); vals = np.array([f(z) for z in zs])
    changes = int(np.sum(np.sign(vals[1:]) != np.sign(vals[:-1])))
    zstar = brentq(f, 0.05, 0.1)
    lo, hi = D_R1_minus_t('0.0747'), D_R1_minus_t('0.0748')
    print(f"C: sign changes of R1-t on grid of (0.001,0.999): {changes}; z* = {zstar:.6f}, p* = {zstar**2:.6f}")
    print(f"C: Decimal(60): R1-t at z=0.0747: {lo:.3e}; at z=0.0748: {hi:.3e}")
    assert lo > 0 > hi


# ---------------------------------------------------------------- D
def cfun(lam, T):
    I = math.exp(-lam) if abs(lam - T) < 1e-12 else (math.exp(-T) - math.exp(-lam)) / (lam - T)
    return (lam - 1 - math.log(lam)) * I


def gain(s, T, lam):
    A = 1 - math.exp(-lam); c = cfun(lam, T)
    return 2 * s * math.sqrt(A * c) - c * (1 - s)


def best_gain(s, T):
    return -minimize_scalar(lambda l: -gain(s, T, l), bounds=(1.0001, 20), method='bounded').fun


def margin(z, opt):
    q, a, b, S, t, R1 = params(z); T = -2 * math.log(z); target = (a - R1) / (2 * b)
    worst = -1
    for s in np.linspace(1e-4, q / 2, 200):
        g = best_gain(s, T) if opt else gain(s, T, 1.8)
        worst = max(worst, s - max(g, 0))
    return target - worst


def sectionD():
    for opt in (False, True):
        zt = brentq(lambda z: margin(z, opt), 0.5, 0.75)
        print(f"D: prior Claim-4 test holds for z > {zt:.4f} (p > {zt*zt:.4f}); lambda {'optimized' if opt else '= 9/5'}")
    for z in (0.1, 0.3, 0.5, 0.6, 0.65, 0.7):
        q, a, b, S, t, R1 = params(z); T = -2 * math.log(z); s = q / 2
        print(f"D: z={z}: required gain (R1-S)/(2b) = {(R1-S)/(2*b):.4f}; Claim-2 gain at s=q/2 (opt lambda) = {best_gain(s, T):.4f}")


# ---------------------------------------------------------------- E
def sectionE():
    Q1s = np.linspace(0.001, 0.999, 500)
    rhos = np.concatenate([np.linspace(0, 5, 501), np.linspace(5.1, 200, 400)])
    Esp = lambda R, p: max(np.max(E0(r, Q1s, p) - r * R) for r in rhos)
    for p in (0.01, 0.1, 0.25, 0.5):
        z = math.sqrt(p); q, a, b, S, t, R1 = params(z)
        Rbs = np.linspace(t * 0.5, min(0.999, t * 1.6), 60); Es = {r: Esp(r, p) for r in Rbs}
        print(f"E: p={p}: b/2={b/2:.4f} S={S:.4f} t=Rcr={t:.4f} R1={R1:.4f}")
        for R in np.linspace(0, t, 5)[1:]:
            eex = b * hinv(1 - R) if R <= S else a - R
            sgb = min(((rb - R) * b / 2 + R * Es[rb]) / rb for rb in Rbs if rb >= R)
            mo = b * dLP1(R)
            for Ra in np.linspace(0, R, 40):
                for rb in Rbs:
                    if rb > R:
                        lam = (rb - R) / (rb - Ra); mo = min(mo, lam * b * dLP1(Ra) + (1 - lam) * Es[rb])
            print(f"     R={R:.4f}: E_ex={eex:.4f} SGB={sgb:.4f} MO-line={mo:.4f} gap={mo-eex:.4f}")


# ---------------------------------------------------------------- F
def capacity_input(p):
    I = lambda x: h(x * (1 - p)) - x * h(p)
    return minimize_scalar(lambda x: -I(x), bounds=(0.01, 0.99), method='bounded').x


def sectionF():
    for p in (0.01, 0.1, 0.25, 0.5, 0.8):
        z = math.sqrt(p); q, a, b, S, t, R1 = params(z)
        Elb = lambda R: (b * hinv(1 - R) if R <= S else a - R)
        pi = capacity_input(p)
        g = lambda R: 2 * b * pi * (1 - pi) - Elb(R)
        if g(1e-9) >= 0: Rpi = 0.0
        elif g(t) <= 0: Rpi = t
        else: Rpi = brentq(g, 1e-9, t)
        rows = []
        for R in (0.01, S, t):
            m = Elb(R) / (2 * b); half = 0.5 * math.sqrt(max(0.0, 1 - 4 * m))
            rows.append(f"R={R:.4f}: |w-1/2|<={half:.4f}")
        print(f"F: p={p}: P*(1)={pi:.4f}; capacity composition provably suboptimal for R < {Rpi:.2e} (Rcr={t:.4f}); " + "; ".join(rows))


if __name__ == "__main__":
    sectionA(); sectionB(); sectionC(); sectionD(); sectionE(); sectionF()
