"""Numerical checks for
attempts/noisy-group-testing-threshold/2026-12-12-claude-opus-5-5-general-noise.md

Channel p = (p01, p11): a test with no infected item reads positive w.p. p01,
a test with >= 1 infected item reads positive w.p. p11; 0 < p01 < p11 < 1.
Natural logs throughout; x = d = normalized pool size (pool size = x n / k).

  I(x)  = h(p01 e^{-x} + p11 (1-e^{-x})) - e^{-x} h(p01) - (1-e^{-x}) h(p11)
  a(s)  = 1 - p11^{1-s} p01^s - p10^{1-s} p00^s
  F(x)  = max_{0<=s<=1} x * (-ln(1 - e^{-x} a(s))) / (theta + s (1-theta))
  B     = max_x min{ I(x)/tau, F(x) }                        (one pool size)
  Bhat  = max over 2-point mixtures mu of min{E_mu I/tau, E_mu F}  (concavified)

Part A: c_ex(theta) by brute force from the published CPC 2025 definitions
        (1.6)-(1.11) (no duality used), compared with 1/(tau*B).
Part B: Bhat vs B on a parameter grid.  Bhat == B means the arbitrary-design
        converse k ln n / Bhat meets the SPEX achievability k ln n / B.
Part Z: as B (and A, two cases) for the Z-channel p01 = 0.
Usage:  python3 general_noise_check.py {A|B|Z}
"""
import sys
import numpy as np
from scipy.optimize import brentq, minimize_scalar


def h(u):
    u = np.clip(u, 1e-300, 1 - 1e-16)
    return -u * np.log(u) - (1 - u) * np.log(1 - u)


def dkl(u, v):
    t1 = 0.0 if u <= 0 else u * np.log(u / v)
    t2 = 0.0 if u >= 1 else (1 - u) * np.log((1 - u) / (1 - v))
    return t1 + t2


def I_fun(x, p01, p11):
    e = np.exp(-x)
    return h(p01 * e + p11 * (1 - e)) - e * h(p01) - (1 - e) * h(p11)


def a_fun(s, p01, p11):
    return 1 - p11 ** (1 - s) * p01 ** s - (1 - p11) ** (1 - s) * (1 - p01) ** s


def F_fun(x, th, p01, p11):
    tau = 1 - th
    obj = lambda s: -x * (-np.log(1 - np.exp(-x) * a_fun(s, p01, p11))) / (th + s * tau)
    r = minimize_scalar(obj, bounds=(1e-12, 1 - 1e-12), method='bounded',
                        options={'xatol': 1e-12})
    ss = np.linspace(1e-6, 1 - 1e-6, 201)  # safeguard against non-unimodality
    v = min(obj(s) for s in ss)
    return -min(r.fun, v)


def cex1_bruteforce(d, th, p01, p11, ny=1500):
    """Smallest c satisfying the (1.7) and (1.9) conditions (published defs), by bisection."""
    q = np.exp(-d)
    ys = np.linspace(0, 1, ny + 1)
    Dy = np.array([dkl(y, q) for y in ys])

    def ok(c):
        K = c * d * (1 - th)
        mask = K * Dy < th
        Y, DY = ys[mask], Dy[mask]
        if np.min(K * (DY + Y * dkl(p01, p11))) < th:      # (1.7) fails
            return False
        if p01 == 0:          # (1.9) 'otherwise' branch: c_ex,1 = c_ex,0
            return True
        worst = np.inf
        for y, Dv in zip(Y, DY):                             # (1.8)-(1.9)
            if y == 0:
                continue
            z = brentq(lambda z: K * (Dv + y * dkl(z, p11)) - th, p01, p11, xtol=1e-14)
            worst = min(worst, K * (Dv + y * dkl(z, p01)))
        return worst >= 1

    lo, hi = 1e-3, 1.0
    while not ok(hi):
        hi *= 2
    for _ in range(45):
        mid = 0.5 * (lo + hi)
        if ok(mid):
            hi = mid
        else:
            lo = mid
    return hi


def B_and_Bhat(th, p01, p11, xs):
    """B = max_x min{I/tau, F} (grid + local refinement).
    Bhat = sup over measures mu of min{E I/tau, E F} computed through the minimax
    identity Bhat = min_{lam in [0,1]} max_x [lam I(x)/tau + (1-lam) F(x)]
    (Sion; bilinear in (mu, lam)).  Both are refined by local 1-D optimisation."""
    tau = 1 - th
    Ifn = lambda x: I_fun(x, p01, p11) / tau
    Ffn = lambda x: F_fun(x, th, p01, p11)
    Iv = np.array([Ifn(x) for x in xs]); Fv = np.array([Ffn(x) for x in xs])
    m = np.minimum(Iv, Fv); i = int(np.argmax(m))
    lo, hi = xs[max(i - 1, 0)], xs[min(i + 1, len(xs) - 1)]
    r = minimize_scalar(lambda x: -min(Ifn(x), Ffn(x)), bounds=(lo, hi), method='bounded',
                        options={'xatol': 1e-13})
    B = max(m[i], -r.fun); xb = r.x

    def phi(lam):
        v = lam * Iv + (1 - lam) * Fv; j = int(np.argmax(v))
        a, b = xs[max(j - 1, 0)], xs[min(j + 1, len(xs) - 1)]
        rr = minimize_scalar(lambda x: -(lam * Ifn(x) + (1 - lam) * Ffn(x)), bounds=(a, b),
                             method='bounded', options={'xatol': 1e-13})
        return max(v[j], -rr.fun)
    lams = np.linspace(0, 1, 201)
    vals = [phi(l) for l in lams]; k = int(np.argmin(vals))
    rr = minimize_scalar(phi, bounds=(lams[max(k - 1, 0)], lams[min(k + 1, 200)]),
                         method='bounded', options={'xatol': 1e-13})
    Bhat = min(min(vals), rr.fun)
    return B, Bhat, xb


if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else 'B'
    if part == 'A':
        dgrid = np.linspace(0.3, 1.6, 66)
        for (th, p01, p11) in [(0.5, 0.1, 0.9), (0.8, 0.05, 0.95), (0.5, 0.05, 0.6),
                               (0.7, 0.2, 0.9), (0.3, 0.01, 0.5), (0.9, 0.1, 0.99)]:
            B, Bhat, xb = B_and_Bhat(th, p01, p11, np.linspace(0.05, 3, 1500))
            ce = min(max(cex1_bruteforce(d, th, p01, p11), 1 / I_fun(d, p01, p11)) for d in dgrid)
            print(f"theta={th} p01={p01} p11={p11}: c_ex(bruteforce)={ce:.5f} "
                  f"1/(tau*B)={1/((1-th)*B):.5f} rel.diff={ce*(1-th)*B-1:+.2e} x*={xb:.3f}",
                  flush=True)
    elif part == 'Z':
        # Z-channel p01 = 0 (perfect specificity): F reduces to x(-ln(1-p11 e^{-x}))/theta
        xs = np.linspace(0.02, 4, 1200)
        worst = 0.0
        for th in [0.05, 0.2, 0.4, 0.6, 0.8, 0.95]:
            for p11 in [0.3, 0.5, 0.7, 0.9, 0.99]:
                B, Bhat, xb = B_and_Bhat(th, 0.0, p11, xs)
                Fz = max(x * -np.log(1 - p11 * np.exp(-x)) / th for x in xs)
                worst = max(worst, Bhat / B - 1)
                print(f"Z theta={th} p11={p11}: B={B:.6f} Bhat={Bhat:.6f} gap={Bhat/B-1:.1e} "
                      f"x*={xb:.3f} (check max F_Z={Fz:.6f})", flush=True)
        for (th, p11) in [(0.5, 0.9), (0.8, 0.5)]:
            B, _, _ = B_and_Bhat(th, 0.0, p11, np.linspace(0.05, 3, 1500))
            ce = min(max(cex1_bruteforce(d, th, 0.0, p11), 1 / I_fun(d, 0.0, p11))
                     for d in np.linspace(0.3, 1.6, 66))
            print(f"Z theta={th} p11={p11}: c_ex(bruteforce)={ce:.5f} 1/(tau*B)={1/((1-th)*B):.5f}",
                  flush=True)
        print("max relative gap Bhat/B - 1 (Z-channel) =", worst)
    else:
        xs = np.linspace(0.02, 4, 1200)
        worst = 0.0
        for th in [0.05, 0.2, 0.4, 0.6, 0.8, 0.95]:
            for p01 in [0.001, 0.02, 0.1, 0.3]:
                for p11 in [0.4, 0.6, 0.8, 0.95, 0.999]:
                    if p11 <= p01 + 0.05:
                        continue
                    B, Bhat, xb = B_and_Bhat(th, p01, p11, xs)
                    gap = Bhat / B - 1
                    worst = max(worst, gap)
                    print(f"theta={th} p01={p01} p11={p11}: B={B:.6f} Bhat={Bhat:.6f} "
                          f"gap={gap:.1e} x*={xb:.3f}", flush=True)
        print("max relative gap Bhat/B - 1 =", worst)
