"""Referee floating-point sanity checks (NOT certified) for the high-SNR attempt.

 (1) Poisson fact (a): H(Pois(mu)) >= 0.5 log(2 pi e mu) - theta(mu) for mu >= 2,
     theta(mu) = 7/(6 mu) + 0.5 e^{-mu/8} log mu + 0.5 e^{-mu} log(2 pi).
 (2) beta(mu) = E(2 sqrt Y - 2 sqrt mu)^2 <= 4 and -> 1.
 (3) Normalizer lemma: sup_s Z(s) / (p0 rho sqrt A) -> 1 (with the attempt's window/weights),
     using a float Perron eigenfunction psi.
 (4) Time-reversal consistency: rho(p0,p1) = rho(p1,p0) (float).

Usage: python referee_checks.py
"""
import numpy as np
from math import lgamma, log, pi, e, sqrt, exp

LG = np.vectorize(lgamma)


def pois_entropy(mu):
    sd = sqrt(mu)
    lo = max(0, int(mu - 40 * sd - 10))
    hi = int(mu + 40 * sd + 30)
    y = np.arange(lo, hi + 1, dtype=float)
    lp = y * log(mu) - mu - LG(y + 1)
    p = np.exp(lp)
    return float(-(p * lp).sum()), y, p


def theta(mu):
    return 7 / (6 * mu) + 0.5 * exp(-mu / 8) * log(mu) + 0.5 * exp(-mu) * log(2 * pi)


def check_poisson():
    worst = np.inf
    for mu in np.concatenate([np.linspace(2, 20, 181), np.geomspace(20, 1e5, 200)]):
        H, y, p = pois_entropy(mu)
        slack = H - (0.5 * log(2 * pi * e * mu) - theta(mu))
        worst = min(worst, slack)
    print(f"(1) min over mu in [2,1e5] of H - (0.5log(2 pi e mu) - theta): {worst:.3e} (must be >= 0)")
    out = []
    for mu in [0.5, 2, 10, 100, 1e3, 1e4, 1e5]:
        H, y, p = pois_entropy(mu)
        b = float((p * (2 * np.sqrt(y) - 2 * sqrt(mu)) ** 2).sum())
        out.append(f"{mu:g}:{b:.4f}")
    print("(2) beta(mu): " + ", ".join(out))


def perron(p0, p1, N=3000, grade=3):
    x = (np.arange(N + 1) / N) ** grade
    mid = 0.5 * (x[:-1] + x[1:])

    def cellint(xe):
        c = p1 * np.atleast_1d(xe)[:, None]
        return 2.0 * (x[None, 1:] - x[None, :-1]) / (
            np.sqrt(p0 * x[None, 1:] + c) + np.sqrt(p0 * x[None, :-1] + c))

    M = cellint(mid)
    f = np.ones(N)
    for _ in range(4000):
        g = M @ f
        r = g.max()
        g /= r
        if np.max(np.abs(g - f)) < 1e-14:
            break
        f = g
    rho = (M @ f).max() / f.max()

    # Nystrom interpolation psi(x) = (K psi)(x)/rho, tabulated on a fine grid (graded near 0)
    tab = np.unique(np.concatenate([np.linspace(0, 1, 20001), np.geomspace(1e-9, 1e-2, 2000)]))
    vals = np.concatenate([cellint(tab[i:i + 2000]) @ f for i in range(0, len(tab), 2000)]) / rho

    def psi(xe):
        return np.interp(np.atleast_1d(xe), tab, vals)
    return rho, psi


def check_normalizer(p0, p1, lam0, As):
    rho, psi = perron(p0, p1)
    ss = np.linspace(0, 1, 21)
    print(f"(3) p0={p0} p1={p1} lambda0={lam0} rho~{rho:.6f}")
    for A in As:
        delta = A ** (-1 / 8)
        ratios = []
        for s in ss:
            b = lam0 + p1 * A * s
            ylo = max(0, int(np.ceil(b - 2 * delta * p0 * A)))
            yhi = int(np.floor(b + (1 + 2 * delta) * p0 * A))
            y = np.arange(ylo, yhi + 1, dtype=float)
            u = (y - b) / (p0 * A)
            sig = np.clip(u, 0, 1)
            w = np.power(y + 1, -0.5) * psi(sig) / psi(np.array([s]))[0] / (p0 * rho * sqrt(A))
            cen = w[(u >= 0) & (u <= 1)].sum()
            ratios.append((w.sum(), cen, w[u < 0].sum(), w[u > 1].sum()))
        R = np.array(ratios)
        print(f"    A={A:.0e} (delta={delta:.3f}): sup_s Z/(p0 rho sqrt A) = {R[:,0].max():.4f}; "
              f"central part sup = {R[:,1].max():.5f}; lower-margin sup = {R[:,2].max():.4f}; "
              f"upper-margin sup = {R[:,3].max():.4f}")


if __name__ == "__main__":
    check_poisson()
    for (p0, p1) in [(1.0, 1.0), (1.0, 0.5)]:
        check_normalizer(p0, p1, 1.0, [1e3, 1e4, 1e5, 1e6])
    r01, _ = perron(1.0, 0.5)
    r10, _ = perron(0.5, 1.0)
    print(f"(4) rho(1,0.5) ~ {r01:.6f}, rho(0.5,1) ~ {r10:.6f}")
