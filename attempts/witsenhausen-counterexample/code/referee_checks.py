#!/usr/bin/env python3
"""
Referee spot checks for 2026-12-13-claude-opus-5-5-cluster-chain.md (float64; these are CHECKS, not certificates).
  1. cumulative-weight lemma (Claim 2): random chains with ties, random v.
  2. supermodular split identity (Claim 3): random positive arguments.
  3. dynamic programme (referee_rigorous_cert.dp) == brute-force minimum over all grid configurations
     (overflow state included) on small five-point chains, written independently of the DP code.
  4. rigorous tables <= accurate quadrature (F0 at grid gaps; DL/DR at random gaps inside the box).
  5. sup_t,lambda d^2/dt^2 [L/sqrt(ab)] (bound 6 used in the h^2 deduction).
Usage: python3 referee_checks.py
"""
import itertools, numpy as np
from scipy.integrate import quad
import referee_rigorous_cert as R

rng = np.random.default_rng(7)
phi = lambda z: np.exp(-z * z / 2) / np.sqrt(2 * np.pi)

def check_lemma(trials=200000):
    worst = np.inf
    for _ in range(trials):
        n = rng.integers(2, 7)
        s = np.sort(np.round(rng.normal(0, 2, n), 1))     # rounding creates ties
        W = rng.exponential(1, n); v = rng.normal(0, 3)
        lhs = np.sum(W * (v - s) ** 2)
        rhs = 0.0
        for i in range(n - 1):
            p = min(max(v, s[i]), s[i + 1])
            rhs += W[:i + 1].sum() * (p - s[i]) ** 2 + W[i + 1:].sum() * (p - s[i + 1]) ** 2
        worst = min(worst, lhs - rhs)
    return worst

def check_split(trials=200000):
    psi = lambda a, b: a * b / (a + b)
    A, A1, B, B1 = rng.exponential(1, (4, trials)) * 10.0 ** rng.uniform(-3, 3, (4, trials))
    lhs = psi(A + A1, B + B1)
    rhs = psi(A, B) + A1 * B ** 2 / ((A + A1 + B) * (A + B)) + B1 * A ** 2 / ((A + B + B1) * (A + B))
    return np.min((lhs - rhs) / lhs)

class Small:
    def __init__(s, h, dgrid, M, Gc, tD, n, rF=8, rD=2):
        s.h, s.dgrid, s.M, s.Gc, s.tD, s.n, s.rF, s.rD = h, dgrid, M, Gc, tD, n, rF, rD
        s.d = h * dgrid; s.S = int(round(M / h)); s.P = int(round(Gc / h)); s.KD = int(round(tD / h))
        s.Gmax = s.dgrid + 2 * s.S; s.dyF, s.dyD = h / rF, h / rD; s.Y = 7.0; s.mq = 1

def brute(w, F0, DLs, DRs, p):
    S = p.S; NU = 2 * S + 1; OV = NU; nv = len(w)
    s = np.arange(-S, S + 1)
    ctrl = np.append(R.K2LO * (np.abs(s) * p.h) ** 2, R.K2LO * p.M ** 2)
    best = np.inf
    for cfg in itertools.product(range(NU + 1), repeat=nv):
        c = sum(w[i] * ctrl[cfg[i]] for i in range(nv))
        ok = True; gaps = [None] * (nv - 1)
        for i in range(nv - 1):
            if cfg[i] != OV and cfg[i + 1] != OV:
                g = p.dgrid + (cfg[i + 1] - S) - (cfg[i] - S)
                if g < 0: ok = False; break
                gaps[i] = g; c += F0[i][g]
        if not ok: continue
        for i in range(1, nv - 1):
            g1, g2 = gaps[i - 1], gaps[i]
            if g1 is None or g2 is None: continue
            if g1 <= p.P and g2 <= p.KD: c += DLs[i][g1, g2]       # edge (i,i+1), left neighbour gap g1
            if g1 <= p.KD and g2 <= p.P: c += DRs[i - 1][g1, g2]   # edge (i-1,i), right neighbour gap g2
        best = min(best, c)
    return best

def check_dp():
    out = []
    for (h, dgrid, M, Gc, tD, r0) in [(0.25, 10, 1.0, 1.0, 3.0, 0.3), (0.5, 5, 1.5, 1.5, 4.0, 1.1)]:
        p = Small(h, dgrid, M, Gc, tD, 2)
        x = r0 + p.d * np.arange(-2, 3)
        w = np.exp(-x * x / 18.0)         # a steeper prior so that all terms matter
        F0, DLs, DRs = R.build_tables(w, p)
        out.append((R.dp(w, F0, DLs, DRs, p), brute(w, F0, DLs, DRs, p)))
    return out

def check_tables(nsamp=40):
    p = R.Params(False)
    worstF = worstD = np.inf
    for _ in range(3):
        l, a, b, c = rng.uniform(0.05, 1.0, 4)
        F0 = R.F0_table(a, b, p)
        for k in rng.integers(1, p.Gmax, nsamp // 4):
            t = k * p.h
            ex = t * t * quad(lambda y: a * phi(y) * b * phi(y - t) / (a * phi(y) + b * phi(y - t)), -30, t + 30, points=[0, t], limit=400, epsabs=1e-14)[0]
            worstF = min(worstF, (ex - F0[k]) / ex)
        DL, DR = R.D_tables(l, a, b, c, p)
        for _ in range(nsamp):
            j = rng.integers(0, p.P + 1); k = rng.integers(1, p.KD + 1)
            g1 = max(0.0, (j + rng.uniform(-1, 1)) * p.h); t = max(0.0, (k + rng.uniform(-1, 1)) * p.h)
            fL = lambda y: l * phi(y + g1) * (b * phi(y - t)) ** 2 / ((a * phi(y) + l * phi(y + g1) + b * phi(y - t)) * (a * phi(y) + b * phi(y - t)))
            fR = lambda y: c * phi(y - t - g1) * (a * phi(y)) ** 2 / ((a * phi(y) + b * phi(y - t) + c * phi(y - t - g1)) * (a * phi(y) + b * phi(y - t)))
            exL = t * t * quad(fL, -12, t + 12, points=[-g1, 0, t], limit=400, epsabs=1e-15)[0]
            exR = t * t * quad(fR, -12, t + 12, points=[0, t, t + g1], limit=400, epsabs=1e-15)[0]
            assert np.isfinite(exL) and np.isfinite(exR)
            worstD = min(worstD, (exL - DL[j, k]) / max(exL, 1e-300), (exR - DR[k, j]) / max(exR, 1e-300))
    return worstF, worstD

def check_Ltt():
    z, wz = np.polynomial.hermite_e.hermegauss(200); wz = wz / wz.sum()
    def G(t, lam):
        return t * t / 2 * np.exp(-t * t / 8) * (wz / np.cosh(t * z / 2 + lam)).sum()
    best = -np.inf; dt = 1e-3
    for lam in np.linspace(0, 12, 61):
        for t in np.linspace(dt, 14, 1400):
            best = max(best, (G(t + dt, lam) - 2 * G(t, lam) + G(abs(t - dt), lam)) / dt ** 2)
    return best

if __name__ == '__main__':
    print('1. lemma: min(lhs-rhs) over random chains = %.3e' % check_lemma())
    print('2. split: min relative slack = %.3e' % check_split())
    print('3. DP vs brute force:', check_dp())
    wf, wd = check_tables()
    print('4. tables: min relative (quad - F0lo)/quad = %.3e ; min relative (quad[-12,t+12] - Denv)/quad = %.3e' % (wf, wd))
    print('5. sup d2/dt2 L/sqrt(ab) ~ %.4f (bound used: 6)' % check_Ltt())
