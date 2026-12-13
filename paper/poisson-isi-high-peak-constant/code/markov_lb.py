"""Numerical (floating-point, NOT certified) evaluation of the Markov-genie lower bound
      C(lambda0, p0, p1, A) >= I(X_2; Y_2 | X_1)
for a stationary first-order Markov input on a finite grid of intensity levels,
built from the high-SNR-optimal kernel  k(x,y) = K(x,y) psi(y) / (rho psi(x)),
K(x,y) = (p0 y + p1 x)^(-1/2), discretised on M quantile levels.
Compares with the asymptote (1/2) log A + kappa, kappa = log(max(p0,p1) rho) - (1/2) log(2 pi e)
(taps ordered so that p0 >= p1; the bound with log p0 is the relevant one).

Usage: .venv/bin/python markov_lb.py
"""
import numpy as np
from math import lgamma

def perron(p0, p1, N=2000):
    x = np.array([(i / N) ** 3 for i in range(N + 1)])
    mid = 0.5 * (x[:-1] + x[1:]); w = np.diff(x)
    A = (2.0 / p0) * (np.sqrt(p0 * x[None, 1:] + p1 * mid[:, None])
                      - np.sqrt(p0 * x[None, :-1] + p1 * mid[:, None]))
    f = np.ones(N)
    for _ in range(2000):
        g = A @ f; rho = g.max() / f.max(); g /= g.max()
        if np.max(np.abs(g - f)) < 1e-14: break
        f = g
    # left eigenvector: (phi K)(y) = int phi(x) K(x,y) dx
    B = (1.0 / np.sqrt(p0 * mid[None, :] + p1 * mid[:, None])) * w[:, None]  # rows x, cols y (midpoint rule in x)
    h = np.ones(N)
    for _ in range(2000):
        g = h @ B; g /= g.max()
        if np.max(np.abs(g - h)) < 1e-14: break
        h = g
    rho = (A @ f)[N // 2] / f[N // 2]
    return x, mid, w, f, h, rho

def grid_chain(p0, p1, M):
    x, mid, w, psi, phi, rho = perron(p0, p1)
    pi = psi * phi * w; pi /= pi.sum()
    cdf = np.cumsum(pi)
    # M levels = conditional means of the stationary law on M equal-probability bins
    edges = np.searchsorted(cdf, np.linspace(0, 1, M + 1)[1:-1])
    bins = np.split(np.arange(len(mid)), edges)
    lev = np.array([np.sum(mid[b] * pi[b]) / np.sum(pi[b]) for b in bins])
    lev = np.clip(lev, 0, 1)
    # transition masses: integrate k(x_i, .) over each bin (midpoint rule on the fine mesh)
    psi_lev = np.interp(lev, mid, psi)
    P = np.zeros((M, M))
    for i, xi in enumerate(lev):
        dens = (p0 * mid + p1 * xi) ** -0.5 * psi * w
        P[i] = [dens[b].sum() for b in bins]
    P /= P.sum(axis=1, keepdims=True)
    # stationary law of the discrete chain
    v = np.ones(M) / M
    for _ in range(5000):
        v2 = v @ P
        if np.max(np.abs(v2 - v)) < 1e-15: break
        v = v2
    return lev, P, v, rho

def cond_mi(lam, p0, p1, A, lev, P, stat):
    ymax = int(lam + (p0 + p1) * A + 12 * np.sqrt(lam + (p0 + p1) * A + 1) + 20)
    y = np.arange(ymax + 1)
    lgf = np.array([lgamma(t + 1.0) for t in y])
    total = 0.0
    for i, xp in enumerate(lev):
        mu = lam + p1 * A * xp + p0 * A * lev               # M means
        logW = y[None, :] * np.log(np.maximum(mu[:, None], 1e-300)) - mu[:, None] - lgf[None, :]
        W = np.exp(logW)
        q = P[i] @ W
        HY = -np.sum(q[q > 0] * np.log(q[q > 0]))
        HYX = np.array([-np.sum(Wr[Wr > 0] * np.log(Wr[Wr > 0])) for Wr in W])
        total += stat[i] * (HY - P[i] @ HYX)
    return total

if __name__ == "__main__":
    lam = 1.0
    for (p0, p1) in [(1.0, 0.5), (1.0, 1.0)]:
        for M in [200]:
            lev, P, stat, rho = grid_chain(p0, p1, M)
            kappa = np.log(max(p0, p1) * rho) - 0.5 * np.log(2 * np.pi * np.e)
            print(f"p0={p0} p1={p1} lambda0={lam} M={M} rho~{rho:.6f} kappa~{kappa:.6f}")
            for A in [10, 100, 1000, 10000]:
                I = cond_mi(lam, p0, p1, A, lev, P, stat)
                print(f"   A={A:>6}: I(X2;Y2|X1) = {I:.4f} nats ; 0.5 log A + kappa = {0.5*np.log(A)+kappa:.4f} ;"
                      f" scalar bound with gain p0+p1: {0.5*np.log((p0+p1)*A) - 0.5*np.log(np.pi*np.e/2):.4f}")
