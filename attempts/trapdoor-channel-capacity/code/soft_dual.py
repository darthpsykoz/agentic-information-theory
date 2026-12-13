"""Search for the window-k dual bound via an entropy-regularised (soft) MDP.

f_tau(theta) = soft average reward of the MDP with reward r = g_ell(theta) - mismatch
(rho(ell) <= f_tau <= rho(ell) + tau*ln 2).  Gradient: d f / d ell = law of Y^k under the
soft-optimal occupation measure.  L-BFGS over theta only; the potential h is solved by
damped relative value iteration inside.  Heuristic search; certify with certify_dual.py.
Usage: python3 soft_dual.py k out.npz [warm.npz|-] [tau0] [maxiter]
"""
import sys, time
import numpy as np
from scipy.optimize import minimize
from window_dual import (channel_backward, channel_forward, mismatch, next_expect,
                         push_measure, solve_mdp)
from smooth_dual import ell_of

LN2 = np.log(2.0)


class Soft:
    def __init__(self, k):
        self.k = k
        self.n = 1 << k
        self.mis = mismatch(k)
        self.h = np.zeros(self.n)
        self.nu = np.full(self.n, 1.0 / self.n)

    def value(self, r, tau, tol=1e-13, maxit=20000):
        k, n = self.k, self.n
        h = self.h
        for it in range(maxit):
            Q = (r + next_expect(h, k)).reshape(n, 2)
            Qm = Q.max(1)
            T = Qm + tau * np.log(np.exp((Q[:, 0] - Qm) / tau) + np.exp((Q[:, 1] - Qm) / tau))
            d = T - h
            if d.max() - d.min() < tol:
                break
            h = 0.5 * h + 0.5 * (T - T[0])
        self.h = h
        rho = 0.5 * (d.max() + d.min())
        pol = np.exp((Q - T[:, None]) / tau)
        pol /= pol.sum(1, keepdims=True)
        nu = self.nu
        for it2 in range(maxit):
            occ = (nu[:, None] * pol).reshape(-1)
            nn = 0.5 * nu + 0.5 * push_measure(occ, k)
            if np.abs(nn - nu).sum() < 1e-13:
                nu = nn
                break
            nu = nn
        self.nu = nu
        return rho, (nu[:, None] * pol).reshape(-1)

    def f(self, theta, tau):
        ell, p = ell_of(theta)
        r = channel_backward(ell, self.k) - self.mis
        rho, occ = self.value(r, tau)
        G = channel_forward(occ, self.k).reshape(-1, 2)
        g = (-(G - p * G.sum(1, keepdims=True)) / LN2).reshape(-1)
        return rho, g


def lift_theta(th_w, kw, k):
    idx = np.arange(1 << k)
    return th_w[idx & ((1 << kw) - 1)]


def run(k, out, warm=None, taus=(1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 3e-7, 1e-7), maxiter=400):
    n = 1 << k
    S = Soft(k)
    if warm is not None:
        W = np.load(warm)
        kw = int(W['k'])
        theta = W['z'][:1 << kw]
        while kw < k:
            theta = lift_theta(theta, kw, kw + 1); kw += 1
    else:
        theta = np.zeros(n)
    t0 = time.time()
    best = (np.inf, None)
    h = None
    for tau in taus:
        res = minimize(S.f, theta, args=(tau,), jac=True, method='L-BFGS-B',
                       options=dict(maxiter=maxiter, maxcor=20, ftol=1e-15, gtol=1e-14))
        theta = res.x
        ell, _ = ell_of(theta)
        r = channel_backward(ell, k) - S.mis
        rho, _, h, _ = solve_mdp(r, k, h0=h, iters=20000, tol=1e-13)
        if rho < best[0]:
            best = (rho, np.concatenate([theta, h]))
        print(f"k={k} tau={tau:.0e} soft={res.fun:.10f} rho={rho:.10f} nit={res.nit} nfev={res.nfev} t={time.time()-t0:.0f}s", flush=True)
        np.savez(out, k=k, z=best[1], rho=best[0])
    return best[0]


if __name__ == '__main__':
    k = int(sys.argv[1]); out = sys.argv[2]
    warm = sys.argv[3] if len(sys.argv) > 3 and sys.argv[3] != '-' else None
    tau0 = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-3
    maxiter = int(sys.argv[5]) if len(sys.argv) > 5 else 400
    taus = [t for t in (1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 3e-7, 1e-7, 3e-8)
            if t <= tau0 * 1.0001]
    run(k, out, warm, taus, maxiter)
