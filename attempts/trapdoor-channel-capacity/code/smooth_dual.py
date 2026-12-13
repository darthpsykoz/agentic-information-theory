"""Smoothed convex minimisation of the window-k dual bound (heuristic search only).

Variables: logits theta (2^k; ell = -log2 softmax over each pair (y^{k-1},0),(y^{k-1},1))
and potential h (2^k).  Objective: tau*log sum exp(V/tau), V(b,x^k) = g_ell - mismatch
+ E h(sigma') - h(sigma).  As tau -> 0 this tends to rho(ell,h) = max V, the bound of
Claim 1.  L-BFGS with a continuation in tau.  The returned (ell,h) are then certified in
exact integer arithmetic by certify_dual.py.
Usage: python3 smooth_dual.py k out.npz [warm.npz|-] [tau0] [maxiter]
"""
import sys, time
import numpy as np
from scipy.optimize import minimize
from window_dual import (channel_backward, channel_forward, mismatch, next_expect,
                         push_measure)

LN2 = np.log(2.0)


def ell_of(theta):
    t = theta.reshape(-1, 2)
    t = t - t.max(1, keepdims=True)
    lse = np.log(np.exp(t).sum(1, keepdims=True))
    return (-(t - lse) / LN2).reshape(-1), np.exp(t - lse)


def make_obj(k, mis):
    n = 1 << k

    def V_of(z):
        theta, h = z[:n], z[n:]
        ell, p = ell_of(theta)
        V = channel_backward(ell, k) - mis + next_expect(h, k) - np.repeat(h, 2)
        return V, p

    def obj(z, tau):
        V, p = V_of(z)
        Vm = V.max()
        e = np.exp((V - Vm) / tau)
        S = e.sum()
        f = Vm + tau * np.log(S)
        w = e / S
        G = channel_forward(w, k).reshape(-1, 2)
        gtheta = (-(G - p * G.sum(1, keepdims=True)) / LN2).reshape(-1)
        gh = push_measure(w, k) - w.reshape(n, 2).sum(1)
        return f, np.concatenate([gtheta, gh])

    return V_of, obj


def run(k, out, warm=None, taus=(3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 3e-7, 1e-7), maxiter=3000):
    n = 1 << k
    mis = mismatch(k)
    V_of, obj = make_obj(k, mis)
    if warm is not None:
        W = np.load(warm)
        kw = int(W['k'])
        if kw == k:
            z = W['z']
        else:
            # exact lift k-1 -> k (Claim 3 of the attempt): ell' ignores y_1, and
            # h'(b,p,x^{k-2}) = beta*h(1,x^{k-2}) + (1-beta)*h(0,x^{k-2}) - 1{b != p},
            # beta = (b+p)/2.  This gives rho_k(lifted) <= rho_{k-1}.
            assert kw == k - 1
            th_w, h_w = W['z'][:1 << kw], W['z'][1 << kw:]
            idx = np.arange(n)
            theta = th_w[idx & ((1 << kw) - 1)]
            b = idx >> (k - 1)
            p = (idx >> (k - 2)) & 1
            rest = idx & ((1 << (k - 2)) - 1)
            beta = 0.5 * (b + p)
            Mw = 1 << (kw - 1)
            h = beta * h_w[Mw + rest] + (1 - beta) * h_w[rest] - (b != p)
            z = np.concatenate([theta, h])
    else:
        z = np.zeros(2 * n)
    t0 = time.time()
    best = (np.inf, z.copy())
    for tau in taus:
        res = minimize(obj, z, args=(tau,), jac=True, method='L-BFGS-B',
                       options=dict(maxiter=maxiter, maxcor=30, ftol=1e-15, gtol=1e-12))
        z = res.x
        V, _ = V_of(z)
        rho = V.max()
        if rho < best[0]:
            best = (rho, z.copy())
        np.savez(out, k=k, z=best[1], rho=best[0])
        print(f"k={k} tau={tau:.0e} smooth={res.fun:.10f} rho={rho:.10f} nit={res.nit} t={time.time()-t0:.0f}s", flush=True)
    np.savez(out, k=k, z=best[1], rho=best[0])
    return best[0]


if __name__ == '__main__':
    k = int(sys.argv[1]); out = sys.argv[2]
    warm = sys.argv[3] if len(sys.argv) > 3 and sys.argv[3] != '-' else None
    tau0 = float(sys.argv[4]) if len(sys.argv) > 4 else 3e-3
    taus = [t for t in (3e-3, 1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 3e-6, 1e-6, 3e-7, 1e-7, 3e-8)
            if t <= tau0 * 1.0001]
    maxiter = int(sys.argv[5]) if len(sys.argv) > 5 else 3000
    run(k, out, warm, taus, maxiter)
