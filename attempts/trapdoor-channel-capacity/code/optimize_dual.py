"""Frank-Wolfe search for the window-k dual bound (heuristic search; certification is separate).

Maximises F(mu) = H_mu(Y_k | Y^{k-1}) - P_mu(b != x_1) over stationary occupation measures
mu of the relaxed MDP (input may depend on the window's entering ball).  For every iterate,
ell_mu = -log2 P_mu(y_k|y^{k-1}) gives an upper bound rho(ell_mu) via an MDP solve, so
F(mu) <= rho_k* <= rho(ell_mu).
Usage: python3 optimize_dual.py k iters out.npz [warm.npz]
"""
import sys, time
import numpy as np
from window_dual import *


def F_of(py, m):
    return cond_entropy(py) - m


def run(k, iters, out, warm=None):
    n = 1 << k
    mis = mismatch(k)
    if warm is not None:
        W = np.load(warm)
        kw = int(W['k'])
        pol = W['policy']  # P(x|sigma) at order kw
        # lift: sigma=(b,x1..x_{k-1}); use the last kw-1 inputs and ball? ball is k steps back;
        # simple lift: ignore b, use the last kw-1 inputs of the window
        sig = np.arange(n)
        tail = sig & ((1 << (kw - 1)) - 1)
        polk = 0.5 * (pol[tail] + pol[(1 << (kw - 1)) + tail])
        mu = stationary(polk, k)
    else:
        mu = stationary(np.full((n, 2), 0.5), k)
    h = None
    best_ub = np.inf
    best = None
    py = channel_forward(mu, k)
    m = mu @ mis
    t0 = time.time()
    for it in range(iters):
        ell = ell_from_py(py, k)
        r = channel_backward(ell, k) - mis
        rho, _, h, gp = solve_mdp(r, k, h0=h, iters=4000, tol=1e-11)
        F = F_of(py, m)
        if rho < best_ub:
            best_ub = rho
            best = (ell.copy(), h.copy())
        pol = np.zeros((n, 2))
        pol[np.arange(n), gp] = 1.0
        # mix lightly to keep chain aperiodic/irreducible for the stationary solve
        nu = stationary(pol, k, mu0=mu.reshape(n, 2).sum(1), iters=3000, tol=1e-13)
        pyn = channel_forward(nu, k)
        mn = nu @ mis
        # line search on gamma
        lo, hi = 0.0, 1.0
        for _ in range(40):
            a = lo + (hi - lo) / 3; b = hi - (hi - lo) / 3
            fa = F_of((1 - a) * py + a * pyn, (1 - a) * m + a * mn)
            fb = F_of((1 - b) * py + b * pyn, (1 - b) * m + b * mn)
            if fa < fb: lo = a
            else: hi = b
        g = 0.5 * (lo + hi)
        mu = (1 - g) * mu + g * nu
        py = (1 - g) * py + g * pyn
        m = (1 - g) * m + g * mn
        if it % 10 == 0 or it == iters - 1:
            print(f"k={k} it={it} F={F:.9f} rho={rho:.9f} best={best_ub:.9f} gap={best_ub-F:.2e} gamma={g:.3e} t={time.time()-t0:.0f}s", flush=True)
    # policy P(x|sigma) from mu
    mm = mu.reshape(n, 2)
    s = mm.sum(1, keepdims=True)
    policy = np.where(s > 0, mm / np.maximum(s, 1e-300), 0.5)
    np.savez(out, k=k, ell=best[0], h=best[1], ub=best_ub, F=F_of(py, m), policy=policy, mu=mu)
    return best_ub


if __name__ == '__main__':
    k = int(sys.argv[1]); iters = int(sys.argv[2]); out = sys.argv[3]
    warm = sys.argv[4] if len(sys.argv) > 4 else None
    run(k, iters, out, warm)
