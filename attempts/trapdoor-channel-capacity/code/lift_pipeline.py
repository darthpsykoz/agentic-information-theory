"""Cheap construction of window-K dual certificates for large K.

1. From a smoothed order-k solution (smooth_dual.py output) take the dual weights
   w = softmax(V/tau) (approximately an occupation measure of the relaxed MDP) and form the
   ball-averaged input policy pi(x_k | x^{k-1}): a genuine order-(k-1) Markov input.
2. For window K >= k, compute the stationary law of (ball, x^K) under this input, its output
   law P(y^K), and ell_K = -log2 P(y_K | y^{K-1}).
3. Solve the window-K MDP for the potential h (relative value iteration) and save
   z = [ln q, h] for exact certification by certify_dual.py.
Steps 1-3 are heuristic; only certify_dual.py establishes a bound.
Usage: python3 lift_pipeline.py sol_k.npz tau K out.npz
"""
import sys, time
import numpy as np
from smooth_dual import make_obj, ell_of
from window_dual import (mismatch, stationary, channel_forward, channel_backward,
                         solve_mdp, cond_entropy)


def policy_from_smooth(path, tau):
    W = np.load(path)
    k = int(W['k'])
    V_of, _ = make_obj(k, mismatch(k))
    V, _ = V_of(W['z'])
    w = np.exp((V - V.max()) / tau)
    w = w.reshape(2, 1 << (k - 1), 2).sum(0)   # sum over ball: (x^{k-1}, x_k)
    tot = w.sum(1, keepdims=True)
    pol = np.where(tot > 0, w / np.where(tot > 0, tot, 1.0), 0.5)   # unvisited contexts: 1/2
    return k, pol                               # pol[x^{k-1}, x_k]


def run(path, tau, K, out):
    t0 = time.time()
    k, pol = policy_from_smooth(path, tau)
    pol = np.clip(pol, 0.0, 1.0)
    m = k - 1
    n = 1 << K
    sig = np.arange(n)
    P = pol[sig & ((1 << m) - 1)]               # depends on the last m window inputs
    mu = stationary(P, K, iters=20000, tol=1e-14)
    py = channel_forward(mu, K)
    mis = mismatch(K)
    F = cond_entropy(py) - mu @ mis
    q = py.reshape(-1, 2)
    q = q / np.maximum(q.sum(1, keepdims=True), 1e-300)
    q = np.where(q.sum(1, keepdims=True) > 0, q, 0.5)
    q = np.maximum(q, 1e-15)
    q = q / q.sum(1, keepdims=True)
    theta = np.log(q).reshape(-1)
    ell, _ = ell_of(theta)
    r = channel_backward(ell, K) - mis
    rho, _, h, _ = solve_mdp(r, K, iters=50000, tol=1e-13)
    np.savez(out, k=K, z=np.concatenate([theta, h]), rho=rho, F=F)
    print(f"src k={k} tau={tau:g} K={K}: genuine-input value H(Y_K|Y^K-1)-mis = {F:.10f}, "
          f"float bound rho = {rho:.10f}  ({time.time()-t0:.0f}s)", flush=True)


if __name__ == '__main__':
    run(sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4])
