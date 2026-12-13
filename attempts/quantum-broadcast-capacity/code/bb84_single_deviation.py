#!/usr/bin/env python3
"""Single-deviation assignments for BB84 (companion to 2026-12-12-claude-opus-5-5-frame-dual-certificates.md).

g agrees with the aligned local assignment (all v = 0) except at one basis string u*, where v* != 0.
By the symmetry of Claim 3 it suffices to take u* != 0^n, 1^n.  For each n, over all (u*, v*):
  primal  = H(q) - S(rho_q) at the Blahut-Arimoto-type iterate q   (a LOWER bound on Gamma_g)
  dual    = min over iterates of F_g(w)                              (an UPPER bound on Gamma_g)
Reports max over (u*, v*) of both, minus n*Gamma.
Run: python3 bb84_single_deviation.py 2 6 600   (n from 2 to 6, 600 iterations; a few minutes)
"""
import itertools, math, sys
import numpy as np

s2 = math.sqrt(0.5)
PSI = np.array([[[1, 0.], [0, 1.]], [[s2, s2], [s2, -s2]]])
h = lambda p: -p * math.log2(p) - (1 - p) * math.log2(1 - p)
GAMMA = 1 - h((1 + s2) / 2)


def run(n, iters):
    us = list(itertools.product([0, 1], repeat=n))
    N = len(us)

    def vec(u, v):
        w = np.array([1.])
        for i in range(n):
            w = np.kron(w, PSI[u[i]][v[i]])
        return w
    base = np.array([vec(u, (0,) * n) for u in us])
    Phis, meta = [], []
    for k, u in enumerate(us):
        if u == (0,) * n or u == (1,) * n:
            continue
        for v in us[1:]:
            P = base.copy(); P[k] = vec(u, v)
            Phis.append(P); meta.append((u, v))
    Phi = np.array(Phis)
    B = len(Phi)
    q = np.full((B, N), 1.0 / N)
    best_dual = np.full(B, np.inf); best_primal = np.full(B, -np.inf)
    for it in range(iters + 1):
        S = np.einsum('bk,bki,bkj->bij', q, Phi, Phi)
        e, U = np.linalg.eigh(S)
        ec = np.clip(e, 1e-300, None)
        L = np.log2(ec)
        ov = np.einsum('bki,bij->bkj', Phi, U) ** 2
        f = np.einsum('bkj,bj->bk', ov, L) - np.log2(q)
        best_dual = np.minimum(best_dual, f.max(axis=1))
        ep = np.where(e > 1e-14, e, 1.0)
        Sent = -np.sum(np.where(e > 1e-14, ep * np.log2(ep), 0.0), axis=1)
        H = -np.sum(q * np.log2(q), axis=1)
        best_primal = np.maximum(best_primal, H - Sent)
        q = q * np.exp2(np.clip(f - f.max(axis=1, keepdims=True), -60, 0))
        q = np.maximum(q / q.sum(axis=1, keepdims=True), 1e-15); q /= q.sum(axis=1, keepdims=True)
    i = int(best_dual.argmax()); j = int(best_primal.argmax())
    print(f"n={n}: {B} single deviations; max dual - nGamma = {best_dual[i]-n*GAMMA:+.6e} at {meta[i]}; "
          f"max primal - nGamma = {best_primal[j]-n*GAMMA:+.6e} at {meta[j]}; "
          f"gap(dual-primal) at dual argmax = {best_dual[i]-best_primal[i]:.2e}", flush=True)


lo, hi, iters = (int(a) for a in sys.argv[1:4]) if len(sys.argv) > 3 else (2, 5, 600)
for n in range(lo, hi + 1):
    run(n, iters)
