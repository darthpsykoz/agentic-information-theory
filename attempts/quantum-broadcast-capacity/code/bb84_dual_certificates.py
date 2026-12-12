#!/usr/bin/env python3
"""Dual (data-processing) certificates for multi-letter additivity of Gamma on BB84.

Companion to attempts/quantum-broadcast-capacity/2026-12-12-claude-opus-5-5-frame-dual-certificates.md

Setting.  BB84 semi-deterministic c-q broadcast channel: x=(u,v), Y1=u, B2=|psi_{u,v}>.
Gamma(N^n) = max over basis-string laws q and deterministic assignments g: u^n -> v^n of
S(U^n|B^n) = H(q) - S(rho_q),  rho_q = sum_u q_u |phi_u><phi_u|,  phi_u = (x)_i psi_{u_i, g(u)_i}
(reduction: Claim 1 of 2026-12-08-claude-opus-5-5-bb84-additivity.md).

Certificate (Claim 1 of the attempt).  For every w > 0 on {0,1}^n,
    Gamma_g := max_q S(U^n|B^n) <= F_g(w) := max_u [ <phi_u| log2 S_w |phi_u> - log2 w_u ],
    S_w = sum_u w_u |phi_u><phi_u|,
by data processing D(rho_q || S_w) <= D(q || w) for the classical-to-quantum channel e_u -> phi_u.

The script: for every assignment g normalised by the local Pauli symmetry
(g(0^n) = g(1^n) = 0^n), it skips the local ones (handled analytically by Claim 2 of the
2026-12-08 attempt), runs a Blahut-Arimoto-type fixed point q <- q * 2^{f_q}/Z to find a good w,
and reports  max_g F_g(w_g)  over nonlocal g, which must be < n*Gamma.

Run:  python3 bb84_dual_certificates.py 2 150          (seconds; all 16 normalised assignments)
      python3 bb84_dual_certificates.py 3 150          (~3 min; all 262144 normalised assignments)
      python3 bb84_dual_certificates.py 4 150 near 2   (n = 4, only assignments differing from the
                                                        aligned local one in <= 2 basis strings)
numpy only. Floating point (double), not interval arithmetic; margins are reported.
"""
import itertools, math, sys, time
import numpy as np

s2 = math.sqrt(0.5)
PSI = np.array([[[1, 0.], [0, 1.]], [[s2, s2], [s2, -s2]]])  # PSI[u][v]
h = lambda p: -p * math.log2(p) - (1 - p) * math.log2(1 - p)
GAMMA = 1 - h((1 + s2) / 2)

n = int(sys.argv[1]) if len(sys.argv) > 1 else 2
ITERS = int(sys.argv[2]) if len(sys.argv) > 2 else 400
us = list(itertools.product([0, 1], repeat=n))
vs = us
N = len(us)


def vec(u, v):
    w = np.array([1.])
    for i in range(n):
        w = np.kron(w, PSI[u[i]][v[i]])
    return w


VEC = np.array([[vec(u, v) for v in vs] for u in us])  # VEC[u_idx, v_idx, :]
free = [k for k, u in enumerate(us) if u != (0,) * n and u != (1,) * n]


def is_local(gidx):
    # v_i depends only on u_i
    for i in range(n):
        for a in (0, 1):
            vals = {vs[gidx[k]][i] for k, u in enumerate(us) if u[i] == a}
            if len(vals) > 1:
                return False
    return True


def F(Phi, w):
    """Phi: (B,N,D) vectors; w: (B,N) > 0. Returns f_w(u) (B,N)."""
    S = np.einsum('bk,bki,bkj->bij', w, Phi, Phi)
    e, U = np.linalg.eigh(S)
    L = np.log2(np.clip(e, 1e-300, None))
    ov = np.einsum('bki,bij->bkj', Phi, U) ** 2
    return np.einsum('bkj,bj->bk', ov, L) - np.log2(w)


def certify(Phi):
    B = Phi.shape[0]
    q = np.full((B, N), 1.0 / N)
    best = F(Phi, q).max(axis=1)
    for it in range(ITERS):
        f = F(Phi, q)
        best = np.minimum(best, f.max(axis=1))
        # fixed point of the KKT condition: q_u proportional to 2^{<phi_u|log rho_q|phi_u>}
        q = q * np.exp2(np.clip(f - f.max(axis=1, keepdims=True), -60, 0))
        q = np.maximum(q / q.sum(axis=1, keepdims=True), 1e-12)
        q /= q.sum(axis=1, keepdims=True)
    best = np.minimum(best, F(Phi, q).max(axis=1))
    return best


t0 = time.time()
total = local = 0
worst = -np.inf
worst_g = None
hist = []
chunk, meta = [], []


def flush():
    global worst, worst_g
    Phi = np.array(chunk)
    b = certify(Phi)
    hist.extend(b.tolist())
    i = int(b.argmax())
    if b[i] > worst:
        worst, worst_g = float(b[i]), meta[i]
    chunk.clear(); meta.clear()


MODE = sys.argv[3] if len(sys.argv) > 3 else 'all'
NEAR = int(sys.argv[4]) if len(sys.argv) > 4 else 2


def gen():
    if MODE == 'all':
        for choice in itertools.product(range(N), repeat=len(free)):
            gidx = [0] * N
            for k, c in zip(free, choice):
                gidx[k] = c
            yield gidx
    else:  # 'near': differ from the aligned local assignment (all v = 0) in at most NEAR strings
        for m in range(1, NEAR + 1):
            for pos in itertools.combinations(free, m):
                for vals in itertools.product(range(1, N), repeat=m):
                    gidx = [0] * N
                    for k, c in zip(pos, vals):
                        gidx[k] = c
                    yield gidx


for gidx in gen():
    total += 1
    if is_local(gidx):
        local += 1
        continue
    chunk.append([VEC[k, gidx[k]] for k in range(N)])
    meta.append(tuple(vs[gidx[k]] for k in range(N)))
    if len(chunk) >= 4096:
        flush()
if chunk:
    flush()

hist = np.array(hist)
print(f"n={n}: assignments (normalised) = {total}, local = {local}, nonlocal certified = {len(hist)}")
print(f"n*Gamma = {n*GAMMA:.12f}")
print(f"max over nonlocal g of certificate F_g(w_g) = {worst:.12f}")
print(f"margin n*Gamma - max = {n*GAMMA - worst:.6e}")
print(f"worst nonlocal assignment (v-string for u = {us}): {worst_g}")
print(f"number with margin < 1e-3: {(hist > n*GAMMA - 1e-3).sum()}")
print(f"time {time.time()-t0:.1f}s")
