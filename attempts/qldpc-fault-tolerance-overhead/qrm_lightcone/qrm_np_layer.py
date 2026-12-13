#!/usr/bin/env python3
"""Sanity checks for attempts/qldpc-fault-tolerance-overhead/2026-12-12-claude-opus-5-5-np-layer-lightcone.md

For the quantum Reed-Muller CSS code Q(m,r,r') = CSS(C1=RM(r,m), C2=RM(r',m)), r' < r,
we build the depth-(2m+1) CNOT circuit  E^{(k+1)} . (bare CNOTs) . E^{(k+1)}
on blocks B0,...,Bk that implements the Nguyen-Pattison adversarial layer
    logical j of B0  --CNOT-->  logical 1 of block Bj   (j = 1..k)
and check, with exact GF(2) linear algebra:
  (a) exactness: stabilisers -> stabilisers, logical X/Z transform as that logical CNOT layer;
  (b) the light-cone inequality of Claim 1: for every j the backward light cone of the support
      of a Z-logical representative in Bj meets B0 in >= d qubits, sum_j |Lambda_j cap B0| <= n 2^t,
      and every forward light cone has size <= 2^t;
  (c) the code parameters [[n,k,d]] (distance by brute force for m = 4).
Also prints the asymptotic family r = m/2+s, r' = m/2-s-1, s = ceil(sqrt m) (closed formulas).
Deterministic; pure Python + numpy; runs in a few seconds.   Usage: python3 qrm_np_layer.py
"""
import itertools
import math

import numpy as np


def wt(u):
    return bin(u).count("1")


def gen_matrix(m):
    """G = F^{(x)m}, F = [[1,0],[1,1]]; row u has weight 2^{wt(u)}, G^2 = I over GF(2)."""
    F = np.array([[1, 0], [1, 1]], dtype=np.uint8)
    G = np.array([[1]], dtype=np.uint8)
    for _ in range(m):
        G = np.kron(G, F) % 2
    return G


def rank2(M):
    M = M.copy() % 2
    r = 0
    rows, cols = M.shape
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i, c]), None)
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] ^= M[r]
        r += 1
        if r == rows:
            break
    return r


def in_span(B, v):
    return rank2(np.vstack([B, v[None, :]])) == rank2(B)


def encoder_layers(m):
    """Layer l: CNOT control p|2^l -> target p for every p with bit l clear.
    On X (bit) vectors this realises x -> x G in place (asserted below)."""
    n = 1 << m
    return [[(p | (1 << l), p) for p in range(n) if not (p >> l) & 1] for l in range(m)]


def apply_x(layers, x):
    x = x.copy()
    for layer in layers:
        for c, t in layer:
            x[t] ^= x[c]          # X on control spreads to target
    return x


def apply_z(layers, z):
    z = z.copy()
    for layer in layers:
        for c, t in layer:
            z[c] ^= z[t]          # Z on target spreads to control
    return z


def run(m, r, rp, brute=False):
    n = 1 << m
    G = gen_matrix(m)
    assert np.array_equal((G @ G) % 2, np.eye(n, dtype=np.uint8))
    rows = list(range(n))
    C2 = [u for u in rows if wt(u) >= m - rp]                  # |+> inputs (X stabilisers)
    data = [u for u in rows if m - r <= wt(u) < m - rp]        # logical inputs
    frozen = [u for u in rows if wt(u) < m - r]                # |0> inputs (Z stabilisers)
    k = len(data)
    dX, dZ = 2 ** (m - r), 2 ** (rp + 1)
    d = min(dX, dZ)
    zcol = {u: G[:, u].copy() for u in rows}                   # dual basis: zcol[u].G[v] = delta_uv
    enc = encoder_layers(m)
    for u in rows:
        e = np.zeros(n, np.uint8)
        e[u] = 1
        assert np.array_equal(apply_x(enc, e), G[u]), "encoder mismatch"
    if brute:   # (c) distances by exhaustive search
        C1 = [u for u in rows if wt(u) >= m - r]
        best = min(int(v.sum()) for v in
                   ((np.array(cf, np.uint8) @ G[C1]) % 2 for cf in itertools.product([0, 1], repeat=len(C1)))
                   if v.any() and not in_span(G[C2], v))
        assert best == dX, (best, dX)
        Zl = [u for u in rows if wt(u) < m - rp]               # C2^perp = span zcol[u], u not in C2
        Zstab = np.array([zcol[u] for u in frozen], np.uint8)
        Zlm = np.array([zcol[u] for u in Zl], np.uint8)
        best = min(int(v.sum()) for v in
                   ((np.array(cf, np.uint8) @ Zlm) % 2 for cf in itertools.product([0, 1], repeat=len(Zl)))
                   if v.any() and not in_span(Zstab, v))
        assert best == dZ, (best, dZ)
    nb = k + 1
    N = nb * n
    full_enc = [[(b * n + c, b * n + t) for b in range(nb) for (c, t) in L] for L in enc]
    tgt = data[0]
    mid = [[(data[j - 1], j * n + tgt) for j in range(1, nb)]]   # bare CNOTs, disjoint pairs
    circ = full_enc + mid + full_enc
    depth = len(circ)

    def bv(b, v):
        w = np.zeros(N, np.uint8)
        w[b * n:(b + 1) * n] = v
        return w

    Xstab = np.array([bv(b, G[u]) for b in range(nb) for u in C2], np.uint8)
    Zstab = np.array([bv(b, zcol[u]) for b in range(nb) for u in frozen], np.uint8)
    # (a) exactness
    for s in Xstab:
        assert in_span(Xstab, apply_x(circ, s))
    for s in Zstab:
        assert in_span(Zstab, apply_z(circ, s))
    for j in range(1, nb):
        c = data[j - 1]
        assert in_span(Xstab, apply_x(circ, bv(0, G[c])) ^ bv(0, G[c]) ^ bv(j, G[tgt]))
        assert in_span(Zstab, apply_z(circ, bv(j, zcol[tgt])) ^ bv(0, zcol[c]) ^ bv(j, zcol[tgt]))
        assert in_span(Xstab, apply_x(circ, bv(j, G[tgt])) ^ bv(j, G[tgt]))
        assert in_span(Zstab, apply_z(circ, bv(0, zcol[c])) ^ bv(0, zcol[c]))
        for u in data[1:]:
            assert in_span(Xstab, apply_x(circ, bv(j, G[u])) ^ bv(j, G[u]))
            assert in_span(Zstab, apply_z(circ, bv(j, zcol[u])) ^ bv(j, zcol[u]))

    # (b) light cones
    def lc(S, layers):
        S = set(S)
        for layer in layers:
            add = set()
            for c, t in layer:
                if c in S or t in S:
                    add |= {c, t}
            S |= add
        return S

    tot, mn = 0, n
    for j in range(1, nb):
        R = [j * n + i for i in np.nonzero(zcol[tgt])[0]]
        lam = lc(R, list(reversed(circ)))
        s = sum(1 for q in lam if q < n)
        tot += s
        mn = min(mn, s)
    maxflc = max(len(lc([q], circ)) for q in range(n))
    assert mn >= d and tot <= n * 2 ** depth and maxflc <= 2 ** depth
    print(f"m={m} r={r} r'={rp}: [[n={n}, k={k}, d={d}]]  depth t={depth}  "
          f"lower bound log2(kd/n)={math.log2(k * d / n):.3f}  min_j|Lambda_j∩B0|={mn}  "
          f"sum_j={tot}  max fwd light cone={maxflc}  exactness OK")


if __name__ == "__main__":
    run(4, 2, 1, brute=True)
    run(4, 3, 0, brute=True)
    run(5, 3, 1)
    run(6, 3, 2)
    print("\nAsymptotic family: m even, s=ceil(sqrt m), r=m/2+s, r'=m/2-s-1 (closed formulas)")
    for m in range(16, 129, 16):
        s = math.ceil(math.sqrt(m))
        r, rp = m // 2 + s, m // 2 - s - 1
        n = 2 ** m
        k = sum(math.comb(m, j) for j in range(rp + 1, r + 1))
        d = min(2 ** (m - r), 2 ** (rp + 1))
        lb = math.log2(k * d / n)
        ub = 2 * m + 1
        print(f"m={m}: rate k/n={k / n:.4f}  log2 d={math.log2(d):.0f}  "
              f"lower log2(kd/n)={lb:.2f}  upper 2m+1={ub}  upper/lower={ub / lb:.2f}  "
              f"upper/log2(d)={ub / math.log2(d):.2f}")
