"""Operational brute-force check of the linear noninteractive scheme behind Theorem 1
(achievability): for a block length n, search a subspace L of D^n with
  (N_i^n + L) intersected over i equals L, and N_i^n meets L trivially;
publish F_i = U^n mod (N_i^n + L); key K = coordinates of U^n along L (via a complement).
Verify by enumerating all U^n: (1) each terminal recovers U^n from (X_i^n, F);
(2) for every value of (Z^n, F) the key is exactly uniform on 2^{dim L} values.
Example: binary triangle PIN, Eve sees the XOR of the three edges; Theorem 1 gives 3/2 bits,
attained here at n = 2 with dim L = 3."""
import numpy as np, itertools
from collections import defaultdict
from gfla import rank, nullspace, rref, all_subspaces
p = 2
# triangle PIN: edges (12),(13),(23) -> coordinates 0,1,2 ; terminals 1,2,3
A1 = np.array([[1,0,0],[0,1,0]]); A2 = np.array([[1,0,0],[0,0,1]]); A3 = np.array([[0,1,0],[0,0,1]])
W = np.array([[1,1,1]])
n = 2
def blockdiag(M, n):
    r, c = M.shape; out = np.zeros((r*n, c*n), dtype=np.int64)
    for t in range(n): out[t*r:(t+1)*r, t*c:(t+1)*c] = M
    return out
A = [blockdiag(M, n) for M in (A1, A2, A3)]; Wn = blockdiag(W, n)
Nn = [nullspace(M, p) for M in A]; Dn = nullspace(Wn, p)
def span_rank(*Ms): return rank(np.vstack([M for M in Ms if M.shape[0]]), p)
def ok(L):
    for Ni in Nn:
        if span_rank(Ni, L) != Ni.shape[0] + L.shape[0]: return False
    # intersection of (N_i + L) has dimension dim L ?  dim of intersection via nullspaces
    cons = [nullspace(np.vstack([Ni, L]), p).reshape(-1, 3*n) for Ni in Nn]  # annihilators? use functionals
    return True
# functionals annihilating a subspace S (rows): nullspace of S as a matrix acting on vectors
def annihilator(S): return nullspace(S, p)
best = None
for coeffs in all_subspaces(Dn.shape[0], p):
    L = (coeffs @ Dn) % p
    if any(span_rank(Ni, L) != Ni.shape[0] + L.shape[0] for Ni in Nn): continue
    # intersection of N_i + L equals L  <=> joint annihilator rank = 3n - dim L
    ann = np.vstack([annihilator(np.vstack([Ni, L])) for Ni in Nn])
    if rank(ann, p) != 3*n - L.shape[0]: continue
    if best is None or L.shape[0] > best.shape[0]: best = L
L = best; print("dim L =", L.shape[0], "-> rate", L.shape[0] / n, "bits/sample")
anns = [annihilator(np.vstack([Ni, L])) for Ni in Nn]
# key map: coordinates along L w.r.t. a complement: phi = any matrix injective on L
phi = None
for cand in all_subspaces(3*n, p):
    if cand.shape[0] == L.shape[0] and rank((cand @ L.T) % p, p) == L.shape[0]: phi = cand; break
recov = [defaultdict(set) for _ in range(3)]; eve = defaultdict(list)
for u in itertools.product(range(p), repeat=3*n):
    u = np.array(u)
    F = tuple(np.concatenate([(a @ u) % p for a in anns]))
    for i in range(3): recov[i][(tuple((A[i] @ u) % p), F)].add(tuple(u))
    eve[(tuple((Wn @ u) % p), F)].append(tuple((phi @ u) % p))
print("omniscience at every terminal:", all(len(s) == 1 for r in recov for s in r.values()))
uniform = all(len(set(ks)) == 2**L.shape[0] and len(ks) == 2**L.shape[0] for ks in eve.values())
print("key exactly uniform given every (Z^n, F):", uniform)
