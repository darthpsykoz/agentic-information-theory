"""Structured random search for linear schemes on Williamson's Gamma_k:
"edge keys masked by a helper space".

Design (secret dimension d, helper extra dimension gd, data share dimension D):
  * for each selector s, a helper space G_s = span(g_{s,1..gd});
  * for each edge e=(Y_i, X_{i+s}) of M_s and secret coordinate j, a key kappa_{s,e,j};
    endpoint vectors  phi_{u,s}(j) = kappa_{s,e,j} + (random comb. of g_s)   (u an endpoint of e);
  * data node p gets the span of its k*d endpoint vectors, with (k*d - D) random linear
    relations imposed (quotient of the free randomness space), so that dim V_p <= D;
  * helper s gets span{ e_j + sum_{e in M_s} phi_{Y-end,s}(j) : j } + G_s.
Every transversal T of M_s together with h_s spans the secret by construction (the
X-end and Y-end of an edge differ by an element of G_s).  The script checks exact
reconstruction/privacy over F_p on all coalitions.

usage: python3 masked_edge_key_search.py k d gd D p trials seed
"""
import sys, random, itertools
import numpy as np


def rank_mod(M, p):
    M = M.copy() % p; r = 0; rows, cols = M.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if M[i, c]: piv = i; break
        if piv is None: continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = (M[r] * pow(int(M[r, c]), p - 2, p)) % p
        for i in range(rows):
            if i != r and M[i, c]: M[i] = (M[i] - M[i, c] * M[r]) % p
        r += 1
        if r == rows: break
    return r


def nullspace_complement_map(N, nfree, p):
    """Return matrix Pi (q x nfree) whose kernel is exactly rowspace(N) (as functionals:
    vectors v in F^nfree map to Pi v).  Computed as a basis of the annihilator of ... :
    we need a surjection F^nfree -> F^nfree / span(N).  Take rows of Pi = basis of the
    left annihilator {w : w . n = 0 for n in N}."""
    # annihilator of span(N): solve N w = 0
    A = N.copy() % p; rows, cols = A.shape
    piv_cols = []; r = 0
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c]: piv = i; break
        if piv is None: continue
        A[[r, piv]] = A[[piv, r]]
        A[r] = (A[r] * pow(int(A[r, c]), p - 2, p)) % p
        for i in range(rows):
            if i != r and A[i, c]: A[i] = (A[i] - A[i, c] * A[r]) % p
        piv_cols.append(c); r += 1
    free = [c for c in range(cols) if c not in piv_cols]
    basis = []
    for f in free:
        w = np.zeros(cols, dtype=np.int64); w[f] = 1
        for i, c in enumerate(piv_cols): w[c] = (-A[i, f]) % p
        basis.append(w)
    return np.array(basis, dtype=np.int64)


def build(k, d, gd, D, p, rng):
    # participants: X_0..X_{k-1}, Y_0..Y_{k-1}, h_0..h_{k-1}
    nk = k * k * d                    # kappa_{s,i,j}: edge i of M_s is (Y_i, X_{i+s})
    ng = k * gd
    nfree = nk + ng
    kap = lambda s, i, j: (s * k + i) * d + j
    gix = lambda s, l: nk + s * gd + l
    # endpoint vectors in free coordinates
    def endpoint(s, i, j):
        v = np.zeros(nfree, dtype=np.int64); v[kap(s, i, j)] = 1
        for l in range(gd): v[gix(s, l)] = rng.randrange(p)
        return v
    vecs = {}  # node -> list of free vectors
    yend = {}
    for s in range(k):
        for i in range(k):
            for j in range(d):
                vy = np.zeros(nfree, dtype=np.int64); vy[kap(s, i, j)] = 1   # Y-end: pure key
                vx = endpoint(s, i, j)                                       # X-end: key + G_s offset
                vecs.setdefault(('Y', i), []).append(vy)
                vecs.setdefault(('X', (i + s) % k), []).append(vx)
                yend[(s, i, j)] = vy
    # relations: at each data node impose (k*d - D) random relations among its vectors
    rels = []
    for node, L in vecs.items():
        L = np.array(L)
        for _ in range(k * d - D):
            c = np.array([rng.randrange(p) for _ in range(len(L))], dtype=np.int64)
            rels.append((c @ L) % p)
    N = np.array(rels, dtype=np.int64) if rels else np.zeros((0, nfree), dtype=np.int64)
    Pi = nullspace_complement_map(N, nfree, p) if len(rels) else np.eye(nfree, dtype=np.int64)
    q = Pi.shape[0]
    proj = lambda v: (Pi @ v) % p
    # total space: d secret coords + q randomness coords
    def emb(v, secret=None):
        out = np.zeros(d + q, dtype=np.int64); out[d:] = proj(v)
        if secret is not None: out[secret] = 1
        return out % p
    shares = {}
    for node, L in vecs.items():
        shares[node] = np.array([emb(v) for v in L])
    for s in range(k):
        rows = []
        for j in range(d):
            f = sum(yend[(s, i, j)] for i in range(k)) % p
            rows.append(emb(f, secret=j))
        for l in range(gd):
            v = np.zeros(nfree, dtype=np.int64); v[gix(s, l)] = 1; rows.append(emb(v))
        shares[('h', s)] = np.array(rows)
    return shares, q


def check(k, d, shares, p):
    nodes = [('X', i) for i in range(k)] + [('Y', i) for i in range(k)] + [('h', s) for s in range(k)]
    S = np.zeros((d, shares[nodes[0]].shape[1]), dtype=np.int64)
    for j in range(d): S[j, j] = 1
    def auth(A):
        return any(('h', s) in A and all(('Y', i) in A or ('X', (i + s) % k) in A for i in range(k)) for s in range(k))
    ranks = {nd: rank_mod(shares[nd], p) for nd in nodes}
    bad = 0
    for mask in range(1 << len(nodes)):
        A = [nodes[t] for t in range(len(nodes)) if mask >> t & 1]
        M = np.vstack([shares[a] for a in A]) if A else np.zeros((0, S.shape[1]), dtype=np.int64)
        r0 = rank_mod(M, p) if A else 0
        r1 = rank_mod(np.vstack([M, S]), p)
        want = 0 if auth(set(A)) else d
        if r1 - r0 != want:
            bad += 1
            if VERBOSE: print("   violation:", A, "gain", r1 - r0, "want", want)
    return bad, ranks


VERBOSE = False


if __name__ == "__main__":
    k, d, gd, D, p, trials, seed = map(int, sys.argv[1:8])
    rng = random.Random(seed)
    best = None
    for t in range(trials):
        shares, q = build(k, d, gd, D, p, rng)
        bad, ranks = check(k, d, shares, p)
        if best is None or bad < best[0]: best = (bad, ranks, q)
        print("trial %d: randomness dim %d, violated coalitions %d, share ranks %s" % (t, q, bad, sorted(set(ranks.values()))), flush=True)
        if bad == 0: break
    print("best:", best[0], "violations")
