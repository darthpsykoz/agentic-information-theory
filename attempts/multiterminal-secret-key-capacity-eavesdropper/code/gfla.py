"""Minimal exact linear algebra over a prime field GF(p) (numpy int64, exact mod p)."""
import numpy as np, itertools

def rref(M, p):
    M = np.array(M, dtype=np.int64) % p
    rows, cols = M.shape
    piv = []
    r = 0
    for c in range(cols):
        if r == rows: break
        nz = np.nonzero(M[r:, c])[0]
        if len(nz) == 0: continue
        k = r + nz[0]
        M[[r, k]] = M[[k, r]]
        inv = pow(int(M[r, c]), p - 2, p)
        M[r] = (M[r] * inv) % p
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] = (M[i] - M[i, c] * M[r]) % p
        piv.append(c); r += 1
    return M[:r], piv

def rank(M, p):
    M = np.atleast_2d(np.array(M, dtype=np.int64))
    if M.size == 0: return 0
    return len(rref(M, p)[1])

def nullspace(M, p):
    """Basis (rows) of {x : M x = 0}."""
    M = np.atleast_2d(np.array(M, dtype=np.int64)) % p
    n = M.shape[1]
    if M.shape[0] == 0: return np.eye(n, dtype=np.int64)
    R, piv = rref(M, p)
    free = [c for c in range(n) if c not in piv]
    basis = []
    for f in free:
        v = np.zeros(n, dtype=np.int64); v[f] = 1
        for i, c in enumerate(piv):
            v[c] = (-R[i, f]) % p
        basis.append(v)
    return np.array(basis, dtype=np.int64).reshape(len(basis), n)

def all_subspaces(n, p):
    """All nonzero subspaces of GF(p)^n, as rref basis matrices (deduplicated)."""
    vecs = [np.array(v, dtype=np.int64) for v in itertools.product(range(p), repeat=n) if any(v)]
    seen = {}
    # grow subspaces by spans; BFS on rref keys
    frontier = []
    for v in vecs:
        R, _ = rref(v[None, :], p)
        key = R.tobytes() + bytes([R.shape[0]])
        if key not in seen:
            seen[key] = R; frontier.append(R)
    while frontier:
        new = []
        for S in frontier:
            for v in vecs:
                M = np.vstack([S, v])
                R, piv = rref(M, p)
                if R.shape[0] == S.shape[0]: continue
                key = R.tobytes() + bytes([R.shape[0]])
                if key not in seen:
                    seen[key] = R; new.append(R)
        frontier = new
    return list(seen.values())
