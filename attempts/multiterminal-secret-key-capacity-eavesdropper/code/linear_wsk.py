"""Affine-discussion key capacity C_aff = d - max_T b(T)/dim T (prior attempt, Claim 1)
versus the partition upper bound d - max_{T partition} b(T)/dim T, for finite linear
sources U ~ Unif(GF(p)^N), X_i = A_i U, Z = W U, all terminals active.
Rates in p-ary symbols. Exact rational arithmetic."""
import numpy as np, itertools
from fractions import Fraction
from gfla import rank, nullspace, all_subspaces, rref

def setparts(s):
    if not s: yield []; return
    f = s[0]
    for P in setparts(s[1:]):
        for i in range(len(P)):
            yield P[:i] + [[f] + P[i]] + P[i+1:]
        yield [[f]] + P

def analyze(A_list, W, p, subspaces_cache={}):
    m = len(A_list); N = A_list[0].shape[1]
    Nk = [nullspace(A, p) for A in A_list]          # bases of N_i (rows)
    D = nullspace(W, p) if W.shape[0] else np.eye(N, dtype=np.int64)
    d = D.shape[0]
    # Q: coefficient vectors c = (c_1..c_m), x_i = c_i @ Nk[i]; constraint W x_i = W x_m
    dims = [b.shape[0] for b in Nk]
    off = np.cumsum([0] + dims)
    tot = off[-1]
    cons = []
    for i in range(m - 1):
        # W (x_i - x_m) = 0
        blk = np.zeros((W.shape[0], tot), dtype=np.int64)
        blk[:, off[i]:off[i+1]] = (W @ Nk[i].T) % p
        blk[:, off[m-1]:off[m]] = (-(W @ Nk[m-1].T)) % p
        cons.append(blk)
    C = np.vstack(cons) if cons and W.shape[0] else np.zeros((0, tot), dtype=np.int64)
    Qb = nullspace(C, p) if C.shape[0] else np.eye(tot, dtype=np.int64)
    # map to y = (x_i - x_m)_{i<m} in GF(p)^{(m-1) N}
    def ymap(c):
        xs = [(c[off[i]:off[i+1]] @ Nk[i]) % p for i in range(m)]
        return np.concatenate([(xs[i] - xs[m-1]) % p for i in range(m - 1)])
    Y = np.array([ymap(c) for c in Qb]) if Qb.shape[0] else np.zeros((0, (m-1)*N), dtype=np.int64)
    def b_of(T):  # T: rref basis rows in GF(p)^{m-1}
        perp = nullspace(T, p)  # functionals phi with phi . t = 0
        if Y.shape[0] == 0: return 0
        if perp.shape[0] == 0: return rank(Y, p)
        # condition: sum_i phi_i y_i = 0 in GF(p)^N for each phi
        # y in span(Y): y = a @ Y ; constraint matrix on a
        rowsC = []
        for phi in perp:
            M = sum(phi[i] * Y[:, i*N:(i+1)*N] for i in range(m - 1)) % p  # (dimQ x N)
            rowsC.append(M.T)
        Cm = np.vstack(rowsC) % p
        return Qb.shape[0] - rank(Cm, p) if True else None
    key = (m, p)
    if key not in subspaces_cache:
        subspaces_cache[key] = all_subspaces(m - 1, p)
    best_all = (Fraction(-1), None)
    for T in subspaces_cache[key]:
        r = Fraction(b_of(T), T.shape[0])
        if r > best_all[0]: best_all = (r, T)
    best_part = (Fraction(-1), None)
    for P in setparts(list(range(m))):
        if len(P) < 2: continue
        vecs = []
        for blk in P:
            t = np.zeros(m, dtype=np.int64); t[blk] = 1
            vecs.append((t[:m-1] - t[m-1]) % p)
        R, _ = rref(np.array(vecs), p)
        r = Fraction(b_of(R), R.shape[0])
        if r > best_part[0]: best_part = (r, P)
    return d, best_all, best_part

def pin_source(m, edges, kdim=1):
    N = len(edges) * kdim
    A = []
    for i in range(m):
        rows = []
        for e_idx, e in enumerate(edges):
            if i in e:
                for t in range(kdim):
                    r = np.zeros(N, dtype=np.int64); r[e_idx*kdim + t] = 1; rows.append(r)
        A.append(np.array(rows, dtype=np.int64))
    return A, N
