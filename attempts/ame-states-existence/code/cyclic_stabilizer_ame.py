#!/usr/bin/env python3
"""Reproducible checks for the attempt
attempts/ame-states-existence/2026-12-12-claude-opus-5-5-cyclic-stabilizer.md

Conventions.  N = 2m parties, each carrying Weyl labels (x, z) in Z_q^2.
Symplectic form per party: w((x,z),(x',z')) = x z' - z x'  (Gram J = [[0,1],[-1,0]]).
An AME stabilizer state with even N has label group S = {(u, M u) : u in Z_q^{2m}}
(u = labels of parties 0..m-1, M u = labels of parties m..2m-1), where
  (iso)  J + M^T J M = 0 (mod q)            [S isotropic]
  (mds)  every square block submatrix of M  [S meets no 'half' support]
         (block rows R, block cols C, |R|=|C|>=1, 2x2 blocks) has unit determinant.

Part 1: exhaustive normalized search over F_2 (q=2) for N=4,6,8, with and without
        (iso).  Normalization: local GL(2,2)=Sp(2,2) maps on each party make the
        first block row and block column identity (preserves (iso) and (mds)).
Part 2: Hensel lift of an F_2 solution for N=6 (hexacode-type AME(6,2) graph matrix)
        to Z_4 and Z_8; check (iso),(mds) mod q, then build the stabilizer state in
        (C^q)^{⊗6} and check every 3-party marginal equals I/q^3 numerically.

Run:  python3 cyclic_stabilizer_ame.py     (numpy only; < 1 min)
"""
import itertools
import numpy as np

# ---------------------------------------------------------------- F_2 helpers
GL22 = []
for a, b, c, d in itertools.product(range(2), repeat=4):
    if (a * d - b * c) % 2:
        GL22.append(np.array([[a, b], [c, d]], dtype=np.int64))
assert len(GL22) == 6


def rank_mod_p(A, p):
    A = np.array(A, dtype=np.int64) % p
    r = 0
    rows, cols = A.shape
    for c in range(cols):
        piv = None
        for i in range(r, rows):
            if A[i, c] % p:
                piv = i
                break
        if piv is None:
            continue
        A[[r, piv]] = A[[piv, r]]
        inv = pow(int(A[r, c]), -1, p)
        A[r] = (A[r] * inv) % p
        for i in range(rows):
            if i != r and A[i, c]:
                A[i] = (A[i] - A[i, c] * A[r]) % p
        r += 1
    return r


def Jmat(m):
    J = np.zeros((2 * m, 2 * m), dtype=np.int64)
    for k in range(m):
        J[2 * k, 2 * k + 1] = 1
        J[2 * k + 1, 2 * k] = -1
    return J


def block_sub(M, R, C):
    rows = [2 * r + t for r in R for t in range(2)]
    cols = [2 * c + t for c in C for t in range(2)]
    return M[np.ix_(rows, cols)]


def all_block_minors_unit(M, m, p):
    """Over Z_{p^k}: det unit  <=>  det mod p nonzero  <=> full rank mod p."""
    for r in range(1, m + 1):
        for R in itertools.combinations(range(m), r):
            for C in itertools.combinations(range(m), r):
                if rank_mod_p(block_sub(M, R, C), p) < 2 * r:
                    return False
    return True


def iso_ok(M, m, q):
    J = Jmat(m)
    return not np.any((J + M.T @ J @ M) % q)


def search_F2(m, need_iso, collect=1):
    """Backtracking over normalized binary M. Returns (count, examples)."""
    M = np.zeros((2 * m, 2 * m), dtype=np.int64)
    for i in range(m):
        M[2 * i:2 * i + 2, 0:2] = np.eye(2, dtype=np.int64)
        M[0:2, 2 * i:2 * i + 2] = np.eye(2, dtype=np.int64)
    cells = [(i, j) for i in range(1, m) for j in range(1, m)]
    found = []
    count = 0

    def minors_at(i, j):
        # all block minors whose largest row index is i and largest col index is j
        for r in range(1, min(i, j) + 2):
            for R0 in itertools.combinations(range(i), r - 1):
                for C0 in itertools.combinations(range(j), r - 1):
                    if rank_mod_p(block_sub(M, R0 + (i,), C0 + (j,)), 2) < 2 * r:
                        return False
        return True

    def rec(t):
        nonlocal count
        if t == len(cells):
            if (not need_iso) or iso_ok(M, m, 2):
                count += 1
                if len(found) < collect:
                    found.append(M.copy())
            return
        i, j = cells[t]
        for B in GL22:
            M[2 * i:2 * i + 2, 2 * j:2 * j + 2] = B
            if minors_at(i, j):
                rec(t + 1)
        M[2 * i:2 * i + 2, 2 * j:2 * j + 2] = 0

    rec(0)
    return count, found


# ---------------------------------------------------------------- Hensel lift
def inv_mod_p(A, p):
    n = A.shape[0]
    Aug = np.concatenate([np.array(A, dtype=np.int64) % p, np.eye(n, dtype=np.int64)], axis=1)
    r = 0
    for c in range(n):
        piv = next(i for i in range(r, n) if Aug[i, c] % p)
        Aug[[r, piv]] = Aug[[piv, r]]
        Aug[r] = (Aug[r] * pow(int(Aug[r, c]), -1, p)) % p
        for i in range(n):
            if i != r and Aug[i, c]:
                Aug[i] = (Aug[i] - Aug[i, c] * Aug[r]) % p
        r += 1
    return Aug[:, n:]


def hensel_lift(Mbar, m, p, k):
    """Lift M with J + M^T J M = 0 mod p to mod p^k (Lemma 3 of the attempt)."""
    J = Jmat(m)
    M = np.array(Mbar, dtype=np.int64) % p
    for j in range(1, k):
        pj = p ** j
        T = J + M.T @ J @ M                     # integer, antisymmetric, = 0 mod p^j
        assert not np.any(T % pj) and np.array_equal(T, -T.T)
        C = (T // pj) % p                       # antisymmetric mod p, zero diagonal
        L = np.tril(C, -1)                      # C = L - L^T mod p
        Y = (-L) % p                            # need C + Y - Y^T = 0 mod p
        E = (inv_mod_p((M.T @ J) % p, p) @ Y) % p   # Y = M^T J E mod p
        M = (M + pj * E) % (p ** (j + 1))
        assert iso_ok(M, m, p ** (j + 1))
    return M


# ---------------------------------------------------------------- state check
def apply_weyl(psi, q, labels):
    """Apply prod_k X_k^{x_k} Z_k^{z_k} (Z first) to psi of shape (q,)*n."""
    w = np.exp(2j * np.pi / q)
    out = psi
    for k, (x, z) in enumerate(labels):
        if z % q:
            phase = w ** ((z * np.arange(q)) % q)
            shape = [1] * psi.ndim
            shape[k] = q
            out = out * phase.reshape(shape)
        if x % q:
            out = np.roll(out, x % q, axis=k)
    return out


def build_state(M, m, q, seed=0):
    n = 2 * m
    gens = []
    for i in range(2 * m):
        u = np.zeros(2 * m, dtype=np.int64)
        u[i] = 1
        v = np.concatenate([u, (M @ u) % q])
        gens.append([(int(v[2 * k]), int(v[2 * k + 1])) for k in range(n)])
    rng = np.random.default_rng(seed)
    psi = rng.normal(size=(q,) * n) + 1j * rng.normal(size=(q,) * n)
    eigs = []
    for g in gens:
        # U^q = c I; pick lambda with lambda^q = c and project onto that eigenspace
        t = psi
        for _ in range(q):
            t = apply_weyl(t, q, g)
        c = np.vdot(psi, t) / np.vdot(psi, psi)
        root = c ** (1.0 / q)
        best = None
        for s in range(q):
            lam = root * np.exp(2j * np.pi * s / q)
            acc = np.zeros_like(psi)
            cur = psi
            for jj in range(q):
                acc = acc + lam ** (-jj) * cur
                cur = apply_weyl(cur, q, g)
            acc = acc / q
            nrm = np.linalg.norm(acc)
            if best is None or nrm > best[0]:
                best = (nrm, acc, lam)
        psi = best[1] / best[0]
        eigs.append(best[2])
    for g, lam in zip(gens, eigs):
        assert np.allclose(apply_weyl(psi, q, g), lam * psi, atol=1e-9)
    return psi


def max_marginal_error(psi, q, n):
    worst = 0.0
    for A in itertools.combinations(range(n), n // 2):
        rest = [k for k in range(n) if k not in A]
        mat = np.transpose(psi, list(A) + rest).reshape(q ** len(A), -1)
        rho = mat @ mat.conj().T
        worst = max(worst, np.abs(rho - np.eye(q ** len(A)) / q ** len(A)).max())
    return worst


if __name__ == "__main__":
    print("Part 1: normalized binary graph matrices (2x2 blocks), q = 2")
    for m in (2, 3, 4):
        c_mds, _ = search_F2(m, need_iso=False)
        c_ame, ex = search_F2(m, need_iso=True)
        print(f"  N={2*m}: block-MDS only: {c_mds:6d}   block-MDS + isotropic (AME stabilizer): {c_ame}")
    _, ex = search_F2(3, need_iso=True)
    Mbar = ex[0]
    print("Part 2: lifting an AME(6,2) graph matrix")
    print(Mbar)
    for k in (2, 3):
        q = 2 ** k
        M = hensel_lift(Mbar, 3, 2, k)
        assert iso_ok(M, 3, q) and all_block_minors_unit(M, 3, 2)
        psi = build_state(M, 3, q)
        err = max_marginal_error(psi, q, 6)
        print(f"  Z_{q}: lifted M (mod {q}) satisfies iso+mds; state dim {q**6}; "
              f"max |rho_A - I/{q**3}| over 20 three-party marginals = {err:.2e}")
