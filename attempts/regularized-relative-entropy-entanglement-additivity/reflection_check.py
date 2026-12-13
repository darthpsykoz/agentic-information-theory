# Pointwise check of the Cauchy-Schwarz ("reflection") step in
# attempts/.../2026-12-12-codex-new-r1-b.md, Claim 1:
#   <a b| X_{A1B1} (x) Y_{A2B2} |a b>^2 <= <a1 b1| X (x) conj(X) |a1 b1> * <a2 b2| conj(Y) (x) Y |a2 b2>,
# where |a> in A1A2 and |b> in B1B2 are unit vectors and |a1>,|b1>,|a2>,|b2> are the unit
# product vectors built from their singular value decompositions as in that file.
# Usage: python3 reflection_check.py  (seed 0, 2000 trials, dims A1=2,B1=3,A2=3,B2=2)
import numpy as np

rng = np.random.default_rng(0)
dA1, dB1, dA2, dB2 = 2, 3, 3, 2


def rand_psd(n):
    G = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return G @ G.conj().T


def expval(Op, va, vb, dims):
    # <va (x) vb| Op |va (x) vb>, va in Aa (x) Ab, vb in Ba (x) Bb, Op on Aa Ba Ab Bb
    dAa, dAb, dBa, dBb = dims
    v = np.einsum('ij,kl->ikjl', va.reshape(dAa, dAb), vb.reshape(dBa, dBb)).reshape(-1)
    return np.real(v.conj() @ Op @ v)


def vec_of(N):  # matrix N (dim n x n) -> vector in C^n (x) C^n, normalized by HS norm
    return N.reshape(-1) / np.linalg.norm(N)


worst = -np.inf
for _ in range(2000):
    X, Y = rand_psd(dA1 * dB1), rand_psd(dA2 * dB2)
    a = rng.normal(size=dA1 * dA2) + 1j * rng.normal(size=dA1 * dA2); a /= np.linalg.norm(a)
    b = rng.normal(size=dB1 * dB2) + 1j * rng.normal(size=dB1 * dB2); b /= np.linalg.norm(b)
    lhs = expval(np.kron(X, Y), a, b, (dA1, dA2, dB1, dB2))
    alpha, beta = a.reshape(dA1, dA2), b.reshape(dB1, dB2)   # maps A2->A1, B2->B1
    Ua, Da, Vah = np.linalg.svd(alpha, full_matrices=False)
    Ub, Db, Vbh = np.linalg.svd(beta, full_matrices=False)
    NA1 = Ua @ np.diag(Da) @ Ua.conj().T; NB1 = Ub @ np.diag(Db) @ Ub.conj().T
    NA2 = Vah.conj().T @ np.diag(Da) @ Vah; NB2 = Vbh.conj().T @ np.diag(Db) @ Vbh
    r1 = expval(np.kron(X, X.conj()), vec_of(NA1), vec_of(NB1), (dA1, dA1, dB1, dB1))
    r2 = expval(np.kron(Y.conj(), Y), vec_of(NA2), vec_of(NB2), (dA2, dA2, dB2, dB2))
    worst = max(worst, lhs ** 2 / (r1 * r2))
print("max ratio lhs^2/(rhs1*rhs2) over 2000 trials:", worst)
