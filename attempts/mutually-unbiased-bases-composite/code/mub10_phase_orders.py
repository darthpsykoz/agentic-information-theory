"""Exact finite checks for 2026-12-15-codex-scheduled.md. Run without -O.

The only complex arrays hold small Gaussian integers. No trigonometry,
floating-point root generation, numerical rank or tolerance tests are used.
"""
from itertools import combinations, product
from math import gcd

import numpy as np

from certify_bk10_rigidity_and_margin import EXTRA_STRS, H_STR, K_STR

ROOTS = np.array([1, 1j, -1, -1j])
ALL = tuple(range(10))


def matrix(s):
    return ROOTS[[["1i-j".index(c) for c in row] for row in s.split()]]


def words(k):
    # The last position changes slowest.
    return ROOTS[(np.arange(4**k)[:, None] // (4 ** np.arange(k))) % 4]


def norm(z):
    return z.real**2 + z.imag**2


def eighth(A, V):
    """Encode x + zeta_8 y, including the quaternary rays first."""
    images = V @ A.T
    splits = []
    for J in combinations(ALL, 4):
        part = V[:, J] @ A[:, J].T
        good = ((part == 0) | (part == images)).all(axis=1)
        splits.extend((j, J) for j in np.flatnonzero(good))
    X = np.vstack([V, V[[j for j, _ in splits]]])
    Y = np.zeros_like(X)
    for i, (_, J) in enumerate(splits, len(V)):
        Y[i, list(J)] = X[i, list(J)]
    return X - Y, Y


def cubic(A):
    """Twelfth-root rays using all three cubic labels, in the basis 1, omega."""
    tables = {k: words(k) for k in (2, 4, 6)}
    for J in combinations(ALL, 2):
        rest = sorted(set(ALL) - set(J))
        for k in (2, 4):
            for K in combinations(rest, k):
                L = sorted(set(rest) - set(K))
                if (k == 2 and K < J) or (k == 4 and L[0] < K[0]):
                    continue
                U = tables[k] @ A[:, K].T
                W = None
                for t in tables[2][:4]:  # fix last phase of first pair
                    x = t @ A[:, J].T
                    d = norm(x - U)
                    candidates = np.flatnonzero(((d == 0) | (d == 10)).all(axis=1))
                    if not len(candidates):
                        continue
                    if W is None:
                        W = tables[len(L)] @ A[:, L].T
                    dist = norm(W - x)
                    for b in candidates:
                        y = U[b]
                        good = np.where(x == y, dist == 10, (W == x) | (W == y))
                        for c in np.flatnonzero(good.all(axis=1)):
                            Q = np.zeros((3, 10), dtype=complex)
                            Q[0, list(J)] = t
                            Q[1, list(K)] = tables[k][b]
                            Q[2, L] = tables[len(L)][c]
                            u, v, w = Q
                            yield u - w, v - w
                            yield u - v, w - v


def cliques(G, chosen, pool):
    if len(chosen) == 10:
        yield chosen
        return
    while len(chosen) + len(pool) >= 10:
        j = pool.pop()
        yield from cliques(G, chosen + [j], [k for k in pool if G[j, k]])


def check_rays(A, flat):
    assert np.array_equal(A @ A.conj().T, 10 * np.eye(10))
    V = flat[(norm(flat @ A.T) == 10).all(axis=1)]
    X, Y = eighth(A, V)
    U, W = np.array(list(cubic(A)), dtype=complex).reshape(-1, 2, 10).transpose(1, 0, 2)

    # A missing cubic label permits a free phase on a four-set.
    # The two nontrivial cubic choices yield distinct twelfth-root rays.
    P, Q = X[len(V):], Y[len(V):]
    U, W = np.vstack([U, P, P-Q]), np.vstack([W, Q, -Q])

    # Orthogonality within each set, followed by the four independent
    # coefficients for cross edges in Q(zeta_24) over Q(i).
    B = X @ Y.conj().T
    G8 = (X @ X.conj().T + Y @ Y.conj().T == 0) & (B == 1j * B.conj().T)
    C = U @ W.conj().T
    G12 = (U @ U.conj().T + W @ W.conj().T == C) & (C == C.conj().T)
    mixed = np.ones((len(X), len(U)), dtype=bool)
    for x, u in product((X, Y), (U, W)):
        mixed &= x @ u.conj().T == 0
    G = np.block([[G8, mixed], [mixed.T, G12]])
    assert np.array_equal(G, G.T) and not np.diag(G).any()
    count = 0
    for basis in cliques(G, [], list(range(len(G)))):
        assert max(basis) < len(V)
        count += 1
    return len(V), len(X) - len(V), len(U), count


def jacobian(H, K):
    """Unitarity (real and imaginary) then half squared cross moduli."""
    rows = []
    for j, l in combinations(ALL, 2):
        for a, M in enumerate((H, K)):
            r = np.zeros((2, 10, 10), complex)
            r[a, j] = M[j] * M[l].conj()
            r[a, l] = -r[a, j]
            rows.extend((r.real.ravel(), r.imag.ravel()))
    for j, l in product(ALL, repeat=2):
        v = H[j] * K[l].conj()
        r = np.zeros((2, 10, 10))
        r[0, j] = (v * v.sum().conj()).imag
        r[1, l] = -r[0, j]
        rows.append(r.ravel())
    free = [i for i in range(10, 200) if i % 10]
    return np.array(rows, dtype=np.int64)[:, free], free


def minor(A):
    # Bareiss elimination, using all rows as pivot candidates. The leading
    # pivot of the final step is a full-column minor up to sign.
    M = A.astype(object)
    prev = 1
    for i in range(M.shape[1]):
        k = next(j for j in range(i, len(M)) if M[j, i])
        M[[k, i]] = M[[i, k]]
        pivot = M[i, i]
        tail = pivot * M[i+1:, i+1:] - M[i+1:, i:i+1] * M[i, i+1:]
        assert not (tail % prev).any()
        M[i+1:, i+1:] = tail // prev
        prev = pivot
    return abs(prev)


def kernel(A, p):
    M = A % p
    pivots = []
    for j in range(M.shape[1]):
        i = len(pivots)
        k = next((l for l in range(i, len(M)) if M[l, j]), None)
        if k is None:
            continue
        M[[k, i]] = M[[i, k]]
        M[i] = M[i] * pow(int(M[i, j]), -1, p) % p
        col = M[:, j].copy()
        col[i] = 0
        M = (M - col[:, None] * M[i]) % p
        pivots.append(j)
    others = sorted(set(range(M.shape[1])) - set(pivots))
    for t in product(range(p), repeat=len(others)):
        if next((v for v in t if v), 0) == 1:
            x = np.zeros(M.shape[1], dtype=np.int64)
            x[others] = t
            x[pivots] = -M[:len(pivots), others] @ t % p
            assert not ((A @ x) % p).any()
            yield x


def grouped(M, labels, p):
    for j, k in combinations(ALL, 2):
        z = M[j] * M[k].conj()
        diff = (labels[j] - labels[k]) % p
        if any(z[diff == a].sum() != 0 for a in range(p)):
            return False
    return True


def check_lifts(H, K):
    assert (norm(H @ K.conj().T) == 10).all()
    A, free = jacobian(H, K)
    assert A.shape == (280, 171)
    g = gcd(minor(A), minor(np.roll(A, 61, axis=0)))
    print("minor gcd", g)
    assert g == 2**82 * 7**2 * 13
    for p, expected in [(7, 8), (13, 1)]:
        lines = list(kernel(A, p))
        assert len(lines) == expected
        for x in lines:
            labels = np.zeros(200, dtype=np.int64)
            labels[free] = x
            R, S = labels.reshape(2, 10, 10)
            assert not (grouped(H, R, p) and grouped(K, S, p))
        print("prime", p, "excluded lines", len(lines))


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    expected = [(152, 64, 192, 0), (132, 40, 80, 0), (80, 0, 0, 0),
                (176, 160, 496, 0), (304, 256, 800, 0), (232, 128, 320, 0),
                (432, 480, 1680, 36), (112, 0, 0, 1)]
    flat = np.column_stack([words(9), np.ones(4**9)])
    for s, counts in zip(EXTRA_STRS + [H_STR, K_STR], expected, strict=True):
        result = check_rays(matrix(s), flat)
        print("rays and cliques", result)
        assert result == counts
    check_lifts(matrix(H_STR), matrix(K_STR))


if __name__ == "__main__":
    main()
