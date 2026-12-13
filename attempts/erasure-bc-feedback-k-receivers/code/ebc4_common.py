"""Shared helpers for the 2026-12-13 claude-opus-5-5 attempt on erasure-bc-feedback-k-receivers.
Receivers are indexed 0..K-1. A reception law `pr` maps frozenset(R) -> Pr[set of receivers that
receive the slot = R]. Works with Fractions (exact) or floats."""
import itertools
from fractions import Fraction as F

fs = frozenset


def subsets(U):
    U = list(U)
    return [fs(c) for r in range(len(U) + 1) for c in itertools.combinations(U, r)]


def law_indep(eps):
    """Spatially independent law; eps[i] = erasure probability of receiver i."""
    K = len(eps)
    out = {}
    for S in subsets(range(K)):
        v = F(1) if isinstance(eps[0], F) else 1.0
        for i in range(K):
            v *= (1 - eps[i]) if i in S else eps[i]
        out[S] = v
    return out


def law_er(q):
    """Exclusive-reception law: exactly one receiver i gets each slot, w.p. q[i] (heavy-erasure limit
    of independent erasures eps_i = 1 - q_i*t, t -> 0, after rescaling time)."""
    K = len(q)
    z = F(0) if isinstance(q[0], F) else 0.0
    out = {S: z for S in subsets(range(K))}
    for i in range(K):
        out[fs([i])] = q[i]
    return out


def pcup(pr, S):
    """p_cup(S): probability that at least one receiver in S receives."""
    S = fs(S)
    return sum((v for R, v in pr.items() if R & S), 0 * next(iter(pr.values())))


def fp(pr, S, T):
    """Probability that all of S receive and none of T receives (Wang's f_p(S T))."""
    return sum((v for R, v in pr.items() if fs(S) <= R and not (R & fs(T))), 0 * next(iter(pr.values())))


def outer_coef(pr, K, perm):
    c = [0] * K
    acc = []
    for k in perm:
        acc.append(k)
        c[k] = 1 / pcup(pr, acc)
    return c


def frsolve(M, b):
    """Exact Gauss-Jordan over Fractions."""
    n = len(M)
    A = [[F(x) for x in r] + [F(b[i])] for i, r in enumerate(M)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        iv = 1 / A[c][c]
        A[c] = [x * iv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return [A[i][n] for i in range(n)]


# Critical vertex of the gemini attempt (receivers 0..3, eps0 < eps1 <= eps2 <= eps3):
CRIT_PERMS = [(1, 0, 2, 3), (2, 0, 1, 3), (2, 1, 0, 3), (3, 1, 0, 2)]


def rstar_exact(pr):
    """R*: the point where the four permutation facets CRIT_PERMS are tight. Returns (R*, max over all
    24 permutation functionals at R*) -- the latter must equal 1 for R* to lie on the outer bound."""
    R = frsolve([outer_coef(pr, 4, p) for p in CRIT_PERMS], [1] * 4)
    mx = max(sum(a * b for a, b in zip(outer_coef(pr, 4, p), R)) for p in itertools.permutations(range(4)))
    return R, mx


def outer_vertices(pr, K=4, tol=1e-10):
    """All strictly positive vertices of the permutation outer bound (float)."""
    import numpy as np
    prf = {k: float(v) for k, v in pr.items()}
    perms = list(itertools.permutations(range(K)))
    A = np.array([[float(x) for x in outer_coef(prf, K, p)] for p in perms] + list(-np.eye(K)))
    b = np.array([1.0] * len(perms) + [0.0] * K)
    V = []
    for comb in itertools.combinations(range(len(A)), K):
        M = A[list(comb)]
        if abs(np.linalg.det(M)) < 1e-12:
            continue
        try:
            x = np.linalg.solve(M, b[list(comb)])
        except np.linalg.LinAlgError:
            continue
        if np.all(A @ x <= b + tol) and np.all(x > 1e-9) and not any(np.allclose(x, v) for v in V):
            V.append(x)
    return V


def gemini_T1T2(pr, R):
    """Left side T1 + T2^Sh of Claim 2 of attempts/.../2026-12-12-gemini.md, written for a general
    reception law (it reduces to the gemini formula for independent erasures). If > 1 at R, no
    'uncoded-first-transmission' scheme (with arbitrary nonlinear remaining coding) achieves R."""
    p = lambda *S: pcup(pr, S)
    Pex = lambda pred: sum((v for X, v in pr.items() if pred(X)), 0 * p(0))
    p0123 = p(0, 1, 2, 3)
    D = p(1, 2) + p(1, 3)
    T1 = sum(R) / p0123
    C = (1 - p(2) / p0123) * R[2]
    Dt = (1 - p(3) / p0123) * R[3]
    A10 = Pex(lambda X: X == fs([0])) / p0123 * R[1]
    A12 = Pex(lambda X: (X & fs([1, 2, 3])) == fs([2])) / p0123 * R[1]
    A13 = Pex(lambda X: (X & fs([1, 2, 3])) == fs([3])) / p0123 * R[1]
    A01 = Pex(lambda X: X == fs([1])) / p0123 * R[0]
    A02 = Pex(lambda X: X == fs([2])) / p0123 * R[0]
    A03 = Pex(lambda X: X == fs([3])) / p0123 * R[0]
    Phi1 = p(1, 2, 3) / p0123 * A01 + p(1) / p(0, 1, 3) * A02 + p(1) * p(1, 2, 3) / (p(1, 3) * p0123) * A03
    Phi2 = p(1, 2, 3) / p0123 * A01 + p(1) * p(1, 2, 3) / (p(1, 2) * p0123) * A02 + p(1) / p(0, 1, 2) * A03
    T2 = p(1, 2) / (D * p(2)) * C + p(1, 3) / (D * p(3)) * Dt + (A10 + A12 + A13 + max(Phi1, Phi2)) / D
    return T1 + T2
