"""Gaussian Berger-Tung minimum sum rate for the vector Gaussian two-terminal
problem (covariance constraints), computed by the convex-concave procedure
(DCA) with multistart, plus regime classification of (D1, D2) following
Wang-Chen (IEEE T-IT 2013, Sec. IV-B): D0, D1-dominant, D2-dominant, D3.

Rates in nats.  Precision parametrisation: P = A + B, A = Sigma^{-1},
B = diag(B1, B2) >= 0, E = P^{-1}; sum rate = 1/2 log |Sigma| |P|.
"""
import numpy as np
import cvxpy as cp

def blocks(M, d1):
    return M[:d1, :d1], M[:d1, d1:], M[d1:, :d1], M[d1:, d1:]

def phi(S, d1, D, k):
    """Cov(X_other | U_k) when encoder k alone achieves Cov(X_k|U_k)=D."""
    S11, S12, S21, S22 = blocks(S, d1)
    if k == 1:
        Si = np.linalg.inv(S11)
        return S22 - S21 @ Si @ (S11 - D) @ Si @ S12
    Si = np.linalg.inv(S22)
    return S11 - S12 @ Si @ (S22 - D) @ Si @ S21

def mineig(M):
    return np.linalg.eigvalsh((M + M.T) / 2).min()

def classify(S, d1, D1, D2, tol=1e-9):
    a = mineig(phi(S, d1, D1, 1) - D2)   # >0 : D2 strictly below induced
    b = mineig(phi(S, d1, D2, 2) - D1)
    if a > tol and b > tol:
        return "D0"
    if np.linalg.eigvalsh(phi(S, d1, D1, 1) - D2).max() <= tol:
        return "D1dom"
    if np.linalg.eigvalsh(phi(S, d1, D2, 2) - D1).max() <= tol:
        return "D2dom"
    return "D3"

def sumrate(S, B):
    A = np.linalg.inv(S)
    return 0.5 * (np.linalg.slogdet(S)[1] + np.linalg.slogdet(A + B)[1])

def dca(S, d1, D1, D2, W0, iters=200, tol=1e-10):
    n = S.shape[0]; d2 = n - d1
    A = np.linalg.inv(S); A = (A + A.T) / 2
    B1 = cp.Variable((d1, d1), symmetric=True)
    B2 = cp.Variable((d2, d2), symmetric=True)
    Wp = cp.Parameter((n, n), symmetric=True)
    Z12 = np.zeros((d1, d2))
    B = cp.bmat([[B1, Z12], [Z12.T, B2]])
    P = A + B
    J1 = np.vstack([np.eye(d1), np.zeros((d2, d1))])
    J2 = np.vstack([np.zeros((d1, d2)), np.eye(d2)])
    cons = [B1 >> 0, B2 >> 0,
            cp.bmat([[D1, J1.T], [J1, P]]) >> 0,
            cp.bmat([[D2, J2.T], [J2, P]]) >> 0]
    prob = cp.Problem(cp.Minimize(cp.trace(Wp @ B)), cons)
    Wp.value = (W0 + W0.T) / 2
    prob.solve(solver=cp.CLARABEL)
    Bv = B.value
    f = sumrate(S, Bv)
    for _ in range(iters):
        E = np.linalg.inv(A + Bv)
        Wp.value = (E + E.T) / 2
        prob.solve(solver=cp.CLARABEL)
        Bn = B.value
        fn = sumrate(S, Bn)
        if f - fn < tol:
            if fn < f:
                Bv, f = Bn, fn
            break
        Bv, f = Bn, fn
    return (Bv + Bv.T) / 2, f

def bt_sumrate(S, d1, D1, D2, starts=12, rng=None):
    rng = np.random.default_rng(0) if rng is None else rng
    n = S.shape[0]
    best = None
    E0 = S.copy()
    W_list = [E0] + [ (lambda G: G @ G.T)(rng.standard_normal((n, n))) for _ in range(starts - 1)]
    for W in W_list:
        try:
            Bv, f = dca(S, d1, D1, D2, W)
        except Exception:
            continue
        if Bv is None:
            continue
        if best is None or f < best[1]:
            best = (Bv, f)
    return best
