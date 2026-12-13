"""Lifting test (criterion (1) of 2026-12-12-codex-new-r1-a.md, sum-rate case
t=0) and direct evaluation of the Wang-Chen (IEEE T-IT 2014, Thm 5, alpha=(1,1))
lower bound for a given Z in Z(Sigma)."""
import numpy as np
import cvxpy as cp

def bd(M, d1):
    out = np.zeros_like(M); out[:d1, :d1] = M[:d1, :d1]; out[d1:, d1:] = M[d1:, d1:]
    return out

def lifting(S, d1, D1, D2, B, tol=1e-6):
    """max eps s.t. KKT multipliers (L,M) and block-diag G with G>=eps I,
    G <= E, ELE+M-E+G >= 0.  Returns (eps, L, M, G)."""
    n = S.shape[0]; d2 = n - d1
    A = np.linalg.inv(S); E = np.linalg.inv(A + B); E = (E + E.T) / 2
    sc = 1.0
    L1 = cp.Variable((d1, d1), symmetric=True); L2 = cp.Variable((d2, d2), symmetric=True)
    M1 = cp.Variable((d1, d1), symmetric=True); M2 = cp.Variable((d2, d2), symmetric=True)
    G1 = cp.Variable((d1, d1), symmetric=True); G2 = cp.Variable((d2, d2), symmetric=True)
    eps = cp.Variable()
    Z = np.zeros((d1, d2))
    L = cp.bmat([[L1, Z], [Z.T, L2]]); M = cp.bmat([[M1, Z], [Z.T, M2]])
    G = cp.bmat([[G1, Z], [Z.T, G2]])
    ELE = E @ L @ E
    cons = [L1 >> 0, L2 >> 0, M1 >> 0, M2 >> 0,
            ELE[:d1, :d1] + M1 == E[:d1, :d1],
            ELE[d1:, d1:] + M2 == E[d1:, d1:],
            cp.trace(L1 @ (D1 - E[:d1, :d1])) <= tol,
            cp.trace(L2 @ (D2 - E[d1:, d1:])) <= tol,
            cp.trace(M1 @ B[:d1, :d1]) <= tol,
            cp.trace(M2 @ B[d1:, d1:]) <= tol,
            G1 >> eps * np.eye(d1), G2 >> eps * np.eye(d2),
            E - G >> 0,
            ELE + M - E + G >> 0, eps <= 1]
    pr = cp.Problem(cp.Maximize(eps), cons)
    pr.solve(solver=cp.CLARABEL)
    if pr.status not in ("optimal", "optimal_inaccurate"):
        return None, None, None, None
    return eps.value, L.value, M.value, G.value

def wc_bound(S, d1, D1, D2, Zm):
    """Wang-Chen 2014 Thm 5 lower bound on min sum rate for given Z (nats)."""
    n = S.shape[0]; d2 = n - d1
    A = np.linalg.inv(S)
    K = np.linalg.inv(A + np.linalg.inv(Zm)); K = (K + K.T) / 2
    assert np.abs(K[:d1, d1:]).max() < 1e-7 * np.abs(K).max(), "Z not in Z(Sigma)"
    Y = cp.Variable((n, n), symmetric=True)
    H1 = cp.Variable((d1, d1), symmetric=True); H2 = cp.Variable((d2, d2), symmetric=True)
    Zb = np.zeros((d1, d2))
    H = cp.bmat([[H1, Zb], [Zb.T, H2]])
    Zs = (Zm + Zm.T) / 2
    cons = [Y >> 0, S - Y >> 0, D1 - Y[:d1, :d1] >> 0, D2 - Y[d1:, d1:] >> 0,
            cp.bmat([[Y + Zs, Zs], [Zs, Zs - H]]) >> 0, H1 >> 0, H2 >> 0]
    c0 = np.linalg.slogdet(S + Zs)[1] + np.linalg.slogdet(K[:d1, :d1])[1] + np.linalg.slogdet(K[d1:, d1:])[1]
    obj = 0.5 * (c0 - cp.log_det(Y + Zs) - cp.log_det(H1) - cp.log_det(H2))
    pr = cp.Problem(cp.Minimize(obj), cons)
    pr.solve(solver=cp.CLARABEL)
    return pr.value

def Z_from_G(S, B, G):
    A = np.linalg.inv(S); P = A + B
    Zi = np.linalg.inv(G) - P
    Zm = np.linalg.inv((Zi + Zi.T) / 2)
    return (Zm + Zm.T) / 2
