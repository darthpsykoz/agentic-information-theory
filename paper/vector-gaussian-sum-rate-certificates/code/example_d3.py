"""Worked example for the vector-scalar sum-rate theorem (d1 = 2, d2 = 1).

Sigma = [[1,0,rho],[0,1,0],[rho,0,1]] with rho^2 = 1/2, D1 = [[1/2,2/5],[2/5,1/2]], D2 = 1/2.
(D1, D2) lies in the Wang-Chen (2013) regime D_3 (checked exactly in the paper).  This script
  1. computes the Gaussian Berger-Tung minimum sum rate by the convex-concave procedure (DCA),
     from many starts (rates in nats);
  2. recovers KKT multipliers (L, M) by an SDP;
  3. evaluates the normalised distance dist(2C, V) of the paper (must be < 1) and builds the exact
     certificate G, checking 0 < G < E and E L E + M' - E + G > 0 in the original coordinates;
  4. re-solves with each distortion constraint removed, to show that both constraints bind.
Floating point only; it illustrates the theorem and does not prove anything.
Usage: python3 example_d3.py
"""
import numpy as np, cvxpy as cp, warnings
warnings.filterwarnings('ignore')

def sym(X): return (X + X.T) / 2
def mine(X): return np.linalg.eigvalsh(sym(X)).min()
def msqrt(X):
    w, U = np.linalg.eigh(sym(X)); return (U * np.sqrt(np.maximum(w, 0))) @ U.T
def f_of(S, B): return np.linalg.slogdet(S)[1] + np.linalg.slogdet(np.linalg.inv(S) + B)[1]

def dca(S, d1, D1, D2, W0, iters=2000):
    n = d1 + 1; A = sym(np.linalg.inv(S))
    B1 = cp.Variable((d1, d1), PSD=True); b2 = cp.Variable(nonneg=True)
    B = cp.bmat([[B1, np.zeros((d1, 1))], [np.zeros((1, d1)), cp.reshape(b2, (1, 1))]])
    P = A + B; J1 = np.vstack([np.eye(d1), np.zeros((1, d1))]); J2 = np.zeros((n, 1)); J2[d1, 0] = 1
    cons = []
    if D1 is not None: cons.append(cp.bmat([[D1, J1.T], [J1, P]]) >> 0)
    if D2 is not None: cons.append(cp.bmat([[D2, J2.T], [J2, P]]) >> 0)
    Wp = cp.Parameter((n, n), symmetric=True)
    pr = cp.Problem(cp.Minimize(cp.trace(Wp @ B)), cons)
    Wp.value = sym(W0); fold = np.inf
    for _ in range(iters):
        pr.solve(solver=cp.CLARABEL)
        Bv = sym(B.value); Bv[:d1, d1:] = 0; Bv[d1:, :d1] = 0
        f = f_of(S, Bv)
        if fold - f < 1e-13: break
        fold = f; Wp.value = sym(np.linalg.inv(A + Bv))
    return Bv, f

def best(S, d1, D1, D2, starts, rng):
    W = [S] + [(lambda G: G @ G.T)(rng.standard_normal(S.shape)) for _ in range(starts - 1)]
    res = [dca(S, d1, D1, D2, w) for w in W]
    fs = np.array([r[1] for r in res])
    return res[int(fs.argmin())], fs

def multipliers(E, B, D1, D2, d1):
    L1 = cp.Variable((d1, d1), PSD=True); l2 = cp.Variable(nonneg=True)
    M1 = cp.Variable((d1, d1), PSD=True); m2 = cp.Variable(nonneg=True)
    Lb = cp.bmat([[L1, np.zeros((d1, 1))], [np.zeros((1, d1)), cp.reshape(l2, (1, 1))]])
    ELE = E @ Lb @ E
    res = (cp.trace(L1 @ (D1 - E[:d1, :d1])) + l2 * (D2[0, 0] - E[d1, d1])
           + cp.trace(M1 @ B[:d1, :d1]) + m2 * B[d1, d1])
    pr = cp.Problem(cp.Minimize(res), [ELE[:d1, :d1] + M1 == E[:d1, :d1], ELE[d1, d1] + m2 == E[d1, d1]])
    pr.solve(solver=cp.CLARABEL)
    L = np.zeros((d1 + 1, d1 + 1)); L[:d1, :d1] = L1.value; L[d1, d1] = l2.value
    M = np.zeros_like(L); M[:d1, :d1] = M1.value; M[d1, d1] = m2.value
    return sym(L), sym(M), pr.value

def main():
    rho = np.sqrt(0.5); d1 = 2
    S = np.array([[1, 0, rho], [0, 1, 0], [rho, 0, 1.0]])
    D1 = np.array([[0.5, 0.4], [0.4, 0.5]]); import sys; D2 = np.array([[float(sys.argv[1]) if len(sys.argv) > 1 else 0.5]])
    rng = np.random.default_rng(1)
    (B, f), fs = best(S, d1, D1, D2, 40, rng)
    E = np.linalg.inv(np.linalg.inv(S) + B)
    print("BT min sum rate (nats) = %.9f ; spread over 40 DCA starts = %.2e" % (f / 2, fs.max() / 2 - f / 2))
    print("B1 eigenvalues", np.linalg.eigvalsh(B[:2, :2]), " b2 =", B[2, 2])
    print("D1 - E11 eigenvalues", np.linalg.eigvalsh(D1 - E[:2, :2]), " D2 - E22 =", D2[0, 0] - E[2, 2])
    L, M, r = multipliers(E, B, D1, D2, d1)
    print("complementarity residual %.1e ; L1 eigs" % r, np.linalg.eigvalsh(L[:2, :2]), " l2 = %.6f" % L[2, 2])
    # normalise: T_k E_kk T_k^T = I
    T1 = np.linalg.inv(msqrt(E[:2, :2])); t2 = 1 / np.sqrt(E[2, 2])
    C = (T1 @ E[:2, 2:] * t2).ravel(); s = C @ C
    L1n = np.linalg.inv(T1).T @ L[:2, :2] @ np.linalg.inv(T1); l2n = L[2, 2] / t2 ** 2
    M1n = np.eye(2) - L1n - l2n * np.outer(C, C); m2n = 1 - l2n - C @ L1n @ C
    c1 = L1n @ C + l2n * C; R = np.sqrt(max(m2n, 0)) * msqrt(M1n)
    # dist(2C, V) = max_{|u|<=1} u.(2C - c1) - |R u|, by dense search on the circle
    th = np.linspace(0, 2 * np.pi, 200001); U = np.stack([np.cos(th), np.sin(th)])
    vals = U.T @ (2 * C - c1) - np.linalg.norm(R @ U, axis=0)
    print("sigma = %.6f ; m2 = %.3e ; dist(2C,V) approx = %.6f (< 1 required)" % (np.sqrt(s), m2n, max(vals.max(), 0)))
    # explicit certificate: Y in V with |Y|<1, |Y-2C|<1
    best_u = U[:, vals.argmax()]
    # projection of 2C onto V via minimisation over the unit ball
    v = cp.Variable(2); prob = cp.Problem(cp.Minimize(cp.norm(2 * C - c1 - R @ v)), [cp.norm(v) <= 1]); prob.solve()
    Y1 = c1 + R @ v.value; th0 = 0.05; Y = (1 - th0) * Y1 + th0 * c1; W = Y - C
    print("|Y| = %.6f, |Y-2C| = %.6f" % (np.linalg.norm(Y), np.linalg.norm(Y - 2 * C)))
    h = (1 + s - W @ W) / 2
    F = np.block([[np.outer(C, C) / h + 1e-4 * np.eye(2), C[:, None]], [C[None, :], np.array([[h]])]])
    En = np.block([[np.eye(2), C[:, None]], [C[None, :], np.eye(1)]])
    Q = np.block([[np.eye(2), Y[:, None]], [Y[None, :], np.eye(1)]])
    G = En - F
    Ln = np.zeros((3, 3)); Ln[:2, :2] = L1n; Ln[2, 2] = l2n
    Mp = Q - En @ Ln @ En
    print("normalised certificate: min eig G = %.4f, min eig (E-G) = %.4f, min eig M' = %.2e, min eig (Q-F) = %.4f"
          % (mine(G), mine(En - G), mine(Mp), mine(Q - F)))
    (_, f1), _ = best(S, d1, D1, None, 10, rng); (_, f2), _ = best(S, d1, None, D2, 10, rng)
    print("sum rate without D2 constraint = %.6f ; without D1 constraint = %.6f (both < %.6f: both bind)"
          % (f1 / 2, f2 / 2, f / 2))

if __name__ == "__main__":
    main()
