"""End-to-end numerical check of Claim 2 (rank-one cross covariance, one
nonsingular test channel): at the computed Gaussian Berger-Tung sum-rate
optimum, build the EXPLICIT lifting matrix G of the proof (no SDP search for
G), set Z = (G^{-1} - P)^{-1}, and evaluate the Wang-Chen (2014, Thm 5,
alpha=(1,1)) lower bound for that Z.  Claim: WC(Z) = BT sum rate.

Usage: python3 rank1_check.py SEED N
"""
import sys, warnings
import numpy as np, cvxpy as cp
warnings.filterwarnings('ignore')
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bt_sumrate import bt_sumrate, classify
from lifting import wc_bound

def kkt_multipliers(S, d1, D1, D2, B, tol=1e-6):
    """Find KKT multipliers (L, M) of the sum-rate problem at B (SDP feasibility,
    maximising the margin of nothing: just feasibility with min ||L||)."""
    n = S.shape[0]; d2 = n - d1
    E = np.linalg.inv(np.linalg.inv(S) + B); E = (E + E.T) / 2
    L1 = cp.Variable((d1, d1), symmetric=True); L2 = cp.Variable((d2, d2), symmetric=True)
    M1 = cp.Variable((d1, d1), symmetric=True); M2 = cp.Variable((d2, d2), symmetric=True)
    O = np.zeros((d1, d2))
    L = cp.bmat([[L1, O], [O.T, L2]])
    ELE = E @ L @ E
    cons = [L1 >> 0, L2 >> 0, M1 >> 0, M2 >> 0,
            ELE[:d1, :d1] + M1 == E[:d1, :d1], ELE[d1:, d1:] + M2 == E[d1:, d1:],
            cp.trace(L1 @ (D1 - E[:d1, :d1])) <= tol, cp.trace(L2 @ (D2 - E[d1:, d1:])) <= tol,
            cp.trace(M1 @ B[:d1, :d1]) <= tol, cp.trace(M2 @ B[d1:, d1:]) <= tol]
    pr = cp.Problem(cp.Minimize(cp.trace(M2)), cons)
    pr.solve(solver=cp.CLARABEL)
    return E, L.value, np.block([[M1.value, O], [O.T, M2.value]])

def explicit_G(E, L, M, d1, gamma=0.5, eps=1e-9):
    n = E.shape[0]
    E11, E22 = E[:d1, :d1], E[d1:, d1:]
    T1 = np.linalg.inv(np.linalg.cholesky(E11)); T2 = np.linalg.inv(np.linalg.cholesky(E22))
    C = T1 @ E[:d1, d1:] @ T2.T
    U, sv, Wt = np.linalg.svd(C)
    R1 = U.T @ T1; R2 = Wt @ T2                      # rotated normalising maps
    R = np.block([[R1, np.zeros((d1, n - d1))], [np.zeros((n - d1, d1)), R2]])
    En = R @ E @ R.T
    Ln = np.linalg.inv(R).T @ L @ np.linalg.inv(R)   # multipliers: inverse congruence
    Mn = R @ M @ R.T
    N = En @ Ln @ En + Mn - En
    V = N[:d1, d1:]
    sig = sv[0]; s = sig**2
    v = V[:, 0]
    Z0 = np.zeros((d1, n - d1))
    def build(g):
        G2 = gamma * np.eye(n - d1); G2[0, 0] = g
        G1 = np.outer(v, v) / g
        slack = np.linalg.eigvalsh(En - np.block([[G1, Z0], [Z0.T, G2]])).min()
        G1 = G1 + max(0.5 * slack, eps) * np.eye(d1)   # strictly positive definite G
        Gn = np.block([[G1, Z0], [Z0.T, G2]])
        return Gn, min(np.linalg.eigvalsh(En - Gn).min(), np.linalg.eigvalsh(N + Gn).min())
    # g* = 1 - s - sig|v_1| is the value used in the proof; for numerical
    # conditioning we also try a grid and keep the best-conditioned choice.
    cands = [1 - s - sig * abs(v[0])] + list(np.linspace(1e-3, 1 - s - 1e-3, 200))
    g = max(cands, key=lambda gg: build(gg)[1])
    Gn, _ = build(g)
    # checks of the two LMIs of the lifting criterion in normalised coordinates
    c1 = np.linalg.eigvalsh(En - Gn).min(); c2 = np.linalg.eigvalsh(N + Gn).min()
    Ri = np.linalg.inv(R)
    return Ri @ Gn @ Ri.T, c1, c2, sv, g

if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1])); Ntr = int(sys.argv[2])
    d1 = 2
    for t in range(Ntr):
        a = rng.standard_normal(2); b = rng.standard_normal(2)
        S11 = (lambda X: X @ X.T + 0.2 * np.eye(2))(rng.standard_normal((2, 2)))
        S22 = (lambda X: X @ X.T + 0.2 * np.eye(2))(rng.standard_normal((2, 2)))
        rho = rng.uniform(0.3, 0.99)
        # rank-one cross block with canonical correlation rho
        h1 = np.linalg.cholesky(S11); h2 = np.linalg.cholesky(S22)
        u = rng.standard_normal(2); u /= np.linalg.norm(u); w = rng.standard_normal(2); w /= np.linalg.norm(w)
        S12 = rho * h1 @ np.outer(u, w) @ h2.T
        S = np.block([[S11, S12], [S12.T, S22]])
        A = np.linalg.inv(S); K2 = np.linalg.inv(A[2:, 2:])       # Cov(X2|X1)
        Q = np.linalg.qr(rng.standard_normal((2, 2)))[0]
        k = np.linalg.cholesky(K2)
        D2 = k @ Q @ np.diag(rng.uniform(0.05, 0.95, 2)) @ Q.T @ k.T  # D2 < Cov(X2|X1)
        Q = np.linalg.qr(rng.standard_normal((2, 2)))[0]
        D1 = h1 @ Q @ np.diag(rng.uniform(0.02, 1.0, 2)) @ Q.T @ h1.T
        cl = classify(S, d1, D1, D2)
        B, f = bt_sumrate(S, d1, D1, D2, starts=6, rng=rng)
        E, L, M = kkt_multipliers(S, d1, D1, D2, B)
        G, c1, c2, sv, g = explicit_G(E, L, M, d1)
        P = np.linalg.inv(S) + B
        Zi = np.linalg.inv(0.999 * G) - P
        Zm = np.linalg.inv((Zi + Zi.T) / 2)
        wc = wc_bound(S, d1, D1, D2, (Zm + Zm.T) / 2)
        print(f"{t:3d} {cl:5s} rho={rho:.3f} sv={sv.round(3)} minEigB2={np.linalg.eigvalsh(B[2:,2:]).min():.2e} "
              f"LMI1={c1:.1e} LMI2={c2:.1e} BT={f:.7f} WC={wc:.7f} gap={f-wc:.1e}", flush=True)
