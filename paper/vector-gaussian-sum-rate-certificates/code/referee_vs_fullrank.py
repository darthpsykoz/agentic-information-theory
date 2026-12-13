"""Referee check (2026-12-13-claude-opus-5-5-referee-vector-scalar.md) of Claim 9 of
2026-12-13-claude-opus-5-5-full-certificate.md: for full-rank C in d = (2,2) the full-multiplier certificate can fail.
Data (C, L1, L2) copied from code/fullcert_counterexample.py; everything else is the referee's own formulation.

Certificate in the sandwich form (Claim 1 of the attempt, re-derived by the referee):
   exists Y (2x2), F (4x4 sym):  Q(Y) - E L E >= 0,  F >= 0,  F_12 = C,  F_kk <= (1-t) I,  Q(Y) - F >= 0.
 (a) t* = max t  (certificate with G0 > 0 exists iff t* > 0; -inf = SDP infeasible for every t);
 (b) s* = min s with every LMI relaxed by -s I (closed relaxation incl. G0 >= 0 is infeasible iff s* > 0).
Then the realised source instance (B_k = b v_k v_k^T, Sigma = (E^{-1} - B)^{-1}, D_k = E_kk + tau w_k w_k^T):
 (c) KKT check of (L, M) at B, (d) referee DCA multistart for the Gaussian optimum,
 (e) s* over ALL multipliers (L, M') satisfying the KKT + complementarity conditions at B.
Usage: python3 referee_vs_fullrank.py SEED STARTS
"""
import sys, warnings
import numpy as np, cvxpy as cp
warnings.filterwarnings('ignore')

C = np.array([[0.9931018653859428, 0.0], [0.0, 0.5827512329969295]])
L1 = np.array([[0.3232458454122439, -0.24016761868919717], [-0.24016761868919717, 0.17844153565373425]])
L2 = np.array([[0.671569951233976, 0.23002195393995786], [0.23002195393995786, 0.07878568604527023]])
I2 = np.eye(2); O2 = np.zeros((2, 2)); I4 = np.eye(4)
E = np.block([[I2, C], [C.T, I2]])
sym = lambda X: (X + X.T) / 2
eig = lambda X: np.linalg.eigvalsh(sym(X))

def sandwich(L, mode, solver=cp.CLARABEL):
    Y = cp.Variable((2, 2)); F = cp.Variable((4, 4), symmetric=True); t = cp.Variable()
    Q = cp.bmat([[I2, Y], [Y.T, I2]]); ELE = E @ L @ E
    if mode == 'max_t':
        cons = [Q - ELE >> 0, F >> 0, F[:2, 2:] == C, (1 - t) * I2 - F[:2, :2] >> 0, (1 - t) * I2 - F[2:, 2:] >> 0, Q - F >> 0]
        pr = cp.Problem(cp.Maximize(t), cons + [t <= 1])
    else:
        cons = [Q - ELE + t * I4 >> 0, F + t * I4 >> 0, F[:2, 2:] == C, I2 - F[:2, :2] + t * I2 >> 0,
                I2 - F[2:, 2:] + t * I2 >> 0, Q - F + t * I4 >> 0]
        pr = cp.Problem(cp.Minimize(t), cons)
    pr.solve(solver=solver, **({'eps': 1e-10, 'max_iters': 200000} if solver == cp.SCS else {}))
    return float(t.value) if t.value is not None else -np.inf if pr.status.startswith('infeasible') else np.nan

def blockL(a, b): return np.block([[a, O2], [O2, b]])

if __name__ == '__main__':
    seed, STARTS = int(sys.argv[1]), int(sys.argv[2]); rng = np.random.default_rng(seed)
    M1 = I2 - L1 - C @ L2 @ C.T; M2 = I2 - L2 - C.T @ L1 @ C
    print('KKT data: eig L1', eig(L1), 'eig L2', eig(L2), 'eig M1', eig(M1), 'eig M2', eig(M2))
    for eps in (0, 1e-3, 1e-2):
        L = blockL((1 - eps) * L1, (1 - eps) * L2)
        print(f'  eps={eps:g}: (a) t*={sandwich(L, "max_t"):+.6f}   (b) s* Clarabel={sandwich(L, "min_s"):+.6f}, '
              f'SCS={sandwich(L, "min_s", cp.SCS):+.6f}')
    # ---- realised instance ----
    v1 = np.linalg.eigh(M1)[1][:, 0]; v2 = np.linalg.eigh(M2)[1][:, 0]
    w1 = np.linalg.eigh(L1)[1][:, 0]; w2 = np.linalg.eigh(L2)[1][:, 0]
    b = tau = 0.3
    B = np.zeros((4, 4)); B[:2, :2] = b * np.outer(v1, v1); B[2:, 2:] = b * np.outer(v2, v2)
    S = sym(np.linalg.inv(np.linalg.inv(E) - B)); A = np.linalg.inv(S)
    D1 = E[:2, :2] + tau * np.outer(w1, w1); D2 = E[2:, 2:] + tau * np.outer(w2, w2)
    f = lambda Bm: np.linalg.slogdet(S)[1] + np.linalg.slogdet(A + Bm)[1]
    L = blockL(L1, L2); M = blockL(M1, M2); Ec = np.linalg.inv(A + B)
    print(f'(c) instance: eig Sigma {eig(S).round(4)}; |E(B)-E|={np.abs(Ec - E).max():.1e}; '
          f'|bd(ELE)+M-I|={np.abs(np.block([[(E@L@E)[:2,:2]+M1-I2, O2],[O2,(E@L@E)[2:,2:]+M2-I2]])).max():.1e}; '
          f'tr L(D-E)={np.trace(L1 @ (D1 - I2)) + np.trace(L2 @ (D2 - I2)):.1e}; |MB|={np.abs(M @ B).max():.1e}; '
          f'2 x sum rate f(B)={f(B):.10f}')
    # Wang-Chen 2013 classes
    S11, S12, S21, S22 = S[:2, :2], S[:2, 2:], S[2:, :2], S[2:, 2:]
    i1, i2 = np.linalg.inv(S11), np.linalg.inv(S22)
    p1 = S22 - S21 @ i1 @ (S11 - D1) @ i1 @ S12; p2 = S11 - S12 @ i2 @ (S22 - D2) @ i2 @ S21
    print(f'    eig(phi1(D1) - D2) = {eig(p1 - D2).round(5)}, eig(phi2(D2) - D1) = {eig(p2 - D1).round(5)} '
          f'(D3 iff neither both-positive nor one side <= 0)')
    # (d) referee DCA
    Bv1 = cp.Variable((2, 2), PSD=True); Bv2 = cp.Variable((2, 2), PSD=True)
    Bv = cp.bmat([[Bv1, O2], [O2, Bv2]]); P = A + Bv; Wp = cp.Parameter((4, 4), symmetric=True)
    J1 = np.vstack([I2, O2]); J2 = np.vstack([O2, I2])
    pr = cp.Problem(cp.Minimize(cp.trace(Wp @ Bv)), [cp.bmat([[D1, J1.T], [J1, P]]) >> 0, cp.bmat([[D2, J2.T], [J2, P]]) >> 0])
    best = np.inf; bestB = None
    for k in range(STARTS):
        X = rng.standard_normal((4, 4)); Wp.value = sym(X @ X.T); fo = np.inf
        for it in range(2000):
            pr.solve(solver=cp.CLARABEL); Bc = sym(Bv.value)
            # feasibility repair: smallest g with E(Bc + g I) feasible to 1e-12
            g = 0.0
            while True:
                Ef = np.linalg.inv(A + Bc + g * np.eye(4))
                if max(eig(Ef[:2, :2] - D1).max(), eig(Ef[2:, 2:] - D2).max()) <= 1e-12: break
                g = 1e-10 if g == 0 else 2 * g
            fc = f(Bc + g * np.eye(4))
            if fo - fc < 1e-14: break
            fo = fc; Wp.value = sym(np.linalg.inv(A + Bc))
        if fc < best: best, bestB = fc, Bc
    print(f'(d) referee DCA ({STARTS} starts, feasibility-repaired to 1e-12): best f = {best:.10f}; '
          f'f(B) - best = {f(B) - best:+.2e}; |Bbest - B| = {np.abs(bestB - B).max():.1e}')
    # (e) all multipliers at B
    for solver in (cp.CLARABEL, cp.SCS):
        Lv1 = cp.Variable((2, 2), PSD=True); Lv2 = cp.Variable((2, 2), PSD=True); Mf = cp.Variable((4, 4), PSD=True)
        Y = cp.Variable((2, 2)); F = cp.Variable((4, 4), symmetric=True); t = cp.Variable()
        Lb = cp.bmat([[Lv1, O2], [O2, Lv2]]); ELE = E @ Lb @ E; Q = cp.bmat([[I2, Y], [Y.T, I2]])
        cons = [Mf == Q - ELE, ELE[:2, :2] + Mf[:2, :2] == I2, ELE[2:, 2:] + Mf[2:, 2:] == I2,
                cp.trace(Lv1 @ (D1 - I2)) <= 1e-9, cp.trace(Lv2 @ (D2 - I2)) <= 1e-9, cp.trace(Mf @ B) <= 1e-9,
                F + t * I4 >> 0, F[:2, 2:] == C, I2 - F[:2, :2] + t * I2 >> 0, I2 - F[2:, 2:] + t * I2 >> 0,
                Q - F + t * I4 >> 0]
        p2_ = cp.Problem(cp.Minimize(t), cons)
        p2_.solve(solver=solver, **({'eps': 1e-10, 'max_iters': 200000} if solver == cp.SCS else {}))
        print(f'(e) s* over all KKT multipliers at B ({solver}): {float(t.value):+.6f} (> 0: no certificate, even closed)')
