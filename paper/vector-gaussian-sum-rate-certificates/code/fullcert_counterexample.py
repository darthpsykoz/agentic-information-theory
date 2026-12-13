"""Numerical counterexample to the generalized-certificate conjecture (Claim 8 of
2026-12-13-claude-opus-5-5-referee.md), see Claim 9 of 2026-12-13-claude-opus-5-5-full-certificate.md.

Part 1  abstract normalised KKT data (found by Nelder-Mead over extreme points of the KKT spectrahedron, seed 3,
        sigma cap 0.999): kappa* < 1 with the FULL multiplier M'; robust under L -> (1-eps) L (which makes M > 0)
        and confirmed by Clarabel and SCS (min t > 0 in the absolute-slack form).
Part 2  realisation as a source instance: B_k = b v_k v_k^T (v_k spans ker M_k), Sigma = (E^{-1} - B)^{-1},
        D_k = E_kk + tau w_k w_k^T (w_k spans ker L_k).  Then (L, M) are KKT multipliers at B, the instance is in
        D3, both precisions are singular, B appears to be a global minimiser (DCA multistart; every apparent
        improvement violates the constraints at solver tolerance and disappears after a feasibility repair),
        and the generalized certificate is infeasible over ALL multipliers at B (min t > 0).
Usage: python3 fullcert_counterexample.py
"""
import sys, warnings
import numpy as np, cvxpy as cp
warnings.filterwarnings('ignore')
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bt_sumrate import dca, classify, sumrate
from fullcert_stress import kappa

C = np.array([[0.9931018653859428, 0.0], [0.0, 0.5827512329969295]])
L1 = np.array([[0.3232458454122439, -0.24016761868919717], [-0.24016761868919717, 0.17844153565373425]])
L2 = np.array([[0.671569951233976, 0.23002195393995786], [0.23002195393995786, 0.07878568604527023]])
I2 = np.eye(2); O = np.zeros((2, 2))
E = np.block([[I2, C], [C.T, I2]]); P = np.linalg.inv(E)
eig = lambda X: np.linalg.eigvalsh((X + X.T) / 2)

def cert_t(L1, L2, solver, full=True):
    M1 = I2 - L1 - C @ L2 @ C.T; M2 = I2 - L2 - C.T @ L1 @ C; V = L1 @ C + C @ L2 - C
    X = cp.Variable((2, 2)) if full else O
    G1 = cp.Variable((2, 2), symmetric=True); G2 = cp.Variable((2, 2), symmetric=True); t = cp.Variable()
    cons = [cp.bmat([[M1, X], [X.T, M2]]) >> 0, cp.bmat([[I2 - G1, C], [C.T, I2 - G2]]) + t * np.eye(4) >> 0,
            cp.bmat([[G1, V + X], [(V + X).T, G2]]) + t * np.eye(4) >> 0]
    pr = cp.Problem(cp.Minimize(t), cons)
    pr.solve(solver=solver, **({'eps': 1e-10, 'max_iters': 200000} if solver == cp.SCS else {}))
    return t.value

print('Part 1: sigma =', np.diag(C), ' eig L1', eig(L1), ' eig L2', eig(L2))
print('        eig M1', eig(I2 - L1 - C @ L2 @ C.T), ' eig M2', eig(I2 - L2 - C.T @ L1 @ C))
for eps in [0, 1e-6, 1e-3, 1e-2]:
    a1, a2 = (1 - eps) * L1, (1 - eps) * L2
    print(f'  eps={eps:g}: kappa* full M = {kappa(C, a1, a2)}, block-diagonal M = {kappa(C, a1, a2, full=False)}')
a1, a2 = (1 - 1e-3) * L1, (1 - 1e-3) * L2
print(f'  eps=1e-3 absolute-slack min t: Clarabel {cert_t(a1, a2, cp.CLARABEL):.6f}, SCS {cert_t(a1, a2, cp.SCS):.6f} (>0 = infeasible)')

M1 = I2 - L1 - C @ L2 @ C.T; M2 = I2 - L2 - C.T @ L1 @ C
v1 = np.linalg.eigh(M1)[1][:, 0]; v2 = np.linalg.eigh(M2)[1][:, 0]; w1 = np.linalg.eigh(L1)[1][:, 0]; w2 = np.linalg.eigh(L2)[1][:, 0]
rng = np.random.default_rng(1)
for b, tau in [(0.3, 0.3), (0.05, 0.3)]:
    B = np.zeros((4, 4)); B[:2, :2] = b * np.outer(v1, v1); B[2:, 2:] = b * np.outer(v2, v2)
    S = np.linalg.inv(P - B); S = (S + S.T) / 2; A = np.linalg.inv(S)
    D1 = E[:2, :2] + tau * np.outer(w1, w1); D2 = E[2:, 2:] + tau * np.outer(w2, w2)
    fB = sumrate(S, B)
    best = None
    for k in range(150):
        X = rng.standard_normal((4, 4))
        try: Bo, f = dca(S, 2, D1, D2, X @ X.T, iters=500, tol=1e-13)
        except Exception: continue
        if best is None or f < best[1]: best = (Bo, f)
    Bo, f = best
    rep = []
    for g in [1e-9, 1e-7, 1e-5]:   # feasibility repair of the DCA point: add g I to the precision
        Ef = np.linalg.inv(A + Bo + g * np.eye(4))
        rep.append((g, max(eig(Ef[:2, :2] - D1).max(), eig(Ef[2:, 2:] - D2).max()), fB - sumrate(S, Bo + g * np.eye(4))))
    res = {}
    for solver in (cp.CLARABEL, cp.SCS):
        Lv1 = cp.Variable((2, 2), PSD=True); Lv2 = cp.Variable((2, 2), PSD=True); Mf = cp.Variable((4, 4), PSD=True)
        G1 = cp.Variable((2, 2), symmetric=True); G2 = cp.Variable((2, 2), symmetric=True); t = cp.Variable()
        L = cp.bmat([[Lv1, O], [O, Lv2]]); G = cp.bmat([[G1, O], [O, G2]]); ELE = E @ L @ E; tol = 1e-8
        cons = [ELE[:2, :2] + Mf[:2, :2] == I2, ELE[2:, 2:] + Mf[2:, 2:] == I2,
                cp.trace(Lv1 @ (D1 - E[:2, :2])) <= tol, cp.trace(Lv2 @ (D2 - E[2:, 2:])) <= tol, cp.trace(Mf @ B) <= tol,
                E - G + t * np.eye(4) >> 0, ELE + Mf - E + G + t * np.eye(4) >> 0]
        pr = cp.Problem(cp.Minimize(t), cons)
        pr.solve(solver=solver, **({'eps': 1e-10, 'max_iters': 200000} if solver == cp.SCS else {}))
        res[str(solver)] = t.value
    print(f'Part 2 b={b} tau={tau}: class={classify(S, 2, D1, D2)}, eig B1={eig(B[:2, :2]).round(6)}, eig B2={eig(B[2:, 2:]).round(6)}, '
          f'f(B)={fB:.10f}, best DCA={f:.10f} (|Bo-B|={np.abs(Bo - B).max():.1e}); repaired DCA point '
          + '; '.join(f'g={g:g}: max constr eig {v:.1e}, f(B)-value {d:.1e}' for g, v, d in rep)
          + f'; certificate min t over all multipliers: {res}')
