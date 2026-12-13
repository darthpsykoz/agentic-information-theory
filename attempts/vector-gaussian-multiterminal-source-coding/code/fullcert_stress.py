"""Stress tests for 2026-12-13-claude-opus-5-5-full-certificate.md (normalised coordinates E = [[I, C], [C^T, I]]).

KKT data: L1, L2 >= 0 with M1 = I - L1 - C L2 C^T >= 0, M2 = I - L2 - C^T L1 C >= 0 (the KKT spectrahedron K(C)).
Samples are EXTREME POINTS of K(C) (maximise a random linear functional) or mixtures of two; since the set of
KKT data admitting a certificate is convex (Claim 2), extreme points are the hard cases.

mode 'kappa': kappa* = max k s.t. exists X, G1, G2 with [[M1, X], [X^T, M2]] >= 0, [[I-G1, C], [C^T, I-G2]] >= 0,
              [[G1, kV + X], [., G2]] >= 0,  V = L1 C + C L2 - C.  Conjecture <=> kappa* >= 1 everywhere.
              Also reports kappa* with X = 0 (block-diagonal multiplier, the restricted certificate).
mode 'rank1': rank-one C; dist_op(2C, V-set) (Claim 7) by SDP, and rank of the worst-case dual Gamma.
mode 'lens':  for random C, W: smallest t with R(C/t, W/t) (Gram form, Claim 3) vs max |W +- C|.
Usage: python3 fullcert_stress.py MODE SEED d1 d2 N [rank1C(0/1)]
"""
import sys, warnings
import numpy as np, cvxpy as cp
warnings.filterwarnings('ignore')

def msqrt(X):
    w, U = np.linalg.eigh((X + X.T) / 2); return U @ np.diag(np.sqrt(np.maximum(w, 0))) @ U.T

def solve(pr):
    try: pr.solve(solver=cp.CLARABEL)
    except Exception:
        try: pr.solve(solver=cp.SCS, eps=1e-9)
        except Exception: return False
    return pr.status in ('optimal', 'optimal_inaccurate')

def kappa(C, L1, L2, full=True, cap=50.0):
    d1, d2 = C.shape
    M1 = np.eye(d1) - L1 - C @ L2 @ C.T; M2 = np.eye(d2) - L2 - C.T @ L1 @ C
    V = L1 @ C + C @ L2 - C
    X = cp.Variable((d1, d2)) if full else np.zeros((d1, d2))
    G1 = cp.Variable((d1, d1), symmetric=True); G2 = cp.Variable((d2, d2), symmetric=True); k = cp.Variable()
    W = k * V + X
    pr = cp.Problem(cp.Maximize(k), [cp.bmat([[M1, X], [X.T, M2]]) >> 0,
                                     cp.bmat([[np.eye(d1) - G1, C], [C.T, np.eye(d2) - G2]]) >> 0,
                                     cp.bmat([[G1, W], [W.T, G2]]) >> 0, k <= cap])
    return float(k.value) if solve(pr) and k.value is not None else None

def kkt_extreme(C, rng):
    d1, d2 = C.shape
    def ext():
        a = rng.standard_normal((d1, d1)); b = rng.standard_normal((d2, d2))
        L1 = cp.Variable((d1, d1), PSD=True); L2 = cp.Variable((d2, d2), PSD=True)
        cp.Problem(cp.Maximize(cp.trace((a + a.T) @ L1) + cp.trace((b + b.T) @ L2)),
                   [np.eye(d1) - L1 - C @ L2 @ C.T >> 0, np.eye(d2) - L2 - C.T @ L1 @ C >> 0]).solve(solver=cp.CLARABEL)
        return (L1.value + L1.value.T) / 2, (L2.value + L2.value.T) / 2
    L1, L2 = ext()
    if rng.uniform() < 0.3:
        L1b, L2b = ext(); t = rng.uniform(); L1, L2 = t * L1 + (1 - t) * L1b, t * L2 + (1 - t) * L2b
    return L1, L2

def randC(rng, d1, d2, rank1):
    r = 1 if rank1 else min(d1, d2)
    s = np.sort(rng.uniform(0, 1, r)) ** rng.choice([1, 0.3, 0.05])
    C = np.zeros((d1, d2)); C[np.arange(r), np.arange(r)] = s
    return C

if __name__ == '__main__':
    mode = sys.argv[1]; rng = np.random.default_rng(int(sys.argv[2])); d1 = int(sys.argv[3]); d2 = int(sys.argv[4])
    N = int(sys.argv[5]); rank1 = len(sys.argv) > 6 and sys.argv[6] == '1'
    if mode == 'kappa':
        kf_all, kb_bad, fails, smax = [], 0, 0, 0
        for _ in range(N):
            C = randC(rng, d1, d2, rank1); L1, L2 = kkt_extreme(C, rng)
            kf = kappa(C, L1, L2); kb = kappa(C, L1, L2, full=False)
            if kf is None: fails += 1; continue
            kf_all.append((kf, C.max())); kb_bad += int(kb is not None and kb < 1 - 1e-6)
        kmin = min(kf_all)
        print(f"kappa d=({d1},{d2}) rank1C={rank1} N={N}: solved={len(kf_all)} solver-fail={fails}; "
              f"min full-M kappa*={kmin[0]:.4f} (at sigma_max={kmin[1]:.4f}); #full-M kappa*<1: {sum(k < 1 - 1e-6 for k, _ in kf_all)}; "
              f"#block-diag kappa*<1: {kb_bad}; max sigma sampled={max(c for _, c in kf_all):.4f}")
    elif mode == 'rank1':
        mx, mr, n = 0, 0, 0
        for _ in range(N):
            C = randC(rng, d1, d2, True); L1, L2 = kkt_extreme(C, rng)
            M1 = np.eye(d1) - L1 - C @ L2 @ C.T; M2 = np.eye(d2) - L2 - C.T @ L1 @ C; T = 2 * C - (L1 @ C + C @ L2)
            K = cp.Variable((d1, d2))
            X = msqrt(M1) @ K @ msqrt(M2)
            pr = cp.Problem(cp.Minimize(cp.sigma_max(T - X)), [cp.sigma_max(K) <= 1])
            Gm = cp.Variable((d1, d2))
            pr2 = cp.Problem(cp.Maximize(cp.sum(cp.multiply(Gm, T)) - cp.normNuc(msqrt(M1) @ Gm @ msqrt(M2))), [cp.normNuc(Gm) <= 1])
            if not (solve(pr) and solve(pr2)): continue
            sv = np.linalg.svd(Gm.value, compute_uv=False); n += 1
            mx = max(mx, pr.value); mr = max(mr, sv[1] / sv[0])
        print(f"rank1 d=({d1},{d2}) N={n}: max dist_op(2C, V-set)={mx:.6f} (<1 needed); max sv2/sv1 of worst Gamma={mr:.2e}")
    elif mode == 'lens':
        worst = 0
        for _ in range(N):
            C = randC(rng, d1, d2, rank1); W = rng.standard_normal((d1, d2))
            Kv = cp.Variable((d2, d2), symmetric=True); u = cp.Variable(); Z = np.zeros((d2, d2))
            Gm = np.hstack([C, W]).T @ np.hstack([C, W])
            pr = cp.Problem(cp.Minimize(u), [cp.bmat([[Kv, Z], [Z, u * np.eye(d2) - Kv]]) - Gm >> 0])
            if not solve(pr): continue
            worst = max(worst, np.sqrt(u.value) / max(np.linalg.norm(W + C, 2), np.linalg.norm(W - C, 2)))
        print(f"lens d=({d1},{d2}) rank1C={rank1} N={N}: max (R-threshold / lens-threshold)={worst:.4f} (1 = lens exact)")
