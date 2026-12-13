"""Referee check (2026-12-13): the obstruction of Claim 6 of
2026-12-12-claude-opus-5-5-rank-one-sumrate.md disappears if the multiplier of the
constraint Y <= Sigma in the Wang-Chen (2014, Thm 5, alpha=(1,1)) program is taken as
W = P M' P with M' a FULL PSD matrix (M' B = 0, bd(M') = M), not a block-diagonal M.
The Claim 1 certificate proof goes through verbatim with M' (complementarity needs only
M'B = 0; the H-stationarity needs only bd(M') = M).

Part 1  abstract KKT data as in kkt_random.py (normalised, C diagonal), d = 2, 3:
        min t s.t. G >= 0 block diag, E - G + tI >= 0, ELE + M' - E + G + tI >= 0,
        with M' = [[M1, X], [X^T, M2]] >= 0 (X free) versus X = 0.  t* < 0 = strictly feasible.
Part 2  the d3_scan.py seed-9 instance (trial 9) that the attempt reports as a
        "solver failure at a near-zero-rate point": its rate is 0.786 nats, the
        block-diagonal certificate is robustly infeasible, the full-M one is feasible,
        and the WC bound at the resulting Z matches the Gaussian sum rate.
Usage: python3 referee_fullM.py
"""
import sys, numpy as np, cvxpy as cp, warnings
warnings.filterwarnings('ignore')

def tstar_abstract(d, s, L1, L2, M1, M2, full):
    C = np.diag(s); I = np.eye(d); O = np.zeros((d, d))
    E = np.block([[I, C], [C, I]]); L = np.block([[L1, O], [O, L2]])
    X = cp.Variable((d, d)) if full else O
    M = cp.bmat([[M1, X], [X.T if full else O, M2]])
    G1 = cp.Variable((d, d), symmetric=True); G2 = cp.Variable((d, d), symmetric=True); t = cp.Variable()
    G = cp.bmat([[G1, O], [O, G2]])
    cons = [G1 >> 0, G2 >> 0, E - G + t * np.eye(2 * d) >> 0, E @ L @ E + M - E + G + t * np.eye(2 * d) >> 0]
    if full: cons.append(M >> 0)
    cp.Problem(cp.Minimize(t), cons).solve(solver=cp.CLARABEL)
    return t.value

for d, seed, N in ((2, 2, 3000), (3, 3, 3000)):
    rng = np.random.default_rng(seed)
    valid = bad_bd = bad_full = 0; worst = -9
    for k in range(N):
        s = rng.uniform(0, 1, d)
        def rM(k):
            if k == 0: return np.zeros((d, d))
            v = rng.standard_normal((d, k)); return rng.uniform(0, 1.5) * v @ v.T / np.trace(v @ v.T)
        k1 = int(rng.integers(0, d + 1)); k2 = int(rng.integers(0, d + 1))
        M1, M2 = rM(k1), rM(k2)
        w = 1 - np.outer(s**2, s**2); so = np.outer(s, s)
        L1 = (np.diag(1 - s**2) - M1 + so * M2) / w; L2 = (np.diag(1 - s**2) - M2 + so * M1) / w
        if min(np.linalg.eigvalsh(L1).min(), np.linalg.eigvalsh(L2).min()) < 0: continue
        valid += 1
        if tstar_abstract(d, s, L1, L2, M1, M2, False) > 1e-7:
            bad_bd += 1
            tf = tstar_abstract(d, s, L1, L2, M1, M2, True); worst = max(worst, tf)
            bad_full += tf > 1e-7
    print(f"Part 1 d={d} seed={seed}: valid KKT samples={valid}, block-diag-M certificate infeasible={bad_bd}, "
          f"full-M certificate infeasible={bad_full}, worst full-M t*={worst:.2e}")

# ---------------- Part 2 ----------------
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bt_sumrate import bt_sumrate, classify, dca           # attempt's code, used only to regenerate the instance
from lifting import lifting
rng = np.random.default_rng(9); d1 = 2
for trial in range(10):
    Gm = rng.standard_normal((4, 4)); S = Gm @ Gm.T + 0.1 * np.eye(4)
    def rD(Skk):
        Q = np.linalg.qr(rng.standard_normal((2, 2)))[0]; lam = rng.uniform(0.02, 1.0, 2)
        Sh = np.linalg.cholesky(Skk); return Sh @ Q @ np.diag(lam) @ Q.T @ Sh.T
    D1 = rD(S[:2, :2]); D2 = rD(S[2:, 2:])
    if classify(S, d1, D1, D2) != 'D3': continue
    B, f = bt_sumrate(S, d1, D1, D2, starts=6, rng=rng)
A = np.linalg.inv(S); E = np.linalg.inv(A + B); E = (E + E.T) / 2; P = A + B
print(f"Part 2 instance: class={classify(S, d1, D1, D2)}, Gaussian sum rate={f:.7f} nats, "
      f"eig B1={np.linalg.eigvalsh(B[:2,:2]).round(9)}, eig B2={np.linalg.eigvalsh(B[2:,2:]).round(9)}")
r2 = np.random.default_rng(123); vals = []
for k in range(60):
    X = r2.standard_normal((4, 4))
    try: vals.append(dca(S, d1, D1, D2, X @ X.T)[1])
    except Exception: pass
print(f"  60 extra DCA starts: min value {min(vals):.9f} (all within {max(vals)-min(vals):.1e})")
O = np.zeros((2, 2)); res = {}
for full in (False, True):
    L1 = cp.Variable((2, 2), PSD=True); L2 = cp.Variable((2, 2), PSD=True); L = cp.bmat([[L1, O], [O, L2]])
    if full: M = cp.Variable((4, 4), PSD=True)
    else:
        M1 = cp.Variable((2, 2), PSD=True); M2 = cp.Variable((2, 2), PSD=True); M = cp.bmat([[M1, O], [O, M2]])
    G1 = cp.Variable((2, 2), PSD=True); G2 = cp.Variable((2, 2), PSD=True); t = cp.Variable(); G = cp.bmat([[G1, O], [O, G2]])
    ELE = E @ L @ E; tol = 1e-6
    cons = [ELE[:2, :2] + M[:2, :2] == E[:2, :2], ELE[2:, 2:] + M[2:, 2:] == E[2:, 2:],
            cp.trace(L1 @ (D1 - E[:2, :2])) <= tol, cp.trace(L2 @ (D2 - E[2:, 2:])) <= tol, cp.trace(M @ B) <= tol,
            E - G + t * np.eye(4) >> 0, ELE + M - E + G + t * np.eye(4) >> 0]
    pr = cp.Problem(cp.Minimize(t), cons); pr.solve(solver=cp.CLARABEL)
    res[full] = (t.value, G.value, M.value)
    print(f"  {'full PSD M' if full else 'block-diag M'}: status={pr.status}, t*={t.value:.4f}"
          + (f", |M'_12|={np.linalg.norm(M.value[:2, 2:]):.3f}" if full else ""))
# WC bound at the Z of the full-M certificate (shrink G slightly to keep G < E strictly)
from lifting import wc_bound, Z_from_G
Gf = res[True][1]; Gf = (Gf + Gf.T) / 2
Zf = Z_from_G(S, B, 0.98 * Gf)
print(f"  WC bound at full-M certificate Z (cond {np.linalg.cond(Zf):.0e}): {wc_bound(S, d1, D1, D2, Zf):.7f}  vs BT {f:.7f}")
