"""Numerical checks for 2026-12-13-claude-opus-5-5-full-certificate.md (vector-scalar theorem, d2 = 1).

Normalised coordinates: E = [[I, C], [C^T, 1]], C = sigma*e (column), KKT data
  L1 >= 0, l2 >= 0, M1 = I - L1 - s*l2*e e^T >= 0, m2 = 1 - l2 - s*e^T L1 e >= 0.
V-set  = {Y : Q(Y) = [[I, Y], [Y^T, 1]] >= E L E}   (= c1 + sqrt(m2) M1^{1/2} * unit ball).
Proof route (Claims 3-6): dist(2C, V-set) < 1  ->  explicit certificate
  Y_t = (1-t) Y* + t c1,  W = Y_t - C,  h = (1 + s - |W|^2)/2,
  F = [[s/h e e^T, C], [C^T, h]],  G = E - F,  M' = Q(Y_t) - E L E.
Checks: G > 0, E - G >= 0, E L E + M' - E + G >= 0, M' >= 0, bd(M') = M.

Part A  abstract KKT data (extreme points of the KKT spectrahedron and mixtures), d1 = 2..4.
        Also compares dist(2C, V-set) with the analytic bound max(sigma, sqrt(A+^2 + B+^2)).
Part B  end-to-end: random Sigma (d1 = 2,3; d2 = 1), D1, D2; Gaussian sum-rate optimum by DCA
        (bt_sumrate.py), multipliers by SDP, certificate built as above in original coordinates,
        Wang-Chen 2014 Thm 5 certificate residuals (Claim 1 of the rank-one attempt, full M').
Part C  as Part B, but D1 = E11 + rank-one slack, D2 = E22 from a rank-one encoder-1 test channel;
        this produces D3 instances whose optimum has B2 = 0, B1 singular and D2 active (outside the
        rank-one theorem of 2026-12-12-claude-opus-5-5-rank-one-sumrate.md). Classes prefixed 'C:'.
Usage: python3 fullcert_vs_verify.py SEED NA NB
"""
import sys, warnings
import numpy as np, cvxpy as cp
warnings.filterwarnings('ignore')
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bt_sumrate import bt_sumrate, classify

mine = lambda X: np.linalg.eigvalsh((X + X.T) / 2).min()
def msqrt(X):
    w, U = np.linalg.eigh((X + X.T) / 2); return U @ np.diag(np.sqrt(np.maximum(w, 0))) @ U.T

def kkt_extreme(C, rng):
    """random extreme point (or mixture of two) of {L1, l2 >= 0, M1 >= 0, m2 >= 0}"""
    d1 = C.shape[0]
    def ext():
        A = rng.standard_normal((d1, d1)); A = A + A.T; b = rng.standard_normal()
        L1 = cp.Variable((d1, d1), PSD=True); l2 = cp.Variable(nonneg=True)
        cons = [np.eye(d1) - L1 - l2 * (C @ C.T) >> 0, 1 - l2 - C[:, 0] @ L1 @ C[:, 0] >= 0]
        cp.Problem(cp.Maximize(cp.trace(A @ L1) + b * l2), cons).solve(solver=cp.CLARABEL)
        return (L1.value + L1.value.T) / 2, float(l2.value)
    L1, l2 = ext()
    if rng.uniform() < 0.3:
        L1b, l2b = ext(); a = rng.uniform(); L1, l2 = a * L1 + (1 - a) * L1b, a * l2 + (1 - a) * l2b
    return L1, l2

def certificate(C, L1, l2):
    """normalised data -> (dist, G, Mfull, Y) ; C column vector (d1 x 1)"""
    d1 = C.shape[0]; c = C[:, 0]; s = c @ c
    M1 = np.eye(d1) - L1 - l2 * np.outer(c, c); m2 = 1 - l2 - c @ L1 @ c
    c1 = (L1 @ c + l2 * c)
    z = cp.Variable(d1)                     # X = sqrt(m2) M1^{1/2} z, |z| <= 1  <=>  [[M1, X], [X^T, m2]] >= 0
    R = np.sqrt(max(m2, 0)) * msqrt(M1)
    pr = cp.Problem(cp.Minimize(cp.norm(2 * c - c1 - R @ z)), [cp.norm(z) <= 1])
    pr.solve(solver=cp.CLARABEL)
    Ystar = c1 + R @ z.value
    dist = pr.value                         # move slightly towards c1 (|c1| < 1, Claim 5) for strictness
    theta = min(0.5, 0.5 * (1 - dist) / max(np.linalg.norm(c1 - 2 * c) - dist, 1e-12))
    Y = (1 - theta) * Ystar + theta * c1
    Wv = Y - c; h = (1 + s - Wv @ Wv) / 2
    E = np.block([[np.eye(d1), C], [C.T, np.ones((1, 1))]])
    F = np.block([[np.outer(c, c) / h, C], [C.T, np.array([[h]])]])     # F1 = (s/h) e e^T
    G = E - F
    L = np.zeros((d1 + 1, d1 + 1)); L[:d1, :d1] = L1; L[d1, d1] = l2
    Q = np.block([[np.eye(d1), Y[:, None]], [Y[None, :], np.ones((1, 1))]])
    Mfull = Q - E @ L @ E
    return pr.value, G, Mfull, E, L, M1, m2, Y, np.linalg.norm(Y), np.linalg.norm(Y - 2 * c)

def analytic_bound(s, l1, l2):
    sig = np.sqrt(s); x2 = 1 - l1 - s * l2; y = np.sqrt(max(1 - l2 - s * l1, 0))
    if x2 <= 1e-15: return sig
    x = np.sqrt(x2); A = sig * (2 - l1 - l2) - x * y
    B = max(sig * x - y, 0) * np.sqrt(l1 / (x2 + l1)) if l1 > 0 else 0
    return max(sig, np.sqrt(max(A, 0) ** 2 + B ** 2))

if __name__ == '__main__':
    seed = int(sys.argv[1]); NA = int(sys.argv[2]); NB = int(sys.argv[3])
    rng = np.random.default_rng(seed)
    # ---------------- Part A ----------------
    worst = dict(dist=0, gap=-9, Gmin=9, EG=9, NG=9, Mf=9, bdM=0, both_sing=0)
    for k in range(NA):
        d1 = int(rng.integers(2, 5))
        e = rng.standard_normal(d1); e /= np.linalg.norm(e)
        sig = rng.uniform() ** rng.choice([1, 0.2, 0.03]); C = (sig * e)[:, None]
        L1, l2 = kkt_extreme(C, rng)
        dist, G, Mf, E, L, M1, m2, Y, nY, nY2 = certificate(C, L1, l2)
        bnd = analytic_bound(sig ** 2, e @ L1 @ e, l2)
        worst['dist'] = max(worst['dist'], dist); worst['gap'] = max(worst['gap'], dist - bnd)
        worst['Gmin'] = min(worst['Gmin'], mine(G)); worst['EG'] = min(worst['EG'], mine(E - G))
        worst['NG'] = min(worst['NG'], mine(E @ L @ E + Mf - E + G)); worst['Mf'] = min(worst['Mf'], mine(Mf))
        M = np.zeros_like(Mf); M[:d1, :d1] = M1; M[d1, d1] = m2
        Md = Mf.copy(); Md[:d1, d1:] = 0; Md[d1:, :d1] = 0
        worst['bdM'] = max(worst['bdM'], np.abs(Md - M).max())
        worst['both_sing'] += int(mine(M1) > -1e-9 and np.linalg.matrix_rank(M1, 1e-7) > 0 and m2 > 1e-7)
    print(f"Part A ({NA} abstract samples, d1=2..4, d2=1): max dist(2C,V)={worst['dist']:.6f} (<1 needed); "
          f"max(dist - analytic bound)={worst['gap']:.2e} (<=0 expected); "
          f"min eig G={worst['Gmin']:.2e}, E-G={worst['EG']:.2e}, ELE+M'-E+G={worst['NG']:.2e}, M'={worst['Mf']:.2e}; "
          f"max|bd(M')-M|={worst['bdM']:.1e}; samples with M1 != 0 and m2 > 0: {worst['both_sing']}")
    # ---------------- Part B ----------------
    cnt = {}; res = []
    for trial in range(2 * NB):
        d1 = int(rng.choice([2, 3])); n = d1 + 1
        Gm = rng.standard_normal((n, n)); S = Gm @ Gm.T + 0.1 * np.eye(n)
        if trial < NB:      # Part B: random targets
            def rD(Skk):
                k = Skk.shape[0]; Q = np.linalg.qr(rng.standard_normal((k, k)))[0]; lam = rng.uniform(0.02, 1.0, k)
                Sh = np.linalg.cholesky(Skk); return Sh @ Q @ np.diag(lam) @ Q.T @ Sh.T
            D1 = rD(S[:d1, :d1]); D2 = rD(S[d1:, d1:]); tag = ''
        else:               # Part C: targets built from a rank-one encoder-1 test channel (aims at B2 = 0, B1 singular)
            v = rng.standard_normal(d1); Bt = np.zeros((n, n)); Bt[:d1, :d1] = rng.uniform(0.05, 3) * np.outer(v, v)
            Et = np.linalg.inv(np.linalg.inv(S) + Bt); w = rng.standard_normal(d1)
            D1 = Et[:d1, :d1] + rng.uniform(0, 1) * np.outer(w, w); D2 = Et[d1:, d1:].copy(); tag = 'C:'
        cl = tag + classify(S, d1, D1, D2); cnt[cl] = cnt.get(cl, 0) + 1
        out = bt_sumrate(S, d1, D1, D2, starts=6, rng=rng)
        if out is None: continue
        B, f = out
        A = np.linalg.inv(S); P = A + B; E = np.linalg.inv(P); E = (E + E.T) / 2
        L1v = cp.Variable((d1, d1), PSD=True); l2v = cp.Variable(nonneg=True)
        M1v = cp.Variable((d1, d1), PSD=True); m2v = cp.Variable(nonneg=True)
        Lb = cp.bmat([[L1v, np.zeros((d1, 1))], [np.zeros((1, d1)), cp.reshape(l2v, (1, 1))]])
        ELE = E @ Lb @ E; tol = 1e-7
        cons = [ELE[:d1, :d1] + M1v == E[:d1, :d1], ELE[d1:, d1:] + m2v == E[d1:, d1:],
                cp.trace(L1v @ (D1 - E[:d1, :d1])) <= tol, l2v * (D2[0, 0] - E[d1, d1]) <= tol,
                cp.trace(M1v @ B[:d1, :d1]) <= tol, m2v * B[d1, d1] <= tol]
        pr = cp.Problem(cp.Minimize(0), cons); pr.solve(solver=cp.CLARABEL)
        if pr.status not in ('optimal', 'optimal_inaccurate'): continue
        L = np.zeros((n, n)); L[:d1, :d1] = L1v.value; L[d1, d1] = l2v.value
        Mb = np.zeros((n, n)); Mb[:d1, :d1] = M1v.value; Mb[d1, d1] = m2v.value
        # normalise: T = diag(E11^{-1/2}, E22^{-1/2})
        T = np.zeros((n, n)); T[:d1, :d1] = np.linalg.inv(msqrt(E[:d1, :d1])); T[d1, d1] = E[d1, d1] ** -0.5
        Ti = np.linalg.inv(T)
        En = T @ E @ T.T; Cn = En[:d1, d1:]; Ln = Ti.T @ L @ Ti
        dist, Gn, Mfn, _, _, _, _, _, _, _ = certificate(Cn, Ln[:d1, :d1], Ln[d1, d1])
        eta = 1e-3                                       # G = (1-eta) G0 makes E - G > 0 (limit argument, Claim 1)
        G0 = Ti @ Gn @ Ti.T; G = (1 - eta) * G0; Mf = Ti @ Mfn @ Ti.T
        Np = E @ L @ E + Mf - E
        Zi = np.linalg.inv(G) - P                        # Z^{-1}; must be > 0, A + Z^{-1} block diagonal
        Kinv = A + Zi
        Lam = np.linalg.inv(G) @ (Np + G) @ np.linalg.inv(G)
        Wm = P @ Mf @ P
        bdres = max(np.abs(Mf[:d1, :d1] - Mb[:d1, :d1]).max(), abs(Mf[d1, d1] - Mb[d1, d1]))
        sing = (np.linalg.eigvalsh(B[:d1, :d1]).min() < 1e-7, B[d1, d1] < 1e-7)
        nB2 = B[d1, d1] < 1e-7 and np.linalg.eigvalsh(B[:d1, :d1]).min() < 1e-7 and l2v.value > 1e-6
        res.append((cl, f, dist, mine(G), mine(E - G), mine(Zi), np.abs(Kinv[:d1, d1:]).max(), mine(Lam), mine(Wm),
                    np.abs(Mf @ B).max(), bdres, sing, nB2, mine(G0 + Np)))
    print('Part B/C class counts:', cnt)
    for cl in sorted(set(r[0] for r in res)):
        R = [r for r in res if r[0] == cl]
        print(f"  {cl}: n={len(R)}, both B_k singular: {sum(r[11][0] and r[11][1] for r in R)}, "
              f"max dist={max(r[2] for r in R):.4f}, min eig G={min(r[3] for r in R):.1e}, "
              f"E-G={min(r[4] for r in R):.1e}, Z^-1={min(r[5] for r in R):.1e}, "
              f"max|(A+Z^-1)_12|={max(r[6] for r in R):.1e}, min eig Lambda(eta)={min(r[7] for r in R):.1e}, "
              f"W={min(r[8] for r in R):.1e}, max|M'B|={max(r[9] for r in R):.1e}, max|bd M'-M|={max(r[10] for r in R):.1e}, "
              f"min eig(N'+G0)={min(r[13] for r in R):.1e}, B2=0 & B1 singular & l2>0: {sum(r[12] for r in R)}")
