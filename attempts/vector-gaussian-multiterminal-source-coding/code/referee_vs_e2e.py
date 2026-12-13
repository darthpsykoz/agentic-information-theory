"""Referee end-to-end check (2026-12-13-claude-opus-5-5-referee-vector-scalar.md) of the vector-scalar
sum-rate theorem (Claim 6 of 2026-12-13-claude-opus-5-5-full-certificate.md). Independent of the attempt's code.

For random (Sigma, D1, D2), d1 in {2,3,4}, d2 = 1 (rates in nats, objective = 2 x sum rate):
 1. Gaussian BT sum rate: f(B) = log|Sigma| + log|A + B| minimised over B = diag(B1, b2) >= 0 with
    [(A+B)^{-1}]_kk <= D_k, by DCA (linearise the concave log det; each step is an SDP), several starts.
    EVERY DCA endpoint is kept (they are KKT points up to tolerance), not just the best one.
 2. KKT multipliers (L, M) at each endpoint by an SDP minimising the complementarity residual.
 3. The full-multiplier certificate built from the referee's own ellipsoid projection, mapped back to the
    original coordinates; Z = (G^{-1} - P)^{-1} with G = (1-eta) G0.
 4. The Wang-Chen (IEEE T-IT 60(9) 2014, Thm 5, alpha = (1,1)) convex lower-bound program at that Z,
    solved by Clarabel:  min log|Sigma+Z|/|Y+Z| + log|K1|/|H1| + log K2/H2  s.t. 0 <= Y <= Sigma,
    Y_kk <= D_k, block-diagonal H with [[Y+Z, Z], [Z, Z-H]] >= 0.   Expect f(B) - O(eta) <= WC <= f(B).
 5. Adversarial consistency test: if two certified endpoints had different f, the theorem would be false.
Instance families: 'rand' (random targets), 'D3t' (targets from a rank-one encoder-1 test channel, aims at
B2 = 0, B1 singular, D2 active), 'hiCorr' (canonical correlation close to 1), 'nearSing' (one small
generalized eigenvalue 10^-1..10^-2.5 of D1 w.r.t. Sigma_11, D2 within a factor 1.5 of Cov(X2|X1)).
Endpoints violating a distortion constraint by > 1e-7 or with relative complementarity residual > 1e-6
are discarded as non-KKT (solver precision), and counted.
Usage: python3 referee_vs_e2e.py SEED N_PER_FAMILY STARTS
"""
import sys, warnings, time
import numpy as np, cvxpy as cp
warnings.filterwarnings('ignore')

def mine(X): return np.linalg.eigvalsh((X + X.T) / 2).min()
def sym(X): return (X + X.T) / 2
def msqrt(X):
    w, U = np.linalg.eigh(sym(X)); return (U * np.sqrt(np.maximum(w, 0))) @ U.T

def proj_ellipsoid(p, R):
    w, U = np.linalg.eigh(sym(R)); w = np.maximum(w, 0); q = U.T @ p
    big = w > 1e-14 * max(1, w.max()); z0 = np.zeros_like(q); z0[big] = q[big] / w[big]
    if np.linalg.norm(z0) <= 1:
        z = U @ z0; return np.linalg.norm(p - R @ z), z
    nz = lambda mu: np.linalg.norm(w * q / (w ** 2 + mu)); lo, hi = 0.0, 1.0
    while nz(hi) > 1: hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if nz(mid) > 1 else (lo, mid)
    z = U @ (w * q / (w ** 2 + hi)); return np.linalg.norm(p - R @ z), z

def f_of(S, B):
    return np.linalg.slogdet(S)[1] + np.linalg.slogdet(np.linalg.inv(S) + B)[1]

def dca(S, d1, D1, D2, W0, iters=3000):
    n = d1 + 1; A = sym(np.linalg.inv(S))
    B1 = cp.Variable((d1, d1), PSD=True); b2 = cp.Variable(nonneg=True)
    B = cp.bmat([[B1, np.zeros((d1, 1))], [np.zeros((1, d1)), cp.reshape(b2, (1, 1))]])
    P = A + B; J1 = np.vstack([np.eye(d1), np.zeros((1, d1))]); J2 = np.zeros((n, 1)); J2[d1, 0] = 1
    Wp = cp.Parameter((n, n), symmetric=True)
    pr = cp.Problem(cp.Minimize(cp.trace(Wp @ B)),
                    [cp.bmat([[D1, J1.T], [J1, P]]) >> 0, cp.bmat([[D2, J2.T], [J2, P]]) >> 0])
    Wp.value = sym(W0); fold = np.inf
    for it in range(iters):
        pr.solve(solver=cp.CLARABEL)
        Bv = sym(B.value); Bv[:d1, d1:] = 0; Bv[d1:, :d1] = 0
        f = f_of(S, Bv)
        if fold - f < 1e-14: break
        fold = f; Wp.value = sym(np.linalg.inv(A + Bv))
    return Bv, f

def multipliers(E, B, D1, D2, d1):
    L1 = cp.Variable((d1, d1), PSD=True); l2 = cp.Variable(nonneg=True)
    M1 = cp.Variable((d1, d1), PSD=True); m2 = cp.Variable(nonneg=True)
    Lb = cp.bmat([[L1, np.zeros((d1, 1))], [np.zeros((1, d1)), cp.reshape(l2, (1, 1))]])
    ELE = E @ Lb @ E
    res = cp.trace(L1 @ (D1 - E[:d1, :d1])) + l2 * (D2[0, 0] - E[d1, d1]) + cp.trace(M1 @ B[:d1, :d1]) + m2 * B[d1, d1]
    pr = cp.Problem(cp.Minimize(res), [ELE[:d1, :d1] + M1 == E[:d1, :d1], ELE[d1, d1] + m2 == E[d1, d1]])
    pr.solve(solver=cp.CLARABEL)
    if pr.status not in ('optimal', 'optimal_inaccurate'): return None
    L = np.zeros((d1 + 1, d1 + 1)); L[:d1, :d1] = L1.value; L[d1, d1] = l2.value
    M = np.zeros_like(L); M[:d1, :d1] = M1.value; M[d1, d1] = m2.value
    return sym(L), sym(M), pr.value

def certificate_normalised(c, L1, l2):
    d1 = len(c); s = c @ c
    M1 = np.eye(d1) - L1 - l2 * np.outer(c, c); m2 = 1 - l2 - c @ L1 @ c
    c1 = L1 @ c + l2 * c; R = np.sqrt(max(m2, 0)) * msqrt(M1)
    dist, z = proj_ellipsoid(2 * c - c1, R); Ys = c1 + R @ z
    best = None
    for th in np.linspace(0, 1, 401):
        Y = (1 - th) * Ys + th * c1; m = max(np.linalg.norm(Y), np.linalg.norm(Y - 2 * c))
        if best is None or m < best[0]: best = (m, Y)
    Y = best[1]; W = Y - c; h = (1 + s - W @ W) / 2
    E = np.block([[np.eye(d1), c[:, None]], [c[None, :], np.ones((1, 1))]])
    F = np.block([[np.outer(c, c) / h, c[:, None]], [c[None, :], np.array([[h]])]])
    L = np.zeros((d1 + 1, d1 + 1)); L[:d1, :d1] = L1; L[d1, d1] = l2
    Q = np.block([[np.eye(d1), Y[:, None]], [Y[None, :], np.ones((1, 1))]])
    return dist, E - F, Q - E @ L @ E

def wc_value(S, Z, D1, D2, d1):
    n = d1 + 1; A = np.linalg.inv(S); K = np.linalg.inv(A + np.linalg.inv(Z))
    Y = cp.Variable((n, n), symmetric=True); H1 = cp.Variable((d1, d1), symmetric=True); h2 = cp.Variable()
    H = cp.bmat([[H1, np.zeros((d1, 1))], [np.zeros((1, d1)), cp.reshape(h2, (1, 1))]])
    obj = (np.linalg.slogdet(S + Z)[1] - cp.log_det(Y + Z) + np.linalg.slogdet(K[:d1, :d1])[1] - cp.log_det(H1)
           + np.log(K[d1, d1]) - cp.log(h2))
    cons = [Y >> 0, S - Y >> 0, D1 - Y[:d1, :d1] >> 0, D2[0, 0] - Y[d1, d1] >= 0,
            cp.bmat([[Y + Z, Z], [Z, Z - H]]) >> 0]
    pr = cp.Problem(cp.Minimize(obj), cons)
    try: pr.solve(solver=cp.CLARABEL)
    except Exception: return np.nan
    return pr.value if pr.status in ('optimal', 'optimal_inaccurate') else np.nan

def classify(S, d1, D1, D2):
    S11, S12, S21, S22 = S[:d1, :d1], S[:d1, d1:], S[d1:, :d1], S[d1:, d1:]
    i1, i2 = np.linalg.inv(S11), np.linalg.inv(S22)
    p1 = S22 - S21 @ i1 @ (S11 - D1) @ i1 @ S12     # Cov(X2 | U1) when Cov(X1|U1) = D1
    p2 = S11 - S12 @ i2 @ (S22 - D2) @ i2 @ S21
    if mine(p1 - D2) > 1e-9 and mine(p2 - D1) > 1e-9: return 'D0'
    if np.linalg.eigvalsh(sym(p1 - D2)).max() <= 1e-9: return 'D1dom'
    if np.linalg.eigvalsh(sym(p2 - D1)).max() <= 1e-9: return 'D2dom'
    return 'D3'

def instance(rng, fam):
    d1 = int(rng.choice([2, 3, 4])); n = d1 + 1
    if fam == 'hiCorr':
        S11 = rng.standard_normal((d1, d1)); S11 = S11 @ S11.T + 0.05 * np.eye(d1)
        a = rng.standard_normal(d1); rho = 1 - 10 ** -rng.uniform(1, 4)
        v = a @ S11 @ a; nv = v * (1 - rho ** 2) / rho ** 2
        S = np.zeros((n, n)); S[:d1, :d1] = S11; S[:d1, d1] = S11 @ a; S[d1, :d1] = S11 @ a; S[d1, d1] = v + nv
    else:
        G = rng.standard_normal((n, n)); S = G @ G.T + 0.1 * np.eye(n)
    S = sym(S); A = np.linalg.inv(S)
    cov2g1 = 1 / A[d1, d1]
    def rD(Skk, lo=0.02, hi=1.0):
        k = Skk.shape[0]; Q = np.linalg.qr(rng.standard_normal((k, k)))[0]; lam = rng.uniform(lo, hi, k)
        Sh = np.linalg.cholesky(Skk); return sym(Sh @ Q @ np.diag(lam) @ Q.T @ Sh.T)
    if fam in ('rand', 'hiCorr'):
        D1 = rD(S[:d1, :d1]); D2 = rD(S[d1:, d1:])
    elif fam == 'D3t':
        v = rng.standard_normal(d1); Bt = np.zeros((n, n)); Bt[:d1, :d1] = rng.uniform(0.05, 5) * np.outer(v, v)
        Et = np.linalg.inv(A + Bt); w = rng.standard_normal(d1)
        D1 = sym(Et[:d1, :d1] + rng.uniform(0, 1) * np.outer(w, w)); D2 = Et[d1:, d1:].copy() * (1.0 if rng.uniform() < 0.6 else rng.uniform(0.9, 1.0))
    else:  # nearSing
        D1 = rD(S[:d1, :d1], 1e-4, 1.0)
        Q = np.linalg.qr(rng.standard_normal((d1, d1)))[0]; Sh = np.linalg.cholesky(S[:d1, :d1])
        lam = rng.uniform(0.2, 1.0, d1); lam[0] = 10 ** -rng.uniform(1, 2.5)
        D1 = sym(Sh @ Q @ np.diag(lam) @ Q.T @ Sh.T)
        D2 = np.array([[cov2g1 * rng.uniform(0.5, 1.5)]])
    return S, d1, D1, D2

if __name__ == '__main__':
    seed, N, STARTS = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    rng = np.random.default_rng(seed); t0 = time.time()
    stats = {}
    for fam in ('rand', 'D3t', 'hiCorr', 'nearSing'):
        st = dict(n=0, cls={}, nkkt=0, maxdist=0, minG0=9, minEG0=9, minN=9, minMp=9, maxMB=0, maxres=0,
                  wc=[], incons=0, both_sing=0, B2zero_active=0, spread=0)
        for k in range(N):
            S, d1, D1, D2 = instance(rng, fam); n = d1 + 1; A = np.linalg.inv(S)
            cl = classify(S, d1, D1, D2); st['cls'][cl] = st['cls'].get(cl, 0) + 1
            ends = []
            for j in range(STARTS):
                W0 = rng.standard_normal((n, n)); W0 = W0 @ W0.T
                try: ends.append(dca(S, d1, D1, D2, W0))
                except Exception: pass
            if not ends: continue
            st['n'] += 1
            fs = [f for _, f in ends]; fbest = min(fs); st['spread'] = max(st['spread'], max(fs) - fbest)
            certified_f = []
            for B, f in ends:
                E = sym(np.linalg.inv(A + B)); P = A + B
                viol = max(np.linalg.eigvalsh(sym(E[:d1, :d1] - D1)).max(), E[d1, d1] - D2[0, 0])
                if viol > 1e-7: st['notkkt'] = st.get('notkkt', 0) + 1; continue          # solver-infeasible endpoint
                try: mu = multipliers(E, B, D1, D2, d1)
                except Exception: mu = None
                if mu is None: continue
                L, M, res = mu
                res = res / max(1.0, np.trace(L) + np.trace(M))
                if res > 1e-6: st['notkkt'] = st.get('notkkt', 0) + 1; continue      # DCA endpoint not (yet) a KKT point
                st['nkkt'] += 1; st['maxres'] = max(st['maxres'], res)
                T = np.zeros((n, n)); T[:d1, :d1] = np.linalg.inv(msqrt(E[:d1, :d1])); T[d1, d1] = E[d1, d1] ** -0.5
                Ti = np.linalg.inv(T); En = T @ E @ T.T; Ln = Ti.T @ L @ Ti
                dist, G0n, Mpn = certificate_normalised(En[:d1, d1], Ln[:d1, :d1], Ln[d1, d1])
                G0 = Ti @ G0n @ Ti.T; Mp = Ti @ Mpn @ Ti.T
                st['maxdist'] = max(st['maxdist'], dist)
                st['minG0'] = min(st['minG0'], mine(G0n)); st['minEG0'] = min(st['minEG0'], mine(En - G0n))
                st['minN'] = min(st['minN'], mine(E @ L @ E + Mp - E + G0)); st['minMp'] = min(st['minMp'], mine(Mp))
                st['maxMB'] = max(st['maxMB'], np.abs(Mp @ B).max())
                sing1 = mine(B[:d1, :d1]) < 1e-6; sing2 = B[d1, d1] < 1e-6
                st['both_sing'] += int(sing1 and sing2)
                st['B2zero_active'] += int(sing1 and sing2 and L[d1, d1] > 1e-6)
                if dist < 1: certified_f.append(f)
                if f == fbest:
                    # exact (non-limiting) certificate: N'+G0 has a positive margin mu0, so G = (1-eta) G0 with
                    # eta = mu0 / (2 lambda_max(G0)) keeps N'+G >= 0 and G < E strictly (Claim 1 of rank-one attempt)
                    Np = E @ L @ E + Mp - E; mu0 = mine(Np + G0)
                    eta = min(0.5, max(mu0, 0) / (2 * np.linalg.eigvalsh(sym(G0)).max()))
                    G = (1 - eta) * G0; Gi = np.linalg.inv(G); Zi = sym(Gi - P)
                    Lam = Gi @ (Np + G) @ Gi; W = P @ Mp @ P
                    Z = sym(np.linalg.inv(Zi)) if mine(Zi) > 0 else None
                    if Z is not None:
                        statY = -np.linalg.inv(E + Z) + L + W - P @ G @ Lam @ G @ P   # dF/dY + L + W - h'(E)^* Lam
                        statH = np.abs(sym(Lam)[:d1, :d1] - Gi[:d1, :d1]).max() + abs(Lam[d1, d1] - Gi[d1, d1])
                        Kinv = A + Zi
                        comp = abs(np.trace(W @ (S - E))) + abs(np.trace(L[:d1, :d1] @ (D1 - E[:d1, :d1]))) \
                               + abs(L[d1, d1] * (D2[0, 0] - E[d1, d1]))
                        st['wc'].append((cl, eta, mine(Zi), np.abs(Kinv[:d1, d1:]).max(), mine(Lam), mine(W),
                                         np.abs(statY).max() / max(1, np.abs(Lam).max()), statH / max(1, np.abs(Gi).max()),
                                         comp, fbest - wc_value(S, Z, D1, D2, d1) if np.linalg.cond(Z) < 1e4 else np.nan))
                    else:
                        st['wc'].append((cl, eta, mine(Zi)) + (np.nan,) * 7)
            if certified_f and max(certified_f) - min(certified_f) > 1e-5: st['incons'] += 1
        stats[fam] = st
        w = np.array([r[1:] for r in st['wc']], float)
        print(f"[{fam}] instances={st['n']} classes={st['cls']} KKT endpoints certified-tested={st['nkkt']} "
              f"(both B_k singular: {st['both_sing']}, of which l2>0: {st['B2zero_active']}); "
              f"max DCA spread={st['spread']:.2e}; max rel. complementarity residual={st['maxres']:.1e}; endpoints rejected as non-KKT: {st.get('notkkt', 0)}")
        print(f"    max dist(2C,V)={st['maxdist']:.6f}; min eig G0n={st['minG0']:.2e}, En-G0n={st['minEG0']:.1e}, "
              f"ELE+M'-E+G0={st['minN']:.1e}, M'={st['minMp']:.1e}; max|M'B|={st['maxMB']:.1e}; "
              f"certified endpoints with different f (would refute): {st['incons']}")
        if len(w):
            print(f"    exact certificate at best endpoint (n={len(w)}): min eta={np.nanmin(w[:,0]):.1e}, min eig Z^-1={np.nanmin(w[:,1]):.1e}, "
                  f"max|(A+Z^-1)_12|={np.nanmax(w[:,2]):.1e}, min eig Lambda={np.nanmin(w[:,3]):.1e}, min eig W={np.nanmin(w[:,4]):.1e}, "
                  f"rel. Y-stationarity={np.nanmax(w[:,5]):.1e}, rel. H-stationarity={np.nanmax(w[:,6]):.1e}, complementarity={np.nanmax(w[:,7]):.1e}")
            print(f"    f(B) - WC(Z) by Clarabel (should be ~0; >= 0 up to solver error): min {np.nanmin(w[:,8]):.2e}, "
                  f"max {np.nanmax(w[:,8]):.2e}, median |.| {np.nanmedian(np.abs(w[:,8])):.1e}, skipped (cond Z >= 1e4 or solver fail) {int(np.isnan(w[:,8]).sum())}")
    print(f"elapsed {time.time() - t0:.0f}s")
