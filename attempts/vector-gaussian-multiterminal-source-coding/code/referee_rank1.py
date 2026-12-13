"""Referee check (2026-12-13) of Claims 1-2 of 2026-12-12-claude-opus-5-5-rank-one-sumrate.md.
Written independently of the attempt's scripts (no imports from them).

Part A  exact coefficient expansion of the cube identity (bivariate polynomials over Q).
Part B  abstract one-sided KKT data (M2 = 0, rank-one C, arbitrary d1, d2): build the proof's
        explicit G with g = (1-s)(1-s*l1) exactly, check G > 0, E - G > 0, N + G >= 0.
Part C  end-to-end: random Sigma with rank-one Sigma12, D2 < Cov(X2|X1), random D1;
        Gaussian BT sum-rate KKT point by DCA (own implementation), multipliers by SDP,
        explicit G (proof's g), Z = (G^{-1} - P)^{-1}, Wang-Chen 2014 Thm 5 (alpha=(1,1))
        program solved independently; compare with BT value; classify D0..D3 per WC 2013.
Usage: python3 referee_rank1.py SEED NB NC
"""
import sys, itertools, warnings
from fractions import Fraction as Fr
import numpy as np, cvxpy as cp
warnings.filterwarnings('ignore')

# ---------------- Part A ----------------
def pmul(a, b):
    out = {}
    for (i, j), c in a.items():
        for (k, l), d in b.items():
            out[(i + k, j + l)] = out.get((i + k, j + l), 0) + c * d
    return {k: v for k, v in out.items() if v != 0}
def padd(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}
def sc(c, p): return {k: c * v for k, v in p.items()}
one = {(0, 0): Fr(1)}; s_ = {(1, 0): Fr(1)}; y_ = {(0, 1): Fr(1)}
Dp = padd(one, sc(-1, pmul(s_, s_)), pmul(pmul(s_, s_), y_))                 # 1-s^2+s^2 y
ops = padd(one, s_)                                                           # 1+s
Kp = padd(pmul(ops, ops), sc(-2, pmul(pmul(s_, ops), y_)),
          sc(-1, pmul(pmul(s_, padd(one, sc(-1, s_))), pmul(y_, y_))))
lhs = padd(pmul(Dp, Kp), sc(-1, pmul(pmul(pmul(s_, y_), padd(one, sc(-1, y_))), pmul(ops, ops))))
w = padd(ops, sc(-1, pmul(s_, y_)))
rhs = pmul(padd(one, sc(-1, s_)), pmul(w, pmul(w, w)))
print("A: cube identity exact coefficientwise:", padd(lhs, sc(-1, rhs)) == {})

rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
NB = int(sys.argv[2]) if len(sys.argv) > 2 else 2000
NC = int(sys.argv[3]) if len(sys.argv) > 3 else 20
LTHR = 1e-9   # below this l1 is treated as 0 (proof case l1 = 0); margin of the l1>0 formula is O(l1)
eigmin = lambda X: np.linalg.eigvalsh((X + X.T) / 2).min()

def proof_G(C, L1, L2, M1, M2, gmode="proof"):
    """Normalised coordinates (E_kk = I, E_12 = C rank one). Returns G per the proof's family;
    gmode="proof": g = (1-s)(1-s l1) exactly; gmode="best": best-conditioned g in (0,1-s)."""
    d1, d2 = C.shape
    U, sv, Wt = np.linalg.svd(C)
    sig = sv[0]; e = U[:, 0]; f = Wt[0]; s = sig ** 2
    V = L1 @ C + C @ L2 - C
    v = V @ f                                  # V = v f^T
    assert np.abs(V - np.outer(v, f)).max() < 1e-5 * max(1, np.abs(V).max()), np.abs(V - np.outer(v, f)).max()
    l1 = e @ L1 @ e
    E = np.block([[np.eye(d1), C], [C.T, np.eye(d2)]])
    Z = np.zeros((d1, d2))
    def mk(g):
        G2 = g * np.outer(f, f) + 0.5 * (np.eye(d2) - np.outer(f, f))
        G1 = np.outer(v, v) / g
        return G1, G2, eigmin(E - np.block([[G1, Z], [Z.T, G2]]))
    g = (1 - s) * (1 - s * l1) if l1 > LTHR else 0.5 * (1 - s)
    if gmode == "best":
        g = max([g] + list(np.linspace(1e-3, 1 - s - 1e-4, 400)), key=lambda gg: mk(gg)[2])
    G1, G2, slack = mk(g)
    kappa = 0.5 * slack
    G1 = G1 + kappa * np.eye(d1)
    G = np.block([[G1, Z], [Z.T, G2]])
    N = E @ np.block([[L1, Z], [Z.T, L2]]) @ E + np.block([[M1, Z], [Z.T, M2]]) - E
    return G, E, N, slack, s, l1

# ---------------- Part B ----------------
worstA = worstB = 9; badB = 0; maxN = 0
for t in range(NB):
    d1 = int(rng.integers(1, 5)); d2 = int(rng.integers(1, 5))
    sig = rng.choice([rng.uniform(0, 1), 1 - 10 ** rng.uniform(-4, -1)])
    s = sig ** 2
    e = rng.standard_normal(d1); e /= np.linalg.norm(e); f = rng.standard_normal(d2); f /= np.linalg.norm(f)
    C = sig * np.outer(e, f)
    # M1 >= 0 random rank; KKT: L1 + M1 = I - s(1 - s l1) e e^T, l1 = e^T L1 e  =>  l1 = (1-s-m)/(1-s^2)
    r = int(rng.integers(0, d1 + 1))
    X = rng.standard_normal((d1, r)); Mdir = X @ X.T
    if r > 0: Mdir /= np.trace(Mdir)
    def L1of(c):
        M1 = c * Mdir; m = e @ M1 @ e
        l1 = (1 - s - m) / (1 - s * s)
        return np.eye(d1) - s * (1 - s * l1) * np.outer(e, e) - M1, M1
    lo, hi = 0.0, 50.0                      # scale M1 up to the boundary of L1 >= 0
    for _ in range(60):
        c = (lo + hi) / 2
        L1c, _ = L1of(c)
        lo, hi = (c, hi) if eigmin(L1c) >= 0 and (e @ L1c @ e) >= 0 else (lo, c)
    c = lo * rng.choice([1.0, rng.uniform()])
    L1, M1 = L1of(c)
    L2 = np.eye(d2) - C.T @ L1 @ C; M2 = np.zeros((d2, d2))
    if eigmin(L1) < -1e-12 or eigmin(L2) < -1e-12: continue
    # KKT residual
    E0 = np.block([[np.eye(d1), C], [C.T, np.eye(d2)]])
    G, E, N, slack, s_, l1 = proof_G(C, L1, L2, M1, M2)
    a = eigmin(G); b = eigmin(E - G); cN = eigmin(N + G)
    worstA = min(worstA, b); worstB = min(worstB, cN)
    if not (a > 0 and b > 0 and cN > -1e-10):
        badB += 1
        y = (1 + s) * l1
        print(f"   B-fail: d=({d1},{d2}) l1={l1:.1e} s={s:.10f} 1-Phi={(1-s)**2*((1+s)-s*y)**3/((1+s)**2*(1-s*s+s*s*y)):.2e} eigs={a:.1e},{b:.1e},{cN:.1e}")
print(f"B: {NB} one-sided samples: failures={badB}, min eig(E-G)={worstA:.2e}, min eig(N+G)={worstB:.2e}")

# ---------------- Part C ----------------
def bt_kkt(S, d1, D1, D2, starts=4):
    n = S.shape[0]; d2 = n - d1; A = np.linalg.inv(S); A = (A + A.T) / 2
    B1 = cp.Variable((d1, d1), symmetric=True); B2 = cp.Variable((d2, d2), symmetric=True)
    W = cp.Parameter((n, n), symmetric=True)
    O = np.zeros((d1, d2)); B = cp.bmat([[B1, O], [O.T, B2]]); P = A + B
    J1 = np.vstack([np.eye(d1), np.zeros((d2, d1))]); J2 = np.vstack([np.zeros((d1, d2)), np.eye(d2)])
    pr = cp.Problem(cp.Minimize(cp.trace(W @ B)), [B1 >> 0, B2 >> 0,
            cp.bmat([[D1, J1.T], [J1, P]]) >> 0, cp.bmat([[D2, J2.T], [J2, P]]) >> 0])
    f = lambda Bv: 0.5 * (np.linalg.slogdet(S)[1] + np.linalg.slogdet(A + Bv)[1])
    best = None
    for k in range(starts):
        X = rng.standard_normal((n, n)); W.value = S if k == 0 else (X @ X.T + X.T @ X) / 2
        pr.solve(solver=cp.CLARABEL); Bv = (B.value + B.value.T) / 2; fv = f(Bv)
        for _ in range(400):
            E = np.linalg.inv(A + Bv); W.value = (E + E.T) / 2
            pr.solve(solver=cp.CLARABEL); Bn = (B.value + B.value.T) / 2; fn = f(Bn)
            done = fv - fn < 1e-11
            if fn < fv: Bv, fv = Bn, fn
            if done: break
        if best is None or fv < best[1]: best = (Bv, fv)
    return best

def multipliers(S, d1, D1, D2, B, tol=1e-7):
    n = S.shape[0]; d2 = n - d1
    E = np.linalg.inv(np.linalg.inv(S) + B); E = (E + E.T) / 2
    L1 = cp.Variable((d1, d1), PSD=True); L2 = cp.Variable((d2, d2), PSD=True)
    M1 = cp.Variable((d1, d1), PSD=True); M2 = cp.Variable((d2, d2), PSD=True)
    O = np.zeros((d1, d2)); ELE = E @ cp.bmat([[L1, O], [O.T, L2]]) @ E
    cons = [ELE[:d1, :d1] + M1 == E[:d1, :d1], ELE[d1:, d1:] + M2 == E[d1:, d1:],
            cp.trace(L1 @ (D1 - E[:d1, :d1])) <= tol, cp.trace(L2 @ (D2 - E[d1:, d1:])) <= tol,
            cp.trace(M1 @ B[:d1, :d1]) <= tol, cp.trace(M2 @ B[d1:, d1:]) <= tol]
    cp.Problem(cp.Minimize(cp.trace(M2)), cons).solve(solver=cp.CLARABEL)
    return E, L1.value, L2.value, M1.value, M2.value

def wc_value(S, d1, D1, D2, Zm):
    n = S.shape[0]; d2 = n - d1; A = np.linalg.inv(S)
    K = np.linalg.inv(A + np.linalg.inv(Zm)); K = (K + K.T) / 2
    offK = np.abs(K[:d1, d1:]).max() / np.abs(K).max()
    Y = cp.Variable((n, n), symmetric=True)
    H1 = cp.Variable((d1, d1), symmetric=True); H2 = cp.Variable((d2, d2), symmetric=True)
    O = np.zeros((d1, d2)); H = cp.bmat([[H1, O], [O.T, H2]])
    cons = [S - Y >> 0, D1 - Y[:d1, :d1] >> 0, D2 - Y[d1:, d1:] >> 0,
            cp.bmat([[Y + Zm, Zm], [Zm, Zm - H]]) >> 0, K[:d1, :d1] - H1 >> 0, K[d1:, d1:] - H2 >> 0]
    c0 = np.linalg.slogdet(S + Zm)[1] + np.linalg.slogdet(K[:d1, :d1])[1] + np.linalg.slogdet(K[d1:, d1:])[1]
    pr = cp.Problem(cp.Minimize(0.5 * (c0 - cp.log_det(Y + Zm) - cp.log_det(H1) - cp.log_det(H2))), cons)
    try:
        pr.solve(solver=cp.CLARABEL)
        if pr.status != "optimal": raise ValueError(pr.status)
    except Exception:
        try: pr.solve(solver=cp.SCS, eps=1e-10, max_iters=200000)
        except Exception: return float('nan'), offK
    return pr.value, offK

def wc_value_scaled(S, d1, D1, D2, R):
    """Same WC program, parametrised by R = Z^{-1} (well conditioned when Z is huge):
    log|S+Z|/|Y+Z| = log|I+R^.5 S R^.5| - log|I+R^.5 Y R^.5|, and H <= (Y^-1+R)^-1 iff
    [[I+R^.5 Y R^.5, R^.5 Y],[Y R^.5, Y-H]] >= 0 (Woodbury + congruence)."""
    n = S.shape[0]; d2 = n - d1; A = np.linalg.inv(S)
    w, U = np.linalg.eigh((R + R.T) / 2); Rh = U @ np.diag(np.sqrt(np.maximum(w, 0))) @ U.T
    K = np.linalg.inv(A + R); K = (K + K.T) / 2
    Y = cp.Variable((n, n), symmetric=True)
    H1 = cp.Variable((d1, d1), symmetric=True); H2 = cp.Variable((d2, d2), symmetric=True)
    O = np.zeros((d1, d2)); H = cp.bmat([[H1, O], [O.T, H2]])
    T = np.eye(n) + Rh @ Y @ Rh
    cons = [S - Y >> 0, D1 - Y[:d1, :d1] >> 0, D2 - Y[d1:, d1:] >> 0,
            cp.bmat([[T, Rh @ Y], [Y @ Rh, Y - H]]) >> 0]
    c0 = np.linalg.slogdet(np.eye(n) + Rh @ S @ Rh)[1] + np.linalg.slogdet(K[:d1, :d1])[1] + np.linalg.slogdet(K[d1:, d1:])[1]
    pr = cp.Problem(cp.Minimize(0.5 * (c0 - cp.log_det((T + T.T) / 2) - cp.log_det(H1) - cp.log_det(H2))), cons)
    try:
        pr.solve(solver=cp.CLARABEL)
    except Exception:
        return float('nan')
    return pr.value if pr.status in ("optimal", "optimal_inaccurate") else float('nan')

def certificate_residual(S, d1, B, G, L, M):
    """Claim 1 KKT certificate for the WC program at (E,G): returns
    (|F(E,G)-f(B)|, stationarity residual, min eig Lambda, min eig W)."""
    A = np.linalg.inv(S); P = A + B; E = np.linalg.inv(P)
    Zm = np.linalg.inv(np.linalg.inv(G) - P); K = np.linalg.inv(A + np.linalg.inv(Zm))
    ld = lambda X: np.linalg.slogdet(X)[1]
    F = ld(S + Zm) - ld(E + Zm) + ld(K[:d1, :d1]) + ld(K[d1:, d1:]) - ld(G[:d1, :d1]) - ld(G[d1:, d1:])
    fB = ld(S) + ld(P)
    N = E @ L @ E + M - E
    Gi = np.linalg.inv(G); Lam = Gi @ (N + G) @ Gi; W = P @ M @ P
    hstar = P @ G @ Lam @ G @ P
    res = -np.linalg.inv(E + Zm) + L + W - hstar
    bdL = Lam.copy(); bdL[:d1, d1:] = 0; bdL[d1:, :d1] = 0
    bdN = N.copy(); bdN[:d1, d1:] = 0; bdN[d1:, :d1] = 0   # = G (bd Lam - G^{-1}) G : KKT residual
    return abs(F - fB), max(np.abs(res).max(), np.abs(bdN).max()), eigmin(Lam), eigmin(W)

def classify(S, d1, D1, D2, tol=1e-9):
    S11, S12, S22 = S[:d1, :d1], S[:d1, d1:], S[d1:, d1:]
    i1, i2 = np.linalg.inv(S11), np.linalg.inv(S22)
    p1 = S12.T @ (i1 @ D1 @ i1 - i1) @ S12 + S22       # Cov(X2|U1) when Cov(X1|U1)=D1
    p2 = S12 @ (i2 @ D2 @ i2 - i2) @ S12.T + S11
    ev1 = np.linalg.eigvalsh(p1 - D2); ev2 = np.linalg.eigvalsh(p2 - D1)
    if ev1.min() > tol and ev2.min() > tol: return "D0"
    if ev1.max() <= tol: return "D1"
    if ev2.max() <= tol: return "D2"
    return "D3"

def sqrtm_inv(X):
    w, U = np.linalg.eigh(X); return U @ np.diag(w ** -0.5) @ U.T

dims = [(2, 2), (3, 2), (2, 1), (1, 3), (3, 3)]
cnt = {}; gaps = []; gaps_s = []
for t in range(NC):
    d1, d2 = dims[t % len(dims)]; n = d1 + d2
    X = rng.standard_normal((d1, d1)); S11 = X @ X.T + 0.2 * np.eye(d1)
    X = rng.standard_normal((d2, d2)); S22 = X @ X.T + 0.2 * np.eye(d2)
    rho = rng.uniform(0.5, 0.995)
    u = rng.standard_normal(d1); u /= np.linalg.norm(u); w_ = rng.standard_normal(d2); w_ /= np.linalg.norm(w_)
    h1 = np.linalg.cholesky(S11); h2 = np.linalg.cholesky(S22)
    S12 = rho * h1 @ np.outer(u, w_) @ h2.T
    S = np.block([[S11, S12], [S12.T, S22]])
    K2 = np.linalg.inv(np.linalg.inv(S)[d1:, d1:])
    Q = np.linalg.qr(rng.standard_normal((d2, d2)))[0]; k = np.linalg.cholesky(K2)
    D2 = k @ Q @ np.diag(rng.uniform(0.05, 0.97, d2)) @ Q.T @ k.T
    Q = np.linalg.qr(rng.standard_normal((d1, d1)))[0]
    D1 = h1 @ Q @ np.diag(rng.uniform(0.02, 1.0, d1)) @ Q.T @ h1.T
    D1 = (D1 + D1.T) / 2; D2 = (D2 + D2.T) / 2
    cl = classify(S, d1, D1, D2)
    B, fbt = bt_kkt(S, d1, D1, D2)
    E, L1, L2, M1, M2 = multipliers(S, d1, D1, D2, B)
    if L1 is None:
        print(f"C{t:3d} d=({d1},{d2}) {cl}: multiplier SDP failed (skipped)"); continue
    feas = min(eigmin(D1 - E[:d1, :d1]), eigmin(D2 - E[d1:, d1:]))
    T1 = sqrtm_inv(E[:d1, :d1]); T2 = sqrtm_inv(E[d1:, d1:])
    C = T1 @ E[:d1, d1:] @ T2
    L1n = np.linalg.inv(T1) @ L1 @ np.linalg.inv(T1); L2n = np.linalg.inv(T2) @ L2 @ np.linalg.inv(T2)
    M1n = T1 @ M1 @ T1; M2n = T2 @ M2 @ T2
    Gn, En, Nn, slack, s, l1 = proof_G(C, L1n, L2n, M1n, np.zeros((d2, d2)))
    T = np.block([[T1, np.zeros((d1, d2))], [np.zeros((d2, d1)), T2]]); Ti = np.linalg.inv(T)
    O = np.zeros((d1, d2))
    Lfull = np.block([[L1, O], [O.T, L2]]); Mfull = np.block([[M1, O], [O.T, np.zeros((d2, d2))]])
    cr = certificate_residual(S, d1, B, Ti @ Gn @ Ti, Lfull, Mfull)
    Gb = proof_G(C, L1n, L2n, M1n, np.zeros((d2, d2)), gmode="best")[0]
    G = Ti @ Gb @ Ti
    P = np.linalg.inv(S) + B
    Zi = np.linalg.inv(G) - P; Zm = np.linalg.inv((Zi + Zi.T) / 2); Zm = (Zm + Zm.T) / 2
    wc, offK = wc_value(S, d1, D1, D2, Zm)
    Ri = np.linalg.inv(Ti @ Gn @ Ti) - P                    # proof's G exactly, R = Z^{-1}
    wcs = wc_value_scaled(S, d1, D1, D2, (Ri + Ri.T) / 2)
    gaps_s.append(fbt - wcs)
    cnt[cl] = cnt.get(cl, 0) + 1
    gaps.append(fbt - wc)
    print(f"C{t:3d} d=({d1},{d2}) {cl} rho={rho:.3f} minEigB2={eigmin(B[d1:, d1:]):.2e} minEigB1={eigmin(B[:d1,:d1]):.1e} "
          f"|M2|={np.abs(M2).max():.1e} LMI(E-G)={eigmin(En-Gn):.1e} LMI(N+G)={eigmin(Nn+Gn):.1e} "
          f"feas={feas:.0e} cert(|F-f|={cr[0]:.0e},res={cr[1]:.0e},minLam={cr[2]:.0e},minW={cr[3]:.0e}) "
          f"BT={fbt:.7f} WC(best g)={wc:.7f} gap={fbt-wc:.1e} | WCscaled(proof g)={wcs:.7f} gap={fbt-wcs:.1e} offK={offK:.0e}", flush=True)
print("C: classes", cnt, "max|gap| (Z form)", max(abs(g) for g in gaps) if gaps else None,
      "max|gap| (scaled R form, proof's G)", np.nanmax(np.abs(gaps_s)) if gaps_s else None)
