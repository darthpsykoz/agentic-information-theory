"""Referee check of the resampling converse in 2026-12-12-codex-new-r1-a.md (Claim 1, test (A)).

Attempt file: 2026-12-13-claude-opus-5-5-referee-codex-r1a.md.

For small block lengths every quantity in the proof is computed by exact enumeration (floating point):
  * the n-letter LM minimizer  P~(z,y)  for X uniform on a constant-composition code C
    (obtained from the concave dual in (s, a(z)), then checked for primal feasibility);
  * the resampled output Y' (each letter kept w.p. 1-t, else redrawn from V_{X_i});
  * G(x,y') = max_{z in C} [S(z,y') - S(x,y')], Pr(G>0|x), E[G|x], Var(G|x);
  * the drift E[S(Z,Y') - S(X,Y')] by brute force and by the per-letter formula;
  * E d_H(u(X),u(Z)), H(Z|Y) and the symbolwise Fano bound.
It asserts every inequality of the chain
   t c E d_H <= drift <= E G <= B sqrt(n p/(1-p)),   Pr_{W_t}(G>0|x) <= (1+t^2 D)^{n/2} sqrt(eps_x),
   Var(G|x) <= n B^2,   H(Z|Y) <= n[h(delta) + delta log|X|]
for every codeword / instance.  This is a check of the finite-n algebra of the proof (the steps hold for
every n and every code); it says nothing about asymptotics and does not test the theorem's conclusion.

Run: python3 referee_resampling_exact.py   (seed 2026; about 1 minute).
"""
import itertools
import numpy as np
from scipy.optimize import minimize

rng = np.random.default_rng(2026)
LOG = np.log  # nats throughout


def words(alpha, n):
    return list(itertools.product(range(alpha), repeat=n))


def lm_coupling(Pz, Wn, S):
    """X ~ Pz (on rows of S), Y ~ Wn. Return the LM minimizer P~(z,y) via the concave dual."""
    M, Ny = S.shape
    PY = Pz @ Wn
    true_score = np.sum(Pz[:, None] * Wn * S)

    def negdual(th):
        s, a = th[0], th[1:]
        E = s * S + a[:, None]
        Emax = E.max(0)
        Z = (Pz[:, None] * np.exp(E - Emax)).sum(0)
        logZ = LOG(Z) + Emax
        F = np.sum(Pz[:, None] * Wn * E) - np.sum(PY * logZ)
        post = Pz[:, None] * np.exp(E - Emax) / Z
        ga = Pz - (post * PY).sum(1)
        gs = true_score - np.sum(PY * (post * S).sum(0))
        return -F, -np.concatenate([[gs], ga])

    th0 = np.zeros(M + 1)
    res = minimize(negdual, th0, jac=True, method="L-BFGS-B",
                   bounds=[(0, None)] + [(None, None)] * M,
                   options={"maxiter": 20000, "ftol": 1e-15, "gtol": 1e-12})
    s, a = res.x[0], res.x[1:]
    E = s * S + a[:, None]
    Ex = Pz[:, None] * np.exp(E - E.max(0))
    post = Ex / Ex.sum(0)            # P~(z|y)
    Pt = post * PY                   # P~(z,y)
    return Pt, -res.fun, s


def run_instance(W1, s1, V, a, c, n, code, t, label, brute_drift=True):
    nx, ny = W1.shape
    ys = words(ny, n)
    C = np.array(code)
    M = len(C)
    # n-letter channel and scores restricted to the code
    Wn = np.array([[np.prod([W1[x[i], y[i]] for i in range(n)]) for y in ys] for x in C])
    S = np.array([[np.sum([s1[x[i], y[i]] for i in range(n)]) for y in ys] for x in C])
    Wt1 = (1 - t) * W1 + t * V
    Wtn = np.array([[np.prod([Wt1[x[i], y[i]] for i in range(n)]) for y in ys] for x in C])
    # pessimistic-tie error per codeword under W^n and W_t^n
    gaps = S[None, :, :] - S[:, None, :]          # gaps[x,z,y] = S(z,y) - S(x,y)
    idx = np.arange(M)
    gaps_other = gaps.copy(); gaps_other[idx, idx, :] = -np.inf
    err_set = gaps_other.max(1) >= -1e-12          # some z != x with S(z) >= S(x)
    eps_x = (Wn * err_set).sum(1)
    epst_x = (Wtn * err_set).sum(1)
    G = np.maximum(gaps_other.max(1), 0.0)         # max over z in C including x itself
    G[np.abs(G) < 1e-12] = 0.0
    pG = (Wtn * (G > 0)).sum(1)
    EG = (Wtn * G).sum(1)
    VarG = (Wtn * G ** 2).sum(1) - EG ** 2
    # chi^2(V_x || W_x) over S_x (V_x is supported there)
    chi2 = np.array([np.sum(((V[x] - W1[x]) ** 2 / np.where(W1[x] > 0, W1[x], 1.0))[W1[x] > 0]) for x in range(nx)])
    assert all(np.all(V[x][W1[x] == 0] == 0) for x in range(nx)), "V must be supported on S_x"
    D = chi2.max()
    B = 4 * np.abs(s1).max()
    ok = True
    # (v) contiguity bound
    bound_v = (1 + t * t * D) ** (n / 2) * np.sqrt(eps_x)
    ok &= np.all(pG <= epst_x + 1e-12) and np.all(epst_x <= bound_v + 1e-12)
    # (vi) variance and mean of G
    ok &= np.all(VarG <= n * B * B + 1e-9)
    with np.errstate(divide="ignore", invalid="ignore"):
        bound_EG = np.where(pG < 1, B * np.sqrt(n * pG / (1 - pG)), np.inf)
    ok &= np.all(EG <= bound_EG + 1e-9)
    # LM coupling for X uniform on C
    Pz = np.full(M, 1.0 / M)
    Pt, lmval, sstar = lm_coupling(Pz, Wn, S)
    PY = Pz @ Wn
    feas_marg = max(np.abs(Pt.sum(1) - Pz).max(), np.abs(Pt.sum(0) - PY).max())
    feas_score = np.sum(Pt * S) - np.sum(Pz[:, None] * Wn * S)
    Iz = np.sum(Pt[Pt > 0] * LOG(Pt[Pt > 0] / (Pz[:, None] * PY[None, :])[Pt > 0]))
    post = np.where(PY[None, :] > 0, Pt / np.where(PY > 0, PY, 1.0)[None, :], 1.0 / M)   # P~(z|y)
    # drift by per-letter formula
    a_w = np.array([sum(a[xi] for xi in w) for w in C])
    VS = V @ s1.T                                  # VS[x,z] = <V_x, s_z>
    lin = np.array([[sum(VS[C[x, i], C[z, i]] - VS[C[x, i], C[x, i]] for i in range(n)) for z in range(M)]
                    for x in range(M)])            # sum_i <V_{x_i}, s_{z_i} - s_{x_i}>
    joint = Pz[:, None, None] * Wn[:, :, None] * post.T[None, :, :]   # (x, y, z)
    EDelta = np.einsum("xyz,xzy->", joint, gaps)
    drift_formula = (1 - t) * EDelta + t * np.einsum("xyz,xz->", joint, lin)
    # class map u: rows of s1 modulo constants
    def cls(x):
        r = s1[x] - s1[x].mean()
        return tuple(np.round(r, 9))
    ucls = {}
    u = [ucls.setdefault(cls(x), len(ucls)) for x in range(nx)]
    dH = np.array([[sum(u[C[x, i]] != u[C[z, i]] for i in range(n)) for z in range(M)] for x in range(M)])
    EdH = np.einsum("xyz,xz->", joint, dH)
    pot = np.einsum("xyz,xz->", joint, a_w[None, :] - a_w[:, None])
    ok &= abs(pot) < 1e-7                          # potentials cancel (same marginals)
    ok &= feas_marg < 1e-7 and feas_score > -1e-7
    # brute-force drift over y'
    if brute_drift:
        K = np.array([[[np.prod([(1 - t) * (y[i] == yp[i]) + t * V[C[x][i], yp[i]] for i in range(n)])
                        for yp in ys] for y in ys] for x in range(M)])          # K[x,y,y']
        Sd = S[None, :, :] - S[:, None, :]                                     # [x,z,y']
        drift_brute = np.einsum("xyz,xyp,xzp->", joint, K, Sd)
        ok &= abs(drift_brute - drift_formula) < 1e-8
    else:
        drift_brute = np.nan
    EGall = np.mean(EG)
    ok &= t * c * EdH <= drift_formula + 1e-9
    ok &= drift_formula <= EGall + 1e-9
    # Fano: H(Z|Y) <= n [h(delta) + delta log|X|] where delta = eps + E dH / n
    HZgY = -np.sum(Pt[Pt > 0] * LOG(post.T.T[Pt > 0]))
    eps = eps_x.mean()
    delta = min(eps + EdH / n, 1.0)
    h = 0 if delta in (0, 1) else -delta * LOG(delta) - (1 - delta) * LOG(1 - delta)
    fano = n * (h + delta * LOG(nx)) if delta <= 0.5 else n * LOG(nx)   # vacuous branch for delta>1/2
    # The symbolwise Fano bound is only claimed for delta <= 1/2; above that we compare with n log|X|.
    ok &= HZgY <= fano + 1e-9
    print(f"{label}: n={n} M={M} t={t:.3f} eps_avg={eps:.4f} max_eps={eps_x.max():.4f} s*={sstar:.3f} "
          f"feas(marg)={feas_marg:.1e} score_slack={feas_score:.2e}")
    print(f"   I~(Z;Y)={Iz:.4f} vs log M={LOG(M):.4f} | H(Z|Y)={HZgY:.4f} <= Fano {fano:.4f}")
    print(f"   t c E dH={t*c*EdH:.4f} <= drift={drift_formula:.4f} (brute {drift_brute:.4f}) <= E G={EGall:.4f}"
          f" <= mean B sqrt(np/(1-p))={np.mean(bound_EG):.4f}")
    print(f"   max Pr(G>0|x)={pG.max():.4f} <= max contiguity bound={bound_v.max():.4f};"
          f" max Var G={VarG.max():.3f} <= nB^2={n*B*B:.1f};  ALL CHECKS {'PASS' if ok else 'FAIL'}")
    return ok


def cert_full_support(s1, lam_frac=0.5):
    """Claim 2 certificate on T = Y (full support): V_x = uniform - lam r_x, a_x = m_x - lam |r_x|^2/2."""
    nx, ny = s1.shape
    m = s1.mean(1)
    r = s1 - m[:, None]
    lam = lam_frac * (1.0 / ny) / max(np.abs(r).max(), 1e-12)
    V = 1.0 / ny - lam * r
    a = m - lam * (r ** 2).sum(1) / 2
    # verify (A) and compute c
    cs = []
    for x in range(nx):
        for z in range(nx):
            lhs = V[x] @ (s1[z] - s1[x])
            rhs = a[z] - a[x]
            ident = rhs + lam / 2 * np.sum((r[z] - r[x]) ** 2)
            assert abs(lhs - ident) < 1e-10, "Claim 2 identity fails"
            if np.abs(r[z] - r[x]).max() > 1e-9:
                cs.append(lhs - rhs)
    c = min(cs) if cs else 1.0
    assert c > 0 and np.all(V >= 0)
    return V, a, c


def greedy_cc_code(nx, n, comp, W1, s1, M_target):
    """Constant-composition code: greedily add words of the type class that keep the max error smallest."""
    cand = [w for w in words(nx, n) if tuple(np.bincount(w, minlength=nx)) == comp]
    rng.shuffle(cand)
    code = [cand[0]]
    for _ in range(M_target - 1):
        best, bestv = None, None
        for w in cand:
            if w in code:
                continue
            # pairwise distinctness of class sequences is enough for a quick score; use Hamming distance
            v = min(sum(a != b for a, b in zip(w, c)) for c in code)
            if bestv is None or v > bestv:
                best, bestv = w, v
        code.append(best)
    return code


if __name__ == "__main__":
    allok = True
    # 1. Random full-support ternary channels with Gaussian scores (test (A) via Claim 2 certificate).
    for trial in range(4):
        W1 = rng.dirichlet(np.ones(3) * 2, size=3)
        W1 = 0.9 * W1 + 0.1 / 3            # full support
        s1 = rng.normal(size=(3, 3))
        V, a, c = cert_full_support(s1)
        n = 4
        code = greedy_cc_code(3, n, (2, 1, 1), W1, s1, M_target=4)
        for t in (0.5, 0.2):
            allok &= run_instance(W1, s1, V, a, c, n, code, t, f"full-support trial {trial}")
    # 1b. Near-noiseless full-support channel, metric = log W + small mismatch (small error codes).
    for trial in range(2):
        W1 = 0.94 * np.eye(3) + 0.02
        s1 = LOG(W1) + 0.3 * rng.normal(size=(3, 3))
        V, a, c = cert_full_support(s1)
        for n, comp, Mt in ((4, (2, 1, 1), 3), (5, (2, 2, 1), 3)):
            code = greedy_cc_code(3, n, comp, W1, s1, M_target=Mt)
            allok &= run_instance(W1, s1, V, a, c, n, code, 1 / np.sqrt(n), f"near-noiseless trial {trial}",
                                  brute_drift=(n <= 4))
    # 2. Scarlett et al. (2015) binary channel (9): S_0={0,1}, S_1={0,1,2}; point-mass certificate.
    W1 = np.array([[0.97, 0.03, 0.0], [0.10, 0.10, 0.80]])
    q1 = np.array([[1, 1, 1], [1, 0.5, 1.36]])
    s1 = LOG(q1)
    d = s1[1] - s1[0]
    b = d[W1[0] > 0].max(); l = d[W1[1] > 0].min()
    assert b > l
    V = np.zeros((2, 3)); V[0, np.flatnonzero(W1[0] > 0)[np.argmax(d[W1[0] > 0])]] = 1
    V[1, np.flatnonzero(W1[1] > 0)[np.argmin(d[W1[1] > 0])]] = 1
    a = np.array([0.0, (b + l) / 2]); c = (b - l) / 2
    for x in range(2):
        for z in range(2):
            if x != z:
                assert V[x] @ (s1[z] - s1[x]) >= a[z] - a[x] + c - 1e-12
    print(f"Scarlett et al. channel: b={b:.4f} l={l:.4f} c={c:.4f} (test (A) holds)")
    for n, comp, Mt in ((5, (4, 1), 5), (6, (4, 2), 6)):
        code = greedy_cc_code(2, n, comp, W1, s1, M_target=Mt)
        for t in (1 / np.sqrt(n), 0.15):
            allok &= run_instance(W1, s1, V, a, c, n, code, t, "Scarlett (9)", brute_drift=(n <= 5))
    print("OVERALL:", "PASS" if allok else "FAIL")
