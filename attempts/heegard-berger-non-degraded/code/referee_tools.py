"""Referee (2026-12-13) independent tools for the fair BSC(p)/BEC(e) Heegard-Berger example.
Decoder 1: Y1 = BSC(p)(X); decoder 2: Y2 = BEC(e)(X); X ~ Bern(1/2); Hamming distortion.
Written from scratch; does not import the attempt's hb_tools.py.

hb_primal(p,e,D1,D2): PRIMAL linear program over posterior splittings on a grid.
  Every feasible point is an explicit HB scheme (U = folded posterior q, private refinements
  r of q for V1 and V2), so the LP value is an UPPER bound on R_HB (hence on R) up to LP
  solver tolerance; it converges to R_HB as the grids refine.
minimax(p,e,D1,D2,alpha): Unal-Wagner two-decoder minimax converse at a coupling, written
  directly over the joint kernel P(a,b|x) of decoding maps (CVXPY/Clarabel, floating point).
new_bound(...): the attempt's Claim-3 bound, with less-noisy admissibility tested on a fine grid.
"""
import itertools
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix, csr_matrix


def h(x):
    x = np.clip(np.asarray(x, dtype=float), 0.0, 1.0)
    with np.errstate(divide="ignore", invalid="ignore"):
        v = -x * np.log2(x) - (1 - x) * np.log2(1 - x)
    return np.nan_to_num(v)


def star(a, b):
    return a + b - 2 * a * b


def wz1(p, D):
    """Wyner-Ziv function for X~Bern(1/2), Y=BSC(p)(X), Hamming: lower convex envelope of
    h(p*D)-h(D) on [0,p) joined with (p,0)."""
    if D >= p:
        return 0.0
    xs = np.linspace(0, D, 40001)
    f = h(star(p, xs)) - h(xs)
    return float(np.min(f * (p - D) / (p - xs)))


def grid_folded(n):
    th = np.linspace(0, np.pi / 2, n)
    return np.unique(np.concatenate([0.5 * np.sin(th) ** 2, [0.0, 0.5]]))


def hb_primal(p, e, D1, D2, nq=81, nr=241, extra_q=(), extra_r=()):
    q = np.unique(np.concatenate([grid_folded(nq), np.asarray(extra_q, float)]))
    rh = grid_folded(nr)
    r = np.unique(np.concatenate([rh, 1 - rh, np.asarray(extra_r, float),
                                  1 - np.asarray(extra_r, float), [p, 1 - p]]))
    Q, Rn = len(q), len(r)
    H1 = lambda s: h(s) + h(p) - h(star(p, s))   # H_s(X|Y1)
    H2 = lambda s: e * h(s)                      # H_s(X|Y2)
    E1 = np.minimum(np.minimum(r, 1 - r), p)     # Bayes error, decoder 1, prior r
    E2 = e * np.minimum(r, 1 - r)
    # variable layout: [t, w(Q), x1(Q*Rn), x2(Q*Rn)]
    nv = 1 + Q + 2 * Q * Rn
    iw = lambda i: 1 + i
    ix = lambda k, i, j: 1 + Q + (k * Q + i) * Rn + j
    c = np.zeros(nv)
    c[0] = 1.0
    c[1:1 + Q] = H1(q) + H2(q)
    c[1 + Q:1 + Q + Q * Rn] = -np.tile(H1(r), Q)
    c[1 + Q + Q * Rn:] = -np.tile(H2(r), Q)
    # inequality rows: 0,1 epigraph of the max; 2,3 distortions  (vectorised COO assembly)
    rows, cols, vals = [], [], []
    def put(rr, cc, vv):
        rows.append(np.atleast_1d(rr)); cols.append(np.atleast_1d(cc)); vals.append(np.atleast_1d(vv).astype(float))
    W = 1 + np.arange(Q)
    put([0, 1], [0, 0], [-1, -1])
    put(np.zeros(Q, int), W, -H1(q)); put(np.ones(Q, int), W, -H2(q))
    X1 = 1 + Q + np.arange(Q * Rn); X2 = X1 + Q * Rn
    put(np.full(Q * Rn, 2), X1, np.tile(E1, Q)); put(np.full(Q * Rn, 3), X2, np.tile(E2, Q))
    Aub = csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(4, nv))
    bub = np.array([-h(p), -e, D1, D2], dtype=float)
    rows, cols, vals = [], [], []
    put(np.zeros(Q, int), W, np.ones(Q))
    for k, Xk in ((0, X1), (1, X2)):
        base = 1 + 2 * k * Q
        rmass = base + 2 * np.arange(Q); rmean = rmass + 1
        put(rmass, W, -np.ones(Q)); put(rmean, W, -q)
        put(np.repeat(rmass, Rn), Xk, np.ones(Q * Rn)); put(np.repeat(rmean, Rn), Xk, np.tile(r, Q))
    neq = 1 + 4 * Q
    Aeq = csr_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))), shape=(neq, nv))
    beq = np.zeros(neq); beq[0] = 1
    bounds = [(None, None)] + [(0, None)] * (nv - 1)
    res = linprog(c, A_ub=Aub, b_ub=bub, A_eq=Aeq, b_eq=beq,
                  bounds=bounds, method="highs")
    assert res.status == 0, res.message
    return res.fun


AM = list(itertools.product(range(2), repeat=2))   # decoder-1 maps y1 -> xhat
BM = list(itertools.product(range(2), repeat=3))   # decoder-2 maps y2 in {0,1,?} -> xhat


def coupling(p, e, alpha):
    beta = (p - (1 - e) * alpha) / e
    P = np.zeros((2, 2, 3))
    for x in range(2):
        for y1 in range(2):
            fl = y1 != x
            P[x, y1, x] += 0.5 * (1 - e) * (alpha if fl else 1 - alpha)
            P[x, y1, 2] += 0.5 * e * (beta if fl else 1 - beta)
    return P


def minimax(p, e, D1, D2, alpha=0.0):
    """min over P(a,b|x) of max(L1,L2) with L1 = I(X;A,B|Z)+I(Z;A|Y1), L2 = I(X;A,B|Z)+I(Z;B|Y2),
    Z = (Y1,Y2) under the coupling `alpha`; A, B range over decoding maps. Convex program."""
    import cvxpy as cp
    P = coupling(p, e, alpha)
    nA, nB = len(AM), len(BM)
    K = cp.Variable((2, nA * nB), nonneg=True)
    cons = [cp.sum(K, axis=1) == 1]
    return _minimax_convex(p, e, D1, D2, P, K, cons, nA, nB)


def _minimax_convex(p, e, D1, D2, P, K, cons, nA, nB):
    import cvxpy as cp
    LN2 = np.log(2)
    # I(X;A,B|Z) = sum_{x,ab,z} P(x,z)K(ab|x) log K(ab|x)/P(ab|z)
    t1 = []
    for y1 in range(2):
        for y2 in range(3):
            pz = P[:, y1, y2]
            if pz.sum() < 1e-15:
                continue
            for k in range(nA * nB):
                mix = pz[0] * K[0, k] + pz[1] * K[1, k]
                for x in range(2):
                    if pz[x] > 1e-15:
                        # P(x,z) K(ab|x) log[ K(ab|x) / P(ab|z) ],  P(ab|z) = mix / P(z)
                        t1.append(cp.rel_entr(pz[x] * K[x, k], mix * pz[x] / pz.sum()))
    IXABZ = cp.sum(cp.hstack(t1))
    def IZ_given(side, which):
        # I(Z; G | Y_side) = sum_z P(z) sum_g P(g|z) log P(g|z)/P(g|y_side)
        out = []
        Py1 = P.sum(axis=2); Py2 = P.sum(axis=1)
        groups = range(nA) if which == "A" else range(nB)
        for g in groups:
            ks = [g * nB + b for b in range(nB)] if which == "A" else [a * nB + g for a in range(nA)]
            Kg = [sum(K[x, k] for k in ks) for x in range(2)]
            for y1 in range(2):
                for y2 in range(3):
                    pz = P[:, y1, y2]
                    if pz.sum() < 1e-15:
                        continue
                    ps = Py1[:, y1] if side == 1 else Py2[:, y2]
                    num = pz[0] * Kg[0] + pz[1] * Kg[1]
                    den = (ps[0] * Kg[0] + ps[1] * Kg[1]) * pz.sum() / ps.sum()
                    out.append(cp.rel_entr(num, den))
        return cp.sum(cp.hstack(out))
    L1 = (IXABZ + IZ_given(1, "A")) / LN2
    L2 = (IXABZ + IZ_given(2, "B")) / LN2
    Py1 = P.sum(axis=2); Py2 = P.sum(axis=1)
    d1 = sum(Py1[x, y] * K[x, a * nB + b] for a, am in enumerate(AM) for b in range(nB)
             for x in range(2) for y in range(2) if am[y] != x)
    d2 = sum(Py2[x, y] * K[x, a * nB + b] for b, bm in enumerate(BM) for a in range(nA)
             for x in range(2) for y in range(3) if bm[y] != x)
    t = cp.Variable()
    prob = cp.Problem(cp.Minimize(t), cons + [t >= L1, t >= L2, d1 <= D1, d2 <= D2])
    prob.solve(solver=cp.CLARABEL)
    return prob.value


SGRID = np.unique(np.concatenate([np.linspace(0, 0.5, 50001), np.geomspace(1e-14, 1e-2, 2000)]))


def ln_admissible(p, ep, zeta, tol=1e-13):
    """BSC(p) less noisy than W_{e',zeta} at the uniform input  <=>  psi(s) <= psi(1/2) on [0,1/2]."""
    s = SGRID
    psi = h(star(p, s)) - (1 - ep) * h(s) - ep * h(star(zeta, s))
    return bool(np.all(psi <= psi[-1] + tol))


def new_bound(p, e, D1, D2, nep=81, nz=81):
    """max over admissible (e',zeta) of WZ1(D1) + e'(1-h(zeta*t)) + (e-e')(1-h(t))."""
    t = min(D2 / e, 0.5)
    best = 0.0
    hp = float(h(p))
    if e >= hp:
        best = (e - hp) * (1 - float(h(t)))   # e' = h(p), zeta = 1/2 (Claim 2)
    for ep in np.linspace(hp, e, nep) if e > hp else []:
        # smallest admissible zeta by bisection (admissibility is monotone in zeta: larger zeta = noisier W)
        if not ln_admissible(p, ep, 0.5):
            continue
        lo, hi = 0.0, 0.5
        if ln_admissible(p, ep, 0.0):
            hi = 0.0
        else:
            for _ in range(40):
                m = 0.5 * (lo + hi)
                if ln_admissible(p, ep, m):
                    hi = m
                else:
                    lo = m
        val = ep * (1 - float(h(star(hi, t)))) + (e - ep) * (1 - float(h(t)))
        best = max(best, val)
    return wz1(p, D1) + best
