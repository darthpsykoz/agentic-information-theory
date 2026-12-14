#!/usr/bin/env python3
"""Floating-point evidence for the two numerical remarks of the paper
(needs numpy + scipy).  NOTHING HERE IS A PROOF.

  python3 -I remark_numerics.py        (about 2-3 minutes)

  [B] Remark on DSBS(s^2): for each eta, the stationary point of
      F_eta = I(A;B) - eta H(A,B) along the symmetric one-parameter split
      family; compares C(eta)/eta with kappa = (1-s^2) arsinh 1 and tests
      global lower-convex-envelope optimality by a tangent-plane check on a
      step-1/160 grid of the 3-simplex plus Nelder-Mead refinement; then the
      multiscale energy along geometric thresholds.
  [D] Remark on positive central distortion d in {0.1, 0.3}: multi-start
      SLSQP minimisation of the El Gamal-Cover excess sum rate (all 16-cell
      laws of (X,Y0,Y1,Y2) with fair X) and of the Zhang-Berger excess sum
      rate restricted to a fair common bit mixing a slice with its complement,
      at side-distortion deficit Delta; prints sigma/(K Delta^2).
These are local optimisations: they support, but do not prove, the
statements made in the remarks.
"""
import math
import numpy as np
from scipy.optimize import minimize, brentq

LN2 = math.log(2.0)
s = math.sqrt(2.0) - 1.0
k = 1.0 / math.sqrt(2.0)
q = 1.0 - k
K = 1.0 / (LN2 * q * q)
ARS = math.log(1.0 + math.sqrt(2.0))
KAPPA = (1 - s * s) * ARS
rng = np.random.default_rng(20261214)


def H(p):
    p = np.asarray(p, dtype=float)
    p = p[p > 1e-300]
    return float(-(p * np.log(p)).sum())


def h2(x):
    return H([x, 1 - x]) / LN2


def I12(r):
    r = np.clip(np.asarray(r, float), 1e-300, 1)
    m1 = [r[0] + r[1], r[2] + r[3]]
    m2 = [r[0] + r[2], r[1] + r[3]]
    return (H(m1) + H(m2) - H(r)) / LN2

# ------------------------------------------------------------------ [B]
AL = s * s


def fam(m):
    # symmetric split cell law (p00, p01, p10, p11), A,B uniform overall, E[AB|W]=AL
    return np.array([(1 - 2 * m + AL) / 4, (1 - AL) / 4, (1 - AL) / 4, (1 + 2 * m + AL) / 4])


def Fq(P, eta):
    P = np.asarray(P, float)
    pa = [P[0] + P[1], P[2] + P[3]]   # A = first index (order 00,01,10,11)
    pb = [P[0] + P[2], P[1] + P[3]]
    return H(pa) + H(pb) - (1 + eta) * H(P)


def grad(P, eta):
    P = np.asarray(P, float)
    pa = np.array([P[0] + P[1], P[0] + P[1], P[2] + P[3], P[2] + P[3]])
    pb = np.array([P[0] + P[2], P[1] + P[3], P[0] + P[2], P[1] + P[3]])
    return -np.log(pa) - np.log(pb) - 2 + (1 + eta) * (np.log(P) + 1)


def m_star(eta):
    # interior stationary point of F_eta along the family (dF/dm = 0), solved to ~1e-15
    def dF(m):
        p11, p00 = (1 + 2 * m + AL) / 4, (1 - 2 * m + AL) / 4
        return math.log((1 - m) / (1 + m)) + (1 + eta) * 0.5 * math.log(p11 / p00)
    if eta >= AL:
        return 0.0
    return brentq(dF, 1e-7, (1 + AL) / 2 - 1e-9, xtol=1e-16, rtol=1e-15, maxiter=500)


# simplex grid
N = 160
ii = np.array([(i, j, l, N - i - j - l) for i in range(N + 1) for j in range(N + 1 - i)
               for l in range(N + 1 - i - j)], float) / N
eps = 1e-9
grid = (ii + eps) / (1 + 4 * eps)


def F_vec(Q, eta):
    pa0, pa1 = Q[:, 0] + Q[:, 1], Q[:, 2] + Q[:, 3]
    pb0, pb1 = Q[:, 0] + Q[:, 2], Q[:, 1] + Q[:, 3]
    ent = lambda x: -(x * np.log(x))
    return ent(pa0) + ent(pa1) + ent(pb0) + ent(pb1) - (1 + eta) * ent(Q).sum(axis=1)


print("[B] DSBS(s^2) symmetric split and global LCE certificate")
for eta in [0.05, 0.02, 0.01, 0.003, 0.001]:
    m = m_star(eta)
    C = AL - m * m
    Pp, Pm = fam(m), fam(-m)
    Gp, Gm = grad(Pp, eta), grad(Pm, eta)
    dg = Gp - Gm
    tang_err = float(np.max(np.abs(dg - dg.mean())))
    lp = lambda Q: Fq(Pp, eta) + (Q - Pp) @ Gp
    end_err = abs(lp(Pm) - Fq(Pm, eta))
    gap = F_vec(grid, eta) - (Fq(Pp, eta) + (grid - Pp) @ Gp)
    gmin = float(gap.min())
    # local refinement from the 20 lowest grid points
    order = np.argsort(gap)[:20]
    best = gmin
    dist = float("nan")

    def gapfun(x):
        Q = np.abs(x) / np.abs(x).sum()
        Q = np.clip(Q, 1e-15, 1)
        return Fq(Q, eta) - lp(Q)
    for idx in order:
        r = minimize(gapfun, grid[idx], method="Nelder-Mead", options={"xatol": 1e-12, "fatol": 1e-15,
                                                                        "maxiter": 4000})
        if r.fun < best:
            best = r.fun
            Qb = np.abs(r.x) / np.abs(r.x).sum()
            dist = min(np.abs(Qb - Pp).max(), np.abs(Qb - Pm).max())
    print(f"      most negative refined gap at distance {dist:.1e} from P+/P-" if best < 0 else "      refined gap >= 0")
    print(f"    eta={eta:<6}: m*={m:.6f} C/eta={C/eta:.6f} (kappa={KAPPA:.6f}) "
          f"tangency err={tang_err:.1e} endpoint err={end_err:.1e} min gap grid={gmin:.2e} refined={best:.2e}")

# multiscale energy with geometric thresholds along the (certified) symmetric family
print("    multiscale energy E(delta) = sum_j (m_j^2-m_{j-1}^2)/eta_j, eta_j = delta^(j/L), L=ln^2(1/delta)")
for delta in [1e-2, 1e-3, 1e-4, 1e-5]:
    L = int(math.ceil(math.log(1 / delta) ** 2))
    etas = [delta ** (j / L) for j in range(L + 1)]
    ms = [0.0] + [m_star(e) for e in etas[1:]]
    E = sum((ms[j] ** 2 - ms[j - 1] ** 2) / etas[j] for j in range(1, L + 1))
    print(f"      delta={delta:.0e}: L={L} E/ln(1/delta)={E/math.log(1/delta):.4f}  "
          f"(E - kappa ln(1/delta) = {E - KAPPA*math.log(1/delta):.4f})")


# ------------------------------------------------------------------ [D]
# cells indexed (x, y0, y1, y2) in {0,1}^4
cells = np.array([(x, y0, y1, y2) for x in (0, 1) for y0 in (0, 1) for y1 in (0, 1) for y2 in (0, 1)])
X, Y0, Y1, Y2 = cells.T


def slice_terms(p):
    p = np.clip(p, 1e-300, 1)
    p = p / p.sum()
    px1 = p[X == 1].sum()
    # H(X|Y0Y1Y2)
    HXgY = 0.0
    for y0 in (0, 1):
        for y1 in (0, 1):
            for y2 in (0, 1):
                msk = (Y0 == y0) & (Y1 == y1) & (Y2 == y2)
                tot = p[msk].sum()
                if tot > 1e-300:
                    HXgY += tot * h2(p[msk & (X == 1)].sum() / tot)
    r = np.array([p[(Y1 == a) & (Y2 == c)].sum() for a in (0, 1) for c in (0, 1)])
    return px1, HXgY, I12(r)


def egc_sigma(p, d):
    px1, HXgY, I = slice_terms(p)
    return (h2(px1) - HXgY) + I - (1 - h2(d))


def zb_sigma(p, d):          # fair common bit, slice and its complement
    px1, HXgY, I = slice_terms(p)
    return 1 - h2(px1) - HXgY + h2(d) + I


def distortions(p):
    p = p / p.sum()
    return p[X != Y0].sum(), 0.5 * (p[X != Y1].sum() + p[X != Y2].sum())


def seed_law(d):
    # OR side law at the no-excess equilibrium with reverse BSC(d) posterior
    D = s / 2
    r = {(0, 0): 0.5, (0, 1): D, (1, 0): D, (1, 1): 0.5 - 2 * D}
    p = np.zeros(16)
    for i, (x, y0, y1, y2) in enumerate(cells):
        if y0 != (y1 | y2):
            continue
        p[i] = r[(y1, y2)] * ((1 - d) if x == y0 else d)
    return p


def opt_md(d, Delta, which, starts=45):
    Dsd = d + (1 - 2 * d) * s / 2
    fun = (lambda p: egc_sigma(p, d)) if which == "egc" else (lambda p: zb_sigma(p, d))
    cons = [{"type": "eq", "fun": lambda p: p.sum() - 1},
            {"type": "ineq", "fun": lambda p: d - distortions(p)[0]},
            {"type": "ineq", "fun": lambda p: (Dsd - Delta) - distortions(p)[1]}]
    if which == "egc":
        cons.append({"type": "eq", "fun": lambda p: p[X == 1].sum() - 0.5})
    best, bestp = np.inf, None
    base = seed_law(d)
    inits = [base * (1 + 0.05 * rng.standard_normal(16)) + 1e-4 for _ in range(starts)]
    inits += [rng.dirichlet(np.ones(16)) for _ in range(starts // 3)]
    for x0 in inits:
        x0 = np.clip(x0, 1e-6, None)
        x0 = x0 / x0.sum()
        res = minimize(fun, x0, method="SLSQP", bounds=[(1e-13, 1)] * 16, constraints=cons,
                       options={"ftol": 1e-15, "maxiter": 2000})
        if not res.success:
            continue
        pp = res.x
        ok = abs(pp.sum() - 1) < 1e-9 and all(c["fun"](pp) > -1e-9 for c in cons[1:3])
        if which == "egc":
            ok = ok and abs(cons[3]["fun"](pp)) < 1e-9
        if ok and res.fun < best:
            best, bestp = res.fun, pp
    return best


print("[D] EGC (fair X in slice) and ZB (fair common bit) at d>0: sigma/(K Delta^2)")
for d in [0.1, 0.3]:
    for Delta in [0.01, 0.005, 0.0025]:
        se = opt_md(d, Delta, "egc")
        sz = opt_md(d, Delta, "zb")
        print(f"    d={d} Delta={Delta}: EGC {se/(K*Delta**2):.4f}   ZB(sym) {sz/(K*Delta**2):.4f}   "
              f"EGC/ZB {se/sz:.4f}")
print("done")
