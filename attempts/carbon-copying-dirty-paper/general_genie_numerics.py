"""General Gaussian-genie upper bound (Claim 4 of the claude-opus-5-5 kappa-genie attempt).

For a code with power P' and input-state correlations r_k = (1/n) sum E[X_i S_{k,i}]
(Bessel: r1^2/Q1 + r2^2/Q2 <= P'), and a genie G = S + N' (N' Gaussian, independent),
Cov(S|G) = K = Sig^{1/2} L Sig^{1/2},  E[X W] = c = Sig^{1/2} L Sig^{-1/2} r  with 0 <= L <= I.
Noise coupling corr rho.  Bound (bits):
   R <= 1/4 log2( v1 v2 * mmse / (VarDelta * Ntil * ktil) )
(see the attempt file, Details, Claim 4).  We evaluate  sup_{P',r} inf_{L,rho}  numerically.
This script is a NUMERICAL exploration only (grid sup, local-optimiser inf).
"""
import numpy as np
from scipy.optimize import minimize

L2 = np.log(2)


def bound(Pp, r, Lmat, rho, Q1, Q2, N1, N2):
    s = np.sqrt(np.array([Q1, Q2]))
    K = (s[:, None] * Lmat) * s[None, :]
    c = s * (Lmat @ (r / s))
    v1 = Pp + K[0, 0] + N1 + 2 * c[0]
    v2 = Pp + K[1, 1] + N2 + 2 * c[1]
    if v1 <= 0 or v2 <= 0:
        return np.inf
    vz = N1 + N2 - 2 * rho * np.sqrt(N1 * N2)
    best = np.inf
    for j in (0, 1):  # condition on V_j after Delta
        VarD = K[0, 0] + K[1, 1] - 2 * K[0, 1]
        VarDelta = VarD + vz
        if VarDelta <= 1e-14:
            continue
        Nj = N1 if j == 0 else N2
        cz = (N1 - rho * np.sqrt(N1 * N2)) if j == 0 else (rho * np.sqrt(N1 * N2) - N2)
        Ntil = Nj - (cz * cz / vz if vz > 1e-14 else 0.0)
        if Ntil <= 1e-14:
            continue
        cD = c[0] - c[1]
        covWD = (K[0, 0] - K[0, 1]) if j == 0 else (K[0, 1] - K[1, 1])
        Kjj = K[j, j]
        if VarD > 1e-14:
            beta = covWD / VarD
            ktil = Kjj - covWD * beta
            cW = c[j] - beta * cD
            Pperp = Pp - cD * cD / VarD
        else:
            ktil, cW, Pperp = Kjj, c[j], Pp
        if ktil > 1e-12:
            num = Pperp - cW * cW / ktil + Ntil
            den = Pperp + ktil + Ntil + 2 * cW
            ratio = num / den  # = mmse / ktil
        else:
            ratio = 1.0
        val = 0.25 * np.log2(v1 * v2 * ratio / (VarDelta * Ntil))
        best = min(best, val)
    return best


def Lfrom(z):
    th, a, b = z[0], 1 / (1 + np.exp(-z[1])), 1 / (1 + np.exp(-z[2]))
    U = np.array([[np.cos(th), -np.sin(th)], [np.sin(th), np.cos(th)]])
    return U @ np.diag([a, b]) @ U.T


def inner_inf(Pp, r, Q1, Q2, N1, N2):
    def f(z):
        rho = np.tanh(z[3]) if N1 != N2 else min(1.0, np.tanh(z[3]) + 0.0)
        return bound(Pp, r, Lfrom(z[:3]), rho, Q1, Q2, N1, N2)
    best = np.inf
    starts = []
    for th in np.linspace(0, np.pi, 7, endpoint=False):
        for a, b in [(8, -12), (-12, 8), (8, 8), (0, -12), (2, 2)]:
            for rz in (5.0, 0.5, -0.5):
                starts.append((th, a, b, rz))
    for st in starts:
        v = f(np.array(st))
        if v < best + 0.2:
            res = minimize(f, st, method='Nelder-Mead', options={'xatol': 1e-8, 'fatol': 1e-10, 'maxiter': 3000})
            best = min(best, res.fun, v)
    # equal noise: also allow rho = 1 exactly
    if N1 == N2:
        for st in starts[::3]:
            g = lambda z: bound(Pp, r, Lfrom(z), 1.0, Q1, Q2, N1, N2)
            res = minimize(g, st[:3], method='Nelder-Mead', options={'xatol': 1e-8, 'fatol': 1e-10, 'maxiter': 3000})
            best = min(best, res.fun)
    return best


def general_ub(P, Q1, Q2, N1, N2, nrad=6, nang=16):
    s = np.sqrt([Q1, Q2])
    worst = -np.inf
    for rr in np.linspace(0, 1, nrad):
        for ph in np.linspace(0, 2 * np.pi, nang, endpoint=False):
            r = np.sqrt(P) * s * rr * np.array([np.cos(ph), np.sin(ph)])
            worst = max(worst, inner_inf(P, r, Q1, Q2, N1, N2))
    return worst


if __name__ == '__main__':
    import sys
    from kappa_genie_numerics import ub_kappa, lb_sup
    pts = [(3, 1, 3, 1), (10, 2, 20, 1), (4, 1, 30, 1), (1, 1, 1, 1)]
    for (P, Q1, Q2, N) in pts:
        print(P, Q1, Q2, N, 'LB', round(lb_sup(P, Q1, Q2, N), 5),
              'UBkappa', round(ub_kappa(P, Q1, Q2, N, nk=41, nq=81, nr=41), 5),
              'UBgeneral', round(general_ub(P, Q1, Q2, N, N), 5), flush=True)
