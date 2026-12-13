"""Exponents for i.i.d. soft covering under Renyi order p >= 2 (all logs base 2).

Companion code for 2026-12-12-claude-opus-5-5-joint-vs-average.md.

a_r(x) = sum_y P_Y(y) (W(y|x)/P_Y(y))^r.
E_avg   (exponent of E_C D_p, formula of 2026-12-12-codex-new-r1-h.md):
        [min_{r in {2,p}} (F_r - R)]_+,
        F_r = min_V D(V||P) + [rR - h_r(V)]_+,  h_r(V) = sum_x V(x) log2 a_r(x).
Dual    (Claim 3 of the attempt): F_r - R = max_{s in [0,1]} (s r - 1) R - log2 sum_x P(x) a_r(x)^s.
E_joint (exponent of D_p(P_{Y^n C} || P_Y^n P_C), Yu 2024 Thm 4 / Claim 1):
        min_{r in {2,p}} (r-1) R - log2 sum_x P(x) a_r(x).

Run: python3 2026-12-12-claude-opus-5-5-exponents.py   (numpy, scipy; < 10 s)
"""
import numpy as np
from scipy.optimize import brentq


def a_r(P, W, r):
    PY = P @ W
    return np.array([np.sum(PY * (W[x] / PY) ** r) for x in range(len(P))])


def F_minus_R_primal_binary(P, a, r, R, grid=200001):
    """Primal F_r - R by brute force over binary V (grid)."""
    v = np.linspace(0, 1, grid)
    V = np.stack([v, 1 - v], 1)
    with np.errstate(divide='ignore', invalid='ignore'):
        D = np.sum(np.where(V > 0, V * np.log2(np.where(V > 0, V, 1) / P), 0.0), 1)
    h = V @ np.log2(a)
    return np.min(D + np.maximum(r * R - h, 0)) - R


def F_minus_R_dual(P, a, r, R, grid=20001):
    """Dual max_{s in [0,1]} (s r - 1) R - log2 E_P a_r^s, and the maximizer."""
    s = np.linspace(0, 1, grid)
    vals = (s * r - 1) * R - np.log2((P[None, :] * a[None, :] ** s[:, None]).sum(1))
    i = int(np.argmax(vals))
    return vals[i], s[i]


def exps(P, W, p, R):
    out = {}
    avg, joint = [], []
    for r in (2, p):
        a = a_r(P, W, r)
        prim = F_minus_R_primal_binary(P, a, r, R)
        dual, sstar = F_minus_R_dual(P, a, r, R)
        out[r] = dict(primal=prim, dual=dual, sstar=sstar)
        avg.append(dual)
        joint.append((r - 1) * R - np.log2(np.sum(P * a)))
    out['E_avg'] = max(min(avg), 0.0)
    out['E_joint'] = max(min(joint), 0.0)
    return out


def thresholds(P, W, p):
    """Rates at which the average / joint exponents become positive."""
    f_avg = lambda R: min(F_minus_R_dual(P, a_r(P, W, r), r, R)[0] for r in (2, p))
    f_joint = lambda R: min((r - 1) * R - np.log2(np.sum(P * a_r(P, W, r))) for r in (2, p))
    return brentq(f_avg, 1e-9, 60.0, xtol=1e-7), brentq(f_joint, 1e-9, 60.0, xtol=1e-9)


def show(name, P, W, p, rates):
    ta, tj = thresholds(P, W, p)
    print('%s, p=%g: threshold(avg)=%.5f  threshold(joint)=D_p(W||P_Y|P)=%.5f' % (name, p, ta, tj))
    for R in rates:
        e = exps(P, W, p, R)
        print('  R=%.3f  E_avg=%.5f  E_joint=%.5f  s*_2=%.4f  s*_p=%.4f  |primal-dual|=%.1e,%.1e' % (
            R, e['E_avg'], e['E_joint'], e[2]['sstar'], e[p]['sstar'],
            abs(e[2]['primal'] - e[2]['dual']), abs(e[p]['primal'] - e[p]['dual'])))


if __name__ == '__main__':
    # Example A: identity channel of 2026-12-12-codex-new-r1-h.md, P=(1/64,63/64), p=3
    show('identity P=(1/64,63/64)', np.array([1 / 64, 63 / 64]), np.eye(2), 3,
         (2.5, 3.0, 13 / 4, 4.0, 6.0, 8.0, 12.0))
    # Example B: BSC(0.1), uniform input, p=4
    d = 0.1
    show('BSC(0.1) uniform', np.array([0.5, 0.5]), np.array([[1 - d, d], [d, 1 - d]]), 4,
         (0.4, 0.6, 1.0, 2.0))
    # Example C: asymmetric binary channel, non-uniform input, p=3
    show('asym W=[[.9,.1],[.3,.7]], P=(.2,.8)', np.array([0.2, 0.8]),
         np.array([[0.9, 0.1], [0.3, 0.7]]), 3, (0.3, 0.5, 1.0, 2.0))
    # Example D: same identity channel at order p = 2 (Claim 5): E_C D_2 vs joint D_2
    show('identity P=(1/64,63/64)', np.array([1 / 64, 63 / 64]), np.eye(2), 2,
         (0.9, 1.1, 1.3, 1.5, 2.0))
