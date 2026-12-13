#!/usr/bin/env python3
"""kappa(h): sharp universal separation lower bound as a single linear program.

Entropy triple h = (h1, h2, h12) = (H(U), H(V), H(U,V)), alpha = H(U|V), beta = H(V|U), I = I(U;V).
Normalize rho* = 1.  Write nu_i = r * lambda_i (unnormalized Gray-Wyner time-sharing weights over the
trivial auxiliaries W_s in {const, U, V, UV}); then r = sum(nu) and all constraints are linear.

Gray-Wyner demand (times r):  D0 = nu1 h1 + nu2 h2 + nu3 h12,  D1 = nu0 h1 + nu2 alpha,  D2 = nu0 h2 + nu1 beta.
Channel supply (extracted from any JSCC code at ratio rho*; time fractions mu over phases
{const, U, V, UV}; s = rate splitting of private bits into the common message; p = const-phase hashes):
    D0 + s1 + s2 <= mu1 h1 + mu2 I  + mu3 h1
    D0 + s1 + s2 <= mu1 I  + mu2 h2 + mu3 h2
    D1 <= s1 + p1 + mu2 alpha,      D2 <= s2 + p2 + mu1 beta
    p1 <= mu0 h1,  p2 <= mu0 h2,  p1 + p2 <= mu0 h12,   sum(mu) = 1.
kappa(h) = max sum(nu).

Also provided: the Han-form variant LP_T (one mixed auxiliary W over trivial decompositions with
Han's deterministic-BC constraints), used as the upper-bound side for random graph channels.
"""
import math
import numpy as np
from scipy.optimize import linprog

# variable order: nu0..nu3, mu0..mu3, s1, s2, p1, p2
NV = 12


def _e(i, n=NV):
    v = np.zeros(n)
    v[i] = 1.0
    return v


def kappa(h1, h2, h12, use_uv=True, use_split=True, return_x=False):
    al, be, I = h12 - h2, h12 - h1, h1 + h2 - h12
    D0 = h1 * _e(1) + h2 * _e(2) + h12 * _e(3)
    D1 = h1 * _e(0) + al * _e(2)
    D2 = h2 * _e(0) + be * _e(1)
    rows = [D0 + _e(8) + _e(9) - (h1 * _e(5) + I * _e(6) + h1 * _e(7)),
            D0 + _e(8) + _e(9) - (I * _e(5) + h2 * _e(6) + h2 * _e(7)),
            D1 - _e(8) - _e(10) - al * _e(6),
            D2 - _e(9) - _e(11) - be * _e(5),
            _e(10) - h1 * _e(4), _e(11) - h2 * _e(4), _e(10) + _e(11) - h12 * _e(4)]
    bounds = [(0, None)] * NV
    if not use_uv:
        bounds[3] = (0, 0)
        bounds[7] = (0, 0)
    if not use_split:
        bounds[8] = (0, 0)
        bounds[9] = (0, 0)
    c = -np.r_[np.ones(4), np.zeros(8)]
    res = linprog(c, A_ub=np.array(rows), b_ub=np.zeros(len(rows)),
                  A_eq=np.array([np.r_[np.zeros(4), np.ones(4), np.zeros(4)]]), b_eq=[1],
                  bounds=bounds, method="highs")
    assert res.status == 0, res.message
    return (-res.fun, res.x) if return_x else -res.fun


def lp_T(h1, h2, h12):
    """Han-form LP over a single mixed auxiliary W on trivial decompositions (upper-bound side).
    Variables nu0..nu3 (GW, times r), mu0..mu3 (channel mixture).  Han constraints:
      D0 <= I1(mu), D0 <= I2(mu), D0 + D1 <= h1, D0 + D2 <= h2, D0 + D1 + D2 <= I_j(mu) + E(mu) (j=1,2)
    with I1 = h1 - (mu0 h1 + mu2 alpha), I2 = h2 - (mu0 h2 + mu1 beta), E = mu0 h12 + mu1 beta + mu2 alpha.
    Constant terms are multiplied by sum(mu) = 1 to keep the LP homogeneous."""
    al, be, I = h12 - h2, h12 - h1, h1 + h2 - h12
    n = 8
    e = lambda i: _e(i, n)  # noqa: E731
    D0 = h1 * e(1) + h2 * e(2) + h12 * e(3)
    D1 = h1 * e(0) + al * e(2)
    D2 = h2 * e(0) + be * e(1)
    musum = e(4) + e(5) + e(6) + e(7)
    I1 = h1 * musum - (h1 * e(4) + al * e(6))
    I2 = h2 * musum - (h2 * e(4) + be * e(5))
    E = h12 * e(4) + be * e(5) + al * e(6)
    rows = [D0 - I1, D0 - I2, D0 + D1 - h1 * musum, D0 + D2 - h2 * musum,
            D0 + D1 + D2 - I1 - E, D0 + D1 + D2 - I2 - E]
    c = -np.r_[np.ones(4), np.zeros(4)]
    res = linprog(c, A_ub=np.array(rows), b_ub=np.zeros(len(rows)),
                  A_eq=np.array([musum]), b_eq=[1], bounds=[(0, None)] * n, method="highs")
    assert res.status == 0, res.message
    return -res.fun


def R_priv(h1, h2, h12):
    return h12 / (h1 + h2)


def R_joint(h1, h2, h12):
    a, b = h12 - h2, h12 - h1
    if a <= 0 or b <= 0:
        return 1.0
    return 1 - (a * b * (h1 * b + h2 * a - a * b)) / (h1 * h2 * (a + b) ** 2)


def closed(h1, h2, h12):
    return max(R_priv(h1, h2, h12), R_joint(h1, h2, h12))


if __name__ == "__main__":
    print("spot checks (h1=1):")
    for (h2, h12) in [(1, 1.5), (1, 3 - math.sqrt(2)), (0.6, 1.3), (0.5, 1.2), (0.3, 1.1)]:
        k = kappa(1, h2, h12)
        print(f"  h2={h2:.4f} h12={h12:.4f}  closed={closed(1, h2, h12):.6f}  kappa={k:.6f}  "
              f"kappa(no UV, no split)={kappa(1, h2, h12, False, False):.6f}  LP_T={lp_T(1, h2, h12):.6f}")
    # grid scan over the open cone, normalized h1 = 1 >= h2
    N = 120
    worst_eq, best_gap, best_at, min_k, min_at, cnt = 0.0, 0.0, None, 9, None, 0
    worst_nouv = 0.0
    for i in range(1, N + 1):
        h2 = i / N
        for j in range(1, N):
            h12 = 1 + h2 * j / N  # strictly between max(h1,h2)=1 and h1+h2
            k = kappa(1, h2, h12)
            kt = lp_T(1, h2, h12)
            kn = kappa(1, h2, h12, False, False)
            cl = closed(1, h2, h12)
            worst_eq = max(worst_eq, abs(k - kt))
            worst_nouv = max(worst_nouv, abs(k - kn))
            assert k >= cl - 1e-9
            if k - cl > best_gap:
                best_gap, best_at = k - cl, (h2, h12, cl, k)
            if k < min_k:
                min_k, min_at = k, (h2, h12)
            cnt += 1
    print(f"grid points: {cnt}")
    print(f"max |kappa - LP_T| = {worst_eq:.2e}")
    print(f"max |kappa - kappa(no UV, no split)| = {worst_nouv:.2e}")
    print(f"max (kappa - closed) = {best_gap:.6f} at (h2, h12, closed, kappa) = {best_at}")
    print(f"min kappa on grid = {min_k:.6f} at {min_at}; (3-sqrt2)/2 = {(3 - math.sqrt(2)) / 2:.6f}")
