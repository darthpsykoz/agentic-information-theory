"""Referee-2 adversarial test of Claim 1 of 2026-12-13-codex-scheduled.md and of every
intermediate inequality in its proof, in quantile coordinates.

A log-concave density corresponds to a concave profile p(u)=f(Q(u)) >= 0 on (0,1); it is a
nonincreasing density iff p is nonincreasing.  We sample / optimise over
p(u) = min_i (c_i + m_i u)  (piecewise-linear concave), which covers piecewise log-linear
densities with arbitrary jumps at the endpoints, and compute everything by composite
Gauss-Legendre quadrature on a mesh graded towards both ends.
Usage: python referee2_claim1.py [n_random] [n_opt_starts] [seed]
"""
import sys
import numpy as np
from scipy.optimize import minimize

# graded composite Gauss-Legendre nodes on (0,1)
xg, wg = np.polynomial.legendre.leggauss(20)
edges = np.unique(np.concatenate([np.geomspace(1e-11, 0.5, 120), 1 - np.geomspace(1e-11, 0.5, 120)]))
# the two end cells of width 1e-11 are omitted (their contribution is < 1e-9 for every integrand)
U, WU = [], []
for a, b in zip(edges[:-1], edges[1:]):
    U.append((a + b) / 2 + (b - a) / 2 * xg); WU.append((b - a) / 2 * wg)
U = np.concatenate(U); WU = np.concatenate(WU)
I = lambda arr: float(np.sum(arr * WU))


def profile(params, monotone=False):
    """p(u) = min_i (alpha_i (1-u) + beta_i u), alpha_i, beta_i > 0: every concave
    piecewise-linear profile that is >= 0 at both ends arises this way (in the limit).
    monotone=True forces beta_i <= alpha_i, which gives exactly the nonincreasing ones
    (decreasing log-concave densities), with no interpolation."""
    k = len(params) // 2
    al = np.exp(np.clip(params[:k], -30, 30))
    if monotone:
        be = al / (1 + np.exp(-np.clip(params[k:], -30, 30)))
    else:
        be = np.exp(np.clip(params[k:], -30, 30))
    return np.min(al[:, None] * (1 - U)[None, :] + be[:, None] * U[None, :], axis=0)


def basic(p):
    h = -I(np.log(p)); s = np.exp(h - 1)
    G = 2 * I(U * (1 - U) / p); T = 2 * I(p)
    x = max(0.0, 1 - s * T)
    return h, s, G, T, x


def decreasing_rearrangement_profile(p):
    """Profile of the decreasing rearrangement: superlevel lengths are preserved, so
    p*(w) is the inverse of w -> |{x: f(x) > y}|.  In rank coordinates: the mass below
    level y equals the u-measure of {p<=y}; we sort p values weighted by du."""
    order = np.argsort(-p)                    # high density first = left end of f*
    ps = p[order]; ws = WU[order]
    # rank of each point in the rearranged law = cumulative mass of higher density
    ranks = np.cumsum(ws) - ws / 2
    return np.interp(U, ranks, ps)


def internals(p):
    """All Claim-1 internal quantities for a NONINCREASING profile, after scaling s=1."""
    h, s, G, T, x = basic(p)
    p = p * s                                  # scale X by 1/s:  p -> s p,  h -> 1
    ell = np.log((1 - U) / p)
    zero_mean = I(ell)
    pos = ell > 0
    q = U[pos].max() if pos.any() else 0.0     # ell nonincreasing; q = right end of {ell>0}
    A = I(np.clip(ell, 0, None)); Am = I(np.clip(-ell, 0, None))
    P = I(2 * U * np.clip(ell, 0, None))
    J = q * A - P
    D = -I(2 * U * ell)
    G1 = 2 * I(U * np.exp(ell))
    gain = I(2 * U * (np.exp(np.clip(ell, 0, None)) - 1))
    loss = I(2 * U * (1 - np.exp(-np.clip(-ell, 0, None))))
    R = (1 - q - A) * A + J
    sl = {
        'zero mean ell (abs)': -abs(zero_mean),
        'A+ = A- (abs)': -abs(A - Am),
        'G identity (abs)': -abs(G1 - G / s),
        'ell(0+)<=1': 1 - ell[0],
        'A<=q': q - A, 'A<=1-q': 1 - q - A, 'J>=0': J,
        'x<=D': D - x, 'D<=(2-q)A+J': (2 - q) * A + J - D, 'D<=1/2': 0.5 - D,
        'gain<=qA+A^2/2-J/2': q * A + A * A / 2 - J / 2 - gain,
        '1-G = loss-gain (abs)': -abs(1 - G1 - (loss - gain)),
    }
    if q >= 0.25:
        sl['loss>=A-A^2/3 (q>=1/4)'] = loss - (A - A * A / 3)
        sl['1-G>=A^2/6+R/2 (q>=1/4)'] = 1 - G1 - (A * A / 6 + R / 2)
        sl['D<=(1+A)A+R'] = (1 + A) * A + R - D
        if A < 2 / 9:
            sl['D^2<=3A^2/2+R (A<2/9)'] = 1.5 * A * A + R - D * D
    else:
        sl['loss>=A/2 (q<1/4)'] = loss - A / 2
        sl['D<=2A (q<1/4)'] = 2 * A - D
    sl['Claim1 1-G>=x^2/9'] = 1 - G1 - x * x / 9
    return sl, (q, A, x, D, G1)


def claim1_slack(p):
    h, s, G, T, x = basic(p)
    return 1 - G / s - x * x / 9, x, G / s


if __name__ == '__main__':
    n_rand = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    n_opt = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    rng = np.random.default_rng(int(sys.argv[3]) if len(sys.argv) > 3 else 7)
    # benchmarks
    for name, p in (('Exp', 1 - U), ('Uniform', np.ones_like(U)), ('Laplace', np.minimum(U, 1 - U)),
                    ('Gauss-like tent', np.minimum(2 * U, 2 - 2 * U) + 0.0)):
        print(f'{name:16s} 1-G/s-x^2/9 = {claim1_slack(p)[0]: .6f}  (x={claim1_slack(p)[1]:.4f}, G/s={claim1_slack(p)[2]:.6f})')
    worst = {}
    ratio_min = (np.inf, None)
    rear_viol = 0
    for it in range(n_rand):
        k = rng.integers(1, 5)
        params = rng.normal(0, 4, 2 * k)
        mono = rng.random() < 0.6
        p = profile(params, mono)
        if p is None:
            continue
        sl0, x, g = claim1_slack(p)
        if x > 1e-3 and sl0 / (x * x / 9) + 1 < ratio_min[0]:
            ratio_min = (sl0 / (x * x / 9) + 1, (x, g))
        worst.setdefault('Claim1 general (all p)', (np.inf,))
        if sl0 < worst['Claim1 general (all p)'][0]:
            worst['Claim1 general (all p)'] = (sl0, x, g)
        if not mono:
            ps = decreasing_rearrangement_profile(p)
            if basic(ps)[2] < basic(p)[2] - 1e-6:
                rear_viol += 1
            continue                     # internals only on exactly monotone profiles
        sl, info = internals(p)
        for key, val in sl.items():
            if key not in worst or val < worst[key][0]:
                worst[key] = (val,) + info
    for c0 in np.linspace(0.02, 0.98, 49):
        p = np.minimum(c0, 1 - U)                  # uniform block then exponential tail
        sl, info = internals(p)
        for key, val in sl.items():
            if key not in worst or val < worst[key][0]:
                worst[key] = (val,) + info
    print(f'\n{n_rand} random profiles (+49 flat-then-exponential profiles); rearrangement decreased G in {rear_viol} cases')
    print('min (1-G/s)/(x^2/9) over samples with x>1e-3:', ratio_min)
    print('minimum slack of each inequality (q, A, x, D, G at the worst sample):')
    for key, val in worst.items():
        print(f'  {key:30s} {val[0]: .3e}  ', np.round(val[1:], 4))
    # local optimisation of the Claim-1 slack ratio (1-G/s)/(x^2/9)
    best = (np.inf, None)
    for it in range(n_opt):
        k = rng.integers(2, 5)
        z0 = rng.normal(0, 4, 2 * k)
        def obj(z):
            p = profile(z, False)
            if p is None:
                return 1e3
            sl0, x, g = claim1_slack(p)
            return sl0 / (x * x / 9 + 1e-12) if x > 1e-3 else 1e3
        res = minimize(obj, z0, method='Nelder-Mead', options={'maxiter': 3000, 'fatol': 1e-10, 'xatol': 1e-8})
        if res.fun < best[0]:
            best = (res.fun, res.x)
    p = profile(best[1], False) if best[1] is not None else None
    if p is None:
        print('optimiser found no admissible profile'); sys.exit()
    print('\noptimised min of (1-G/s)/(x^2/9) - 1 over piecewise-linear concave profiles:', best[0],
          ' => min ratio', best[0] + 1, '; x, G/s =', claim1_slack(p)[1:])
