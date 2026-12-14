"""Referee-2 numerical attack on 2026-12-13-codex-scheduled.md (grid quadrature, numpy/scipy).

(a) local optimisation of N(X+Y)/(N(X)+N(Y)) over pairs of piecewise log-linear (2-4 pieces)
    log-concave densities, many random starts, Nelder-Mead;
(b) every intermediate inequality of the proof evaluated on random and optimiser-found pairs:
    Claim 1 (G <= s(1-x^2/9)), the Gini identity G_S = G_X+G_Y-H, H >= G_X G_Y/(G_X+G_Y),
    a1+a2 = 1/H, T_X <= a1 <= 1/G_X, a2 <= 1/G_Y, T_S >= H a1 a2, bound (1) for S, and the
    final inequality chain.
Grid: midpoint values with step DX on [-W, W]; accuracy is checked on closed-form benchmarks.
Usage: python referee2_optimizer.py [n_starts] [seed]
"""
import sys
import numpy as np
from scipy.signal import fftconvolve
from scipy.optimize import minimize

DX = 0.004
W = 70.0
GRID = np.arange(-W + DX / 2, W, DX)


def density(params, k):
    """params: a, log-lengths (k), first slope, log-gaps of slopes (k-1). Last piece is
    length exp(.) too (can be long => effectively a half-line exponential)."""
    a = params[0]
    lens = np.exp(np.clip(params[1:1 + k], -6, 4))
    sl = [params[1 + k]]
    for g in params[2 + k:1 + 2 * k]:
        sl.append(sl[-1] - np.exp(np.clip(g, -8, 4)))
    knots = a + np.concatenate([[0], np.cumsum(lens)])
    if knots[-1] > W - 1 or a < -W + 1:
        return None
    logf = np.full(GRID.shape, -np.inf)
    val = 0.0
    for i in range(k):
        m = (GRID >= knots[i]) & (GRID < knots[i + 1])
        logf[m] = val + sl[i] * (GRID[m] - knots[i])
        val += sl[i] * lens[i]
    if not np.isfinite(logf).any():
        return None
    logf -= logf.max()
    f = np.exp(logf)
    f /= f.sum() * DX
    return f


def ent(f):
    g = f[f > 0]
    return -np.sum(g * np.log(g)) * DX


def quantities(f, g):
    """All proof quantities for X~f, Y~g (grid)."""
    out = {}
    S = fftconvolve(f, g) * DX                       # density of X+Y on a 2x grid
    S = np.clip(S, 0, None)
    hX, hY, hS = ent(f), ent(g), ent(S)
    out['ratio'] = np.exp(2 * hS) / (np.exp(2 * hX) + np.exp(2 * hY))
    for name, p, hp in (('X', f, hX), ('Y', g, hY)):
        Z = np.clip(fftconvolve(p, p[::-1]) * DX, 0, None)  # density of X-X'
        n = len(Z) // 2                                   # index of 0 (odd length)
        zpos = Z[n:]
        U = 1 - 2 * (np.cumsum(zpos) - (zpos[0] + zpos) / 2) * DX   # P(|Z|>t), t=j*DX, trapezoid
        U = np.clip(U, 0, 1)
        out['U' + name] = U
        out['dU' + name] = 2 * zpos                                  # -U'(t) = 2 f_Z(t) exactly
        out['G' + name] = np.sum(np.abs(np.arange(-n, n + 1)) * DX * Z) * DX
        out['T' + name] = 2 * np.sum(p * p) * DX
        out['s' + name] = np.exp(hp - 1)
        out['h' + name] = hp
        out['M' + name] = p.max()
    ZS = np.clip(fftconvolve(S, S[::-1]) * DX, 0, None)
    nS = len(ZS) // 2
    out['GS'] = np.sum(np.abs(np.arange(-nS, nS + 1)) * DX * ZS) * DX
    out['TS'] = 2 * np.sum(S * S) * DX
    out['hS'] = hS
    out['MS'] = S.max()
    m = min(len(out['UX']), len(out['UY']))
    U, V = out['UX'][:m], out['UY'][:m]
    trap = lambda a: (a.sum() - 0.5 * a[0]) * DX          # trapezoid on [0, inf)
    out['H'] = trap(U * V)
    dU, dV = out['dUX'][:m], out['dUY'][:m]
    out['a1'] = trap(dU * V) / out['H']
    out['a2'] = trap(U * dV) / out['H']
    out['TS_from_UV'] = trap(dU * dV)
    return out


def checks(q):
    """Return dict of slacks (should be >= -tol) for every proof inequality; X is relabelled
    to have the larger Gini mean."""
    sl = {}
    for n in 'XY':
        x = max(0.0, 1 - q['s' + n] * q['T' + n])
        sl['C1_' + n] = q['s' + n] * (1 - x * x / 9) - q['G' + n]
        sl['C1range_' + n] = (1 - 2 / np.e) - x
    big, small = ('X', 'Y') if q['GX'] >= q['GY'] else ('Y', 'X')
    a1, a2 = (q['a1'], q['a2']) if big == 'X' else (q['a2'], q['a1'])
    Gb, Gs = q['G' + big], q['G' + small]
    sl['GiniIdentity(abs err)'] = -abs(q['GS'] - (Gb + Gs - q['H']))
    sl['H>=GbGs/(Gb+Gs)'] = q['H'] - Gb * Gs / (Gb + Gs)
    sl['a1+a2=1/H(abs err)'] = -abs(a1 + a2 - 1 / q['H'])
    sl['a1>=T_big'] = a1 - q['T' + big]
    sl['a1<=1/G_big'] = 1 / Gb - a1
    sl['a2<=1/G_small'] = 1 / Gs - a2
    sl['TS>=H a1 a2'] = q['TS'] - q['H'] * a1 * a2
    r = Gb / Gs
    L = (r + 2) / 3 * Gs
    if L * q['MS'] <= 0.5:
        sl['bound(1)'] = np.log(2 * L) + 0.5 + (q['GS'] - L * L * q['TS']) / (2 * L) - q['hS']
    sl['Jensen h<=2+log(G/2)'] = 2 + np.log(q['GS'] / 2) - q['hS']
    sl['ratio<=2'] = 2 - q['ratio']
    return sl


def rand_params(rng, k):
    p = [rng.uniform(-3, 3)]
    p += list(rng.uniform(-2, 3, size=k))
    p += [rng.uniform(-3, 3)]
    p += list(rng.uniform(-4, 2, size=k - 1))
    return np.array(p)


def neg_ratio(z, kx, ky):
    nx = 1 + 2 * kx
    f = density(z[:nx], kx); g = density(z[nx:], ky)
    if f is None or g is None:
        return 0.0
    S = np.clip(fftconvolve(f, g) * DX, 0, None)
    return -np.exp(2 * ent(S)) / (np.exp(2 * ent(f)) + np.exp(2 * ent(g)))


def benchmarks():
    E = np.where(GRID >= 0, np.exp(-np.clip(GRID, 0, None)), 0.0); E /= E.sum() * DX
    U = np.where((GRID >= 0) & (GRID < 1), 1.0, 0.0); U /= U.sum() * DX
    print('benchmark Exp - Exp  (exact 2)      :', quantities(E, E[::-1])['ratio'])
    print('benchmark Exp + Exp  (exact e^{2g}/2=1.586...):', quantities(E, E)['ratio'])
    print('benchmark U + U      (exact e/2=1.35914)  :', quantities(U, U)['ratio'])


if __name__ == '__main__':
    n_starts = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    benchmarks()
    worst = {}
    best = (0, None)
    for it in range(n_starts):
        kx, ky = rng.integers(2, 5), rng.integers(2, 5)
        z0 = np.concatenate([rand_params(rng, kx), rand_params(rng, ky)])
        res = minimize(neg_ratio, z0, args=(kx, ky), method='Nelder-Mead',
                       options={'maxiter': 600, 'xatol': 1e-5, 'fatol': 1e-7})
        nx = 1 + 2 * kx
        f = density(res.x[:nx], kx); g = density(res.x[nx:], ky)
        if f is None or g is None:
            continue
        q = quantities(f, g)
        for key, val in checks(q).items():
            if key not in worst or val < worst[key][0]:
                worst[key] = (val, q['ratio'])
        if q['ratio'] > best[0]:
            best = (q['ratio'], (kx, ky, res.x))
        print(f'start {it:3d} pieces=({kx},{ky}) start->opt ratio = {-neg_ratio(z0, kx, ky):.5f} -> {q["ratio"]:.6f}', flush=True)
    print('\nBEST ratio found: %.6f' % best[0])
    print('pieces and params of best:', best[1][0], best[1][1], np.array2string(best[1][2], precision=3))
    print('\nminimum slack of each proof inequality over optimiser endpoints (>= -grid error expected):')
    for key, (val, rat) in sorted(worst.items()):
        print(f'  {key:28s} {val: .3e}   (at pair with ratio {rat:.4f})')
