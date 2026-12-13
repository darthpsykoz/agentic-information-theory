"""Referee checks for the rank-two zero/positive key-rate test
(attempt 2026-12-12-codex-parallel-r1-c.md).  Run: python3 rank_two_referee.py
Deterministic seeds.  Requires numpy, scipy.  Entropies in bits."""
from fractions import Fraction as Fr
from itertools import product
import numpy as np
from scipy.optimize import minimize

LN2 = np.log(2.0)
rng = np.random.default_rng(20261212)


def H(p):
    p = np.asarray(p, float).ravel(); p = p[p > 1e-300]
    return float(-(p * np.log2(p)).sum())


def mi_2d(J):  # I(A;B) for joint matrix J
    return H(J.sum(1)) + H(J.sum(0)) - H(J)


def cmi_xy_given_z(P):  # P[x,y,z]
    return sum(P[:, :, z].sum() * mi_2d(P[:, :, z] / P[:, :, z].sum())
               for z in range(P.shape[2]) if P[:, :, z].sum() > 0)


# ---------------------------------------------------------------- the test
def rank_two_test(Pxyz, ngrid=20001, tol=1e-10):
    Pxyz = np.asarray(Pxyz, float)
    mu = Pxyz.sum((0, 1)); keep = mu > 0
    Pxyz, mu = Pxyz[:, :, keep], mu[keep]
    P = Pxyz.sum(2); p, q = P.sum(1), P.sum(0)
    post = [Pxyz[:, :, z] / mu[z] for z in range(len(mu))]
    diffs = np.array([(Q - P).ravel() for Q in post])
    sv = np.linalg.svd(diffs, compute_uv=False)
    out = dict(P=P, p=p, q=q, mu=mu)
    if sv[0] < tol:  # Eve independent of (X,Y)
        out.update(rank=1, zero=np.allclose(P, np.outer(p, q), atol=1e-12)); return out
    if len(sv) > 1 and sv[1] > 1e-9 * sv[0]:
        out.update(rank='>2', zero=None); return out
    D = np.linalg.svd(diffs)[2][0].reshape(P.shape)
    t = diffs @ D.ravel()
    a, b = D.sum(1), D.sum(0); C = P - np.outer(p, q)
    out.update(rank=2, D=D, t=t, a=a, b=b, C=C)
    if np.abs(C).max() < tol:
        out.update(zero=True, reason='independent'); return out
    ab = np.outer(a, b)
    if np.abs(ab).max() < tol:
        out.update(zero=False, reason='a or b zero'); return out
    kappa = (C * ab).sum() / (ab * ab).sum()
    resC = np.abs(C - kappa * ab).max()
    R = D - np.outer(a, q) - np.outer(p, b)
    lam = (R * ab).sum() / (ab * ab).sum(); resD = np.abs(R - lam * ab).max()
    out.update(kappa=kappa, lam=lam, resC=resC, resD=resD)
    if resC > 1e-9 or kappa <= tol:
        out.update(zero=False, reason='(2a) fails: C not kappa*ab^T with kappa>0'); return out
    if resD > 1e-9:
        out.update(zero=False, reason='(2b) fails'); return out
    sup = P > 1e-15; u = D[sup] / P[sup]; lo, hi = u.min(), u.max()
    v = np.linspace(lo, hi, ngrid)[1:-1]
    F = (mu[None, :] * t[None, :] ** 2 / (1 + v[:, None] * t[None, :])).sum(1)
    Delta = 1 + lam * v - kappa * v ** 2
    g = Delta * F - kappa
    i = int(np.argmin(g))
    out.update(I=(lo, hi), min_margin=g[i], argmin=v[i], u=u, sup=sup,
               zero=bool(g[i] >= -1e-12), reason='(3) checked on grid')
    return out


def certificate(res):
    kappa, lam, P, D = res['kappa'], res['lam'], res['P'], res['D']
    al, be = sorted(np.roots([1, -lam, -kappa]).real)
    pi = {al: be / (be - al), be: -al / (be - al)}
    slices = {j: P + j * D for j in (al, be)}
    return al, be, pi, slices


# ---------------------------------------------------------------- example of Claim 4
def example_exact():
    S = {}
    for t, m in ((Fr(-1, 2), Fr(2, 3)), (Fr(1), Fr(1, 3))):
        S[t] = [[m * (1 + (i + j) * t / 3 + Fr(i * j, 25)) / 4 for j in (1, -1)] for i in (1, -1)]
    return S


def check_example():
    S = example_exact()
    print('== Claim 4 example (sign order +,-) ==')
    for t, M in S.items():
        print(' z=', t, ' slice*900 =', [[int(x * 900) if (x * 900).denominator == 1 else x * 900 for x in r] for r in M],
              ' min cell', min(min(r) for r in M))
    assert S[Fr(-1, 2)] == [[Fr(106, 900), Fr(144, 900)], [Fr(144, 900), Fr(206, 900)]]
    assert S[Fr(1)] == [[Fr(128, 900), Fr(72, 900)], [Fr(72, 900), Fr(28, 900)]]
    # exact two-point test margin (7-9v)/50 at v=25/39
    v = Fr(25, 39)
    lhs = Fr(1, 2) * (1 - Fr(9, 25) * v * v) - Fr(9, 25) * (1 - v / 2) * (1 + v)
    assert lhs == (7 - 9 * v) / 50 == Fr(8, 325)
    print(' exact margin at v=25/39:', lhs)
    Pz = np.zeros((2, 2, 2))
    for k, (t, M) in enumerate(S.items()):
        Pz[:, :, k] = np.array(M, dtype=float)
    return Pz


def less_noisy_sampling(res, trials=20000, kU=(2, 3), opt_starts=40):
    """min over sampled (U, input law on support) of I(U;Z)-I(U;J)."""
    mu, t, u = res['mu'], res['t'], res['u']
    al, be, pi, _ = certificate(res)
    W = mu[None, :] * (1 + u[:, None] * t[None, :])          # cells x z
    V = np.array([[pi[al] * (1 + al * uu), pi[be] * (1 + be * uu)] for uu in u])
    assert np.allclose(W.sum(1), 1) and np.allclose(V.sum(1), 1) and W.min() > -1e-12 and V.min() > -1e-12

    def gap(Q):  # Q[u,cell]
        return mi_2d(Q @ W) - mi_2d(Q @ V)
    best = np.inf
    for _ in range(trials):
        k = kU[rng.integers(len(kU))]
        Q = rng.dirichlet(np.full(k * len(u), 0.3)).reshape(k, len(u))
        best = min(best, gap(Q))
    # adversarial local optimisation
    for _ in range(opt_starts):
        k = 2
        x0 = rng.normal(size=k * len(u))
        f = lambda x: gap((np.exp(x) / np.exp(x).sum()).reshape(k, len(u)))
        r = minimize(f, x0, method='Nelder-Mead', options=dict(maxiter=4000, xatol=1e-12, fatol=1e-15))
        best = min(best, r.fun)
    # concavity of G(v)=H(W(v))-H(V(v)) on the score interval
    vs = np.linspace(u.min(), u.max(), 4001)
    G = np.array([H(mu * (1 + v * t)) - H([pi[al] * (1 + al * v), pi[be] * (1 + be * v)]) for v in vs])
    second = G[2:] - 2 * G[1:-1] + G[:-2]
    return best, second.max()


def ggk_tests_example(Pz, n_max=2, tilts=200):
    """Hostile: search GGK (43) with deterministic sets (n=1,2 exhaustive) and with
    random tilts + random binary stochastic preprocessing.  Any pass => S>0."""
    def bc_condition(PAB_Z):  # PAB_Z[a,b,z], a,b in {0,1}
        lhs = np.sqrt(PAB_Z[0, 0] * PAB_Z[1, 1]).sum()
        rhs = np.sqrt(PAB_Z[0, 1].sum() * PAB_Z[1, 0].sum())
        return lhs - rhs
    worst = -np.inf; count = 0
    for n in range(1, n_max + 1):
        Pn = Pz
        for _ in range(n - 1):
            Pn = np.einsum('abz,cdw->acbdzw', Pn, Pz).reshape(Pn.shape[0] * 2, Pn.shape[1] * 2, -1)
        nx = Pn.shape[0]
        labs = list(product((0, 1, 2), repeat=nx))  # 0: unused, 1: set1, 2: set2
        labs = [L for L in labs if 1 in L and 2 in L]
        for LA in labs:
            iA = [np.array(LA) == 1, np.array(LA) == 2]
            for LB in labs:
                iB = [np.array(LB) == 1, np.array(LB) == 2]
                M = np.array([[Pn[iA[i]][:, iB[j]].sum((0, 1)) for j in range(2)] for i in range(2)])
                worst = max(worst, bc_condition(M)); count += 1
    # tilts + random stochastic binary preprocessing, n = 1 and 2
    for n in (1, 2):
        Pn = Pz if n == 1 else np.einsum('abz,cdw->acbdzw', Pz, Pz).reshape(4, 4, -1)
        for _ in range(tilts):
            l = np.exp(rng.normal(scale=2, size=Pn.shape[0])); r = np.exp(rng.normal(scale=2, size=Pn.shape[1]))
            Pt = Pn * l[:, None, None] * r[None, :, None]; Pt /= Pt.sum()
            for _ in range(50):
                A = rng.uniform(size=Pn.shape[0]); B = rng.uniform(size=Pn.shape[1])
                KA = np.stack([A, 1 - A]); KB = np.stack([B, 1 - B])
                M = np.einsum('ax,by,xyz->abz', KA, KB, Pt)
                worst = max(worst, bc_condition(M)); count += 1
    return worst, count


def intrinsic_example():
    """I(X;Y|W)=E phi(r), r=E[t_Z|W]; mean-zero laws on [-1/2,1] are exactly the
    posterior-mean laws of degradations (convex order), so I(X;Y downarrow Z)
    = lower convex envelope of phi at 0 (two-point laws suffice)."""
    def phi(r):
        M = np.array([[(1 + (i + j) * r / 3 + i * j / 25) / 4 for j in (1, -1)] for i in (1, -1)])
        return mi_2d(M)
    lo = np.linspace(-0.5, 0, 2001)[:-1]; hi = np.linspace(0, 1, 4001)[1:]
    fl = np.array([phi(x) for x in lo]); fh = np.array([phi(x) for x in hi])
    w = hi[None, :] / (hi[None, :] - lo[:, None])  # weight on lo
    val = w * fl[:, None] + (1 - w) * fh[None, :]
    val = np.minimum(val.min(), phi(0.0))
    return float(val), phi(0.0)


# ---------------------------------------------------------------- other sources
def pgr_source():
    M = {0: [[5, 2], [2, 0]], 1: [[0, 2], [2, 5]], 2: [[5, 4], [4, 5]]}
    P = np.zeros((2, 2, 3))
    for z, m in M.items():
        P[:, :, z] = np.array(m) / 36
    return P


def latent_source(m, b, c, eve):  # eve[l,z], l in (+1,-1)
    P = np.zeros((2, 2, eve.shape[1]))
    for li, l in enumerate((1, -1)):
        for xi, i in enumerate((1, -1)):
            for yi, j in enumerate((1, -1)):
                P[xi, yi, :] += 0.5 * (1 + i * m * l + j * b * l + i * j * c) / 4 * eve[li]
    return P


def max_violation_of_1(Pxyz, l, r):
    """max over centered f,g (unit norm) of 4E[fg]-E[(E[f+g|Z])^2] under tilt."""
    Pt = Pxyz * l[:, None, None] * r[None, :, None]; Pt /= Pt.sum()
    nx, ny, nz = Pt.shape; P = Pt.sum(2); p, q = P.sum(1), P.sum(0)
    # variables w=(f,g); E fg = f^T P g ; E[f+g|z] = sum_xy Pt[x,y,z](f_x+g_y)/mu_z
    mu = Pt.sum((0, 1))
    Bz = np.concatenate([Pt.sum(1), Pt.sum(0)], axis=0) / np.sqrt(mu)[None, :]  # (nx+ny) x nz
    Q = np.zeros((nx + ny, nx + ny)); Q[:nx, nx:] = 2 * P; Q[nx:, :nx] = 2 * P.T
    Q -= Bz @ Bz.T
    # restrict to centered subspace: f.p=0, g.q=0
    Cc = np.zeros((nx + ny, 2)); Cc[:nx, 0] = p; Cc[nx:, 1] = q
    Nsp = np.linalg.svd(Cc.T)[2][2:].T
    ev, evec = np.linalg.eigh(Nsp.T @ Q @ Nsp)
    w = Nsp @ evec[:, -1]
    return ev[-1], w[:nx], w[nx:], Pt


def ggk_weak_bias_pass(Pt, f, g, eps):
    scale = max(np.abs(f).max(), np.abs(g).max()); f = f / scale; g = g / scale
    KA = np.stack([(1 + eps * f) / 2, (1 - eps * f) / 2]); KB = np.stack([(1 + eps * g) / 2, (1 - eps * g) / 2])
    M = np.einsum('ax,by,xyz->abz', KA, KB, Pt)
    return np.sqrt(M[0, 0] * M[1, 1]).sum() - np.sqrt(M[0, 1].sum() * M[1, 0].sum())


def targeted_witness(P, res):
    """Tilt l=1+K e_x0, r=1+K e_y0 towards the extreme cell on the side of the bad
    score v*, bisect K so the tilted mean score equals v*, then test (1) and GGK."""
    D, Pm, sup, vstar = res['D'], res['P'], res['sup'], res['argmin']
    sc = np.where(sup, D / np.where(sup, Pm, 1), np.nan)
    x0, y0 = np.unravel_index(np.nanargmax(sc) if vstar > 0 else np.nanargmin(sc), Pm.shape)
    def v_of(K):
        l = np.ones(Pm.shape[0]); r = np.ones(Pm.shape[1]); l[x0] += K; r[y0] += K
        return (l @ D @ r) / (l @ Pm @ r), l, r
    lo, hi = 0.0, 1.0
    while (v_of(hi)[0] - vstar) * (v_of(0)[0] - vstar) > 0 and hi < 1e12:
        hi *= 4
    for _ in range(200):
        mid = (lo + hi) / 2
        if (v_of(mid)[0] - vstar) * (v_of(lo)[0] - vstar) > 0: lo = mid
        else: hi = mid
    _, l, r = v_of((lo + hi) / 2)
    lamx, f, g, Pt = max_violation_of_1(P, l, r)
    if lamx <= 0: return False
    return any(ggk_weak_bias_pass(Pt, f, g, e) > 0 for e in (1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4))


def random_binary_eve_sweep(N=400, nx=2, ny=2):
    stats = dict(zero=0, pos=0, pos_witnessed=0, zero_cert_ok=0)
    for k in range(N):
        # bias the generator towards near-threshold sources: latent-type mixtures
        P = rng.dirichlet(np.full(nx * ny * 2, 1.0)).reshape(nx, ny, 2)
        if k % 2:  # half of them: build from a (P,D) line that satisfies (2)
            pz = rng.dirichlet([1] * nx); qz = rng.dirichlet([1] * ny)
            aa = rng.normal(size=nx); aa -= aa.mean(); bb = rng.normal(size=ny); bb -= bb.mean()
            kap = rng.uniform(0.05, 1.5); lamb = rng.normal(scale=0.5)
            P0 = np.outer(pz, qz) + kap * np.outer(aa, bb)
            D0 = np.outer(aa, qz) + np.outer(pz, bb) + lamb * np.outer(aa, bb)
            aa *= rng.uniform(0.05, 0.6) / np.abs(aa).max() * pz.min(); bb *= rng.uniform(0.05, 0.6) / np.abs(bb).max() * qz.min()
            P0 = np.outer(pz, qz) + kap * np.outer(aa, bb)
            D0 = np.outer(aa, qz) + np.outer(pz, bb) + lamb * np.outer(aa, bb)
            if (P0 <= 0).any():
                continue
            u0 = D0 / P0  # scores; feasible t: 1 + t*u0 >= 0
            tmax_p = 1 / max(-u0.min(), 1e-12); tmax_m = 1 / max(u0.max(), 1e-12)
            tp = rng.uniform(0.02, 1) * tmax_p; tm = rng.uniform(0.02, 1) * tmax_m
            m_minus = tp / (tm + tp)
            P = np.stack([m_minus * (P0 - tm * D0), (1 - m_minus) * (P0 + tp * D0)], axis=2)
        res = rank_two_test(P)
        if res['zero']:
            stats['zero'] += 1
            if res.get('reason') == 'independent':
                stats['zero_cert_ok'] += 1; continue
            al, be, pi, sl = certificate(res)
            ok = all(np.allclose(S, np.outer(S.sum(1), S.sum(0)), atol=1e-12) and S.min() > -1e-12 for S in sl.values())
            gapmin, conc = less_noisy_sampling(res, trials=300, opt_starts=2)
            if ok and gapmin > -1e-9 and conc < 1e-12:
                stats['zero_cert_ok'] += 1
            else:
                print('  !! certificate problem', ok, gapmin, conc)
        else:
            stats['pos'] += 1
            # find a tilt violating (1), then confirm a finite-eps GGK pass
            found = False
            tries = [(np.ones(nx), np.ones(ny))]
            if 'argmin' in res:
                # tilts concentrating on extreme cells to reach the bad score
                for _ in range(300):
                    tries.append((np.exp(rng.normal(scale=3, size=nx)), np.exp(rng.normal(scale=3, size=ny))))
            for l, r in tries:
                lamx, f, g, Pt = max_violation_of_1(P, l, r)
                if lamx > 1e-10:
                    for eps in (1e-1, 3e-2, 1e-2, 3e-3, 1e-3):
                        if ggk_weak_bias_pass(Pt, f, g, eps) > 0:
                            found = True; break
                if found:
                    break
            if not found and 'argmin' in res:
                found = targeted_witness(P, res)
            if not found:
                print('  unwitnessed positive verdict:', res.get('reason'), 'margin', res.get('min_margin'), 'kappa', res.get('kappa'), 'max|C|', np.abs(res['C']).max() if 'C' in res else None, 'max viol (1) untilted', max_violation_of_1(P, np.ones(P.shape[0]), np.ones(P.shape[1]))[0])
            stats['pos_witnessed'] += found
    return stats


def main():
    Pz = check_example()
    res = rank_two_test(Pz)
    print(' kappa=%.6f lam=%.2e resC=%.1e resD=%.1e I=(%.6f,%.6f) min margin %.6f at v=%.4f -> zero=%s'
          % (res['kappa'] * 1, res['lam'], res['resC'], res['resD'], *res['I'], res['min_margin'], res['argmin'], res['zero']))
    al, be, pi, sl = certificate(res)
    print(' certificate roots (unnormalised D):', al, be, ' pi:', pi[al], pi[be])
    for j, S in sl.items():
        print('  P+jD =', np.round(S, 6).tolist(), ' product?', np.allclose(S, np.outer(S.sum(1), S.sum(0))))
    gapmin, conc = less_noisy_sampling(res)
    print(' less-noisy: min sampled I(U;Z)-I(U;J) = %.3e ; max discrete 2nd diff of G = %.3e' % (gapmin, conc))
    worst, cnt = ggk_tests_example(Pz)
    print(' GGK (43) hostile search: %d tests, max(lhs-rhs) = %.3e (must be <=0)' % (cnt, worst))
    for (l, r) in [(np.ones(2), np.ones(2))] + [(np.exp(rng.normal(scale=3, size=2)), np.exp(rng.normal(scale=3, size=2))) for _ in range(20000)]:
        lv = max_violation_of_1(Pz, l, r)[0]
        if lv > 1e-12:
            print('  !! violation of (1) at tilt', l, r, lv)
            break
    else:
        print(' (1) holds on 20001 random tilts (max eigenvalue <= 0)')
    ii, phi0 = intrinsic_example()
    print(' I(X;Y)=%.6e  I(X;Y|Z)=%.6e  I(X;Y downarrow Z)~%.6e  (claimed lower bound %.6e)'
          % (mi_2d(Pz.sum(2)), cmi_xy_given_z(Pz), ii, 1 / (45000 * LN2)))

    print('== PGR source ==')
    r = rank_two_test(pgr_source())
    print(' rank', r['rank'], 'kappa %.4f lam %.2e resC %.1e resD %.1e min margin %.4e -> zero=%s'
          % (r['kappa'], r['lam'], r['resC'], r['resD'], r['min_margin'], r['zero']))
    print('== PGR App. G erasure family, t=1/3 (threshold eps=16/25=0.64) ==')
    d = 5 / 9
    for eps in (0.5, 0.6, 0.63, 0.639, 0.641, 0.65, 0.8):
        eve = np.array([[1 - eps, eps, 0], [0, eps, 1 - eps]])
        print('  eps=%.3f zero=%s' % (eps, rank_two_test(latent_source(d, d, 2 * d - 1, eve))['zero']))
    print('== random symmetric latent channels: test vs Dec-3 threshold s>=c/(mb) ==')
    agree = tot = 0
    for _ in range(300):
        m, b = rng.uniform(0.2, 0.95, 2); c = rng.uniform(0.01, 1) * min(1 - m + b, 1 - b + m, 1, (m * b) * 1.2)
        # check law nonneg
        if min(1 + i * m * l + j * b * l + i * j * c for i in (1, -1) for j in (1, -1) for l in (1, -1)) <= 0:
            continue
        k = 2; w = rng.dirichlet([1] * k); rel = rng.uniform(0, 1, k)
        eve = np.zeros((2, 2 * k))
        for h in range(k):
            eve[0, 2 * h] = w[h] * (1 + rel[h]) / 2; eve[0, 2 * h + 1] = w[h] * (1 - rel[h]) / 2
            eve[1, 2 * h] = w[h] * (1 - rel[h]) / 2; eve[1, 2 * h + 1] = w[h] * (1 + rel[h]) / 2
        s = (w * rel ** 2).sum()
        tst = rank_two_test(latent_source(m, b, c, eve))['zero']
        tot += 1; agree += (tst == (s >= c / (m * b) - 1e-9))
    print('  agreement %d/%d' % (agree, tot))
    print('== random binary-Eve 2x2 and 3x3 sources: both directions ==')
    print('  2x2:', random_binary_eve_sweep(400, 2, 2))
    print('  3x3:', random_binary_eve_sweep(400, 3, 3))


if __name__ == '__main__':
    main()
