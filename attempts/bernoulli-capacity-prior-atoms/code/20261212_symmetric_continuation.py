#!/usr/bin/env python3
"""Symmetric KKT continuation for the n-sample Bernoulli (binomial) channel, float64.

Extends code/kkt_continuation.py (2026-12-01), which stalled at n = 76.  Differences:
  * symmetric (half-size) parametrisation, using uniqueness + symmetry + endpoint atoms
    (Zieder-Favano-Barletta-Dytso 2024): atoms 0, x_1<...<x_m<1/2, [1/2], mirrors, 1;
  * analytic Jacobian, least-squares Newton step with residual line search;
  * active set driven by a per-gap local-maximum search of the KKT function
    f(t) = D(Bin(n,t) || Q) in the angle coordinate t = 2 arcsin sqrt(theta);
  * the two structural moves seen for n <= 75 (centre birth, centre split) are handled
    explicitly; a general "insert at violating local max" move covers anything else.

For every n it records: k_n (atom count), V = I(prior) (nats), the KKT excess
max_theta f - V (dual certificate: V <= C_n <= V + excess, up to rounding),
the smallest interior "dip" V - min f between consecutive atoms, the smallest
"deficit" V - f at a non-atom local maximum, and the Newton residual.

FLOATING POINT ONLY.  Usage:  python 20261212_symmetric_continuation.py NMAX OUT.csv
"""
import sys, math
import numpy as np
from scipy.special import gammaln

LOG = np.log


_COLS = {}


def cols(ch):
    """Output alphabet of channel `ch`.  ch = n (int): Bin(n, theta).  ch = (n, lam):
    homotopy channel that shows Bin(n) w.p. 1-lam and Bin(n+1) w.p. lam, with the
    branch revealed (disjoint union of the two output alphabets).  Returns arrays
    (s, N, log-constant) over output symbols."""
    if ch not in _COLS:
        if isinstance(ch, tuple):
            n, lam = ch
            parts = [(n, 1 - lam), (n + 1, lam)]
        else:
            parts = [(ch, 1.0)]
        S, N, LC = [], [], []
        for nn, wt in parts:
            if wt <= 0:
                continue
            s = np.arange(nn + 1)
            S.append(s); N.append(np.full(nn + 1, nn))
            LC.append(math.log(wt) + gammaln(nn + 1) - gammaln(s + 1) - gammaln(nn - s + 1))
        _COLS[ch] = (np.concatenate(S).astype(float), np.concatenate(N).astype(float), np.concatenate(LC))
    return _COLS[ch]


def logpmf(ch, th):
    th = np.atleast_1d(np.asarray(th, float))
    s, N, lc = cols(ch)
    with np.errstate(divide="ignore", invalid="ignore"):
        a = np.where(s[None, :] == 0, 0.0, np.log(th)[:, None] * s[None, :])
        b = np.where((N - s)[None, :] == 0, 0.0, np.log1p(-th)[:, None] * (N - s)[None, :])
    return lc[None, :] + a + b


def full(x, w0, wx, wc, centre):
    th = [0.0] + list(x) + ([0.5] if centre else []) + [1 - v for v in x[::-1]] + [1.0]
    om = [w0] + list(wx) + ([wc] if centre else []) + list(wx[::-1]) + [w0]
    return np.array(th), np.array(om)


def logQ_of(n, th, om):
    LA = logpmf(n, th)
    m = LA.max(0)
    return m + np.log((om[:, None] * np.exp(LA - m[None, :])).sum(0))


def f_eval(n, grid, logQ):
    """f(theta) = D(P_theta || Q) on grid (nats)."""
    LG = logpmf(n, grid)
    PG = np.exp(LG)
    L = np.where(PG > 0, LG - logQ[None, :], 0.0)
    return (PG * L).sum(1)


def unpack(u, m, centre):
    x = u[:m]; w0 = u[m]; wx = u[m + 1:2 * m + 1]
    wc = u[2 * m + 1] if centre else 0.0
    V = u[-1]
    return x, w0, wx, wc, V


def system(n, u, m, centre, jac=True):
    x, w0, wx, wc, V = unpack(u, m, centre)
    th, om = full(x, w0, wx, wc, centre)
    K = len(th)
    s, Nn, _ = cols(n)
    LA = logpmf(n, th)
    A = np.exp(LA)
    mx = LA.max(0)
    logQ = mx + np.log((om[:, None] * np.exp(LA - mx[None, :])).sum(0))
    Qi = np.exp(-logQ)
    L = np.where(A > 0, LA - logQ[None, :], 0.0)
    inner = np.arange(1, K - 1)
    l1 = np.zeros_like(A); l2 = np.zeros_like(A)
    ti = th[inner][:, None]
    l1[inner] = s[None, :] / ti - (Nn - s)[None, :] / (1 - ti)
    l2[inner] = -s[None, :] / ti ** 2 - (Nn - s)[None, :] / (1 - ti) ** 2
    B = A * l1
    C = A * (l1 ** 2 + l2)
    f = (A * L).sum(1)
    g = (B * L).sum(1)
    # evaluation set: atom 0, x_1..x_m (indices 1..m), centre (index m+1)
    ev = [0] + list(range(1, m + 1)) + ([m + 1] if centre else [])
    xi = list(range(1, m + 1))
    F = np.concatenate([f[ev] - V, g[xi], [om.sum() - 1.0]])
    if not jac:
        return F, th, om, f, g
    # derivative of full (theta, omega) wrt reduced params
    P = len(u)
    dth = np.zeros((K, P)); dom = np.zeros((K, P))
    for j in range(m):
        dth[1 + j, j] = 1.0; dth[K - 2 - j, j] = -1.0
        dom[1 + j, m + 1 + j] = 1.0; dom[K - 2 - j, m + 1 + j] = 1.0
    dom[0, m] = 1.0; dom[K - 1, m] = 1.0
    if centre:
        dom[m + 1, 2 * m + 1] = 1.0
    # dQ/du = sum_k (A_k dom_k + om_k B_k dth_k)
    dQ = A.T @ dom + (om[:, None] * B).T @ dth          # (n+1, P)
    AQ = A * Qi[None, :]; BQ = B * Qi[None, :]
    dF = -(AQ[ev] @ dQ)                                  # via Q
    dG = -(BQ[xi] @ dQ)
    # explicit dependence of the evaluation point on its own position
    for r, k in enumerate(ev):
        if 1 <= k <= m:
            dF[r, k - 1] += g[k]
    fpp = (C * L).sum(1) + np.where(A > 0, B ** 2 / np.where(A > 0, A, 1), 0).sum(1)
    for r, k in enumerate(xi):
        dG[r, k - 1] += fpp[k]
    J = np.zeros((len(F), P))
    J[:len(ev)] = dF
    J[:len(ev), -1] = -1.0
    J[len(ev):len(ev) + m] = dG
    J[-1] = (dom.sum(0))
    return F, J


def newton(n, u, m, centre, iters=150, tol=2e-14, free=40, growth=10.0):
    """Least-squares Newton.  A full step is accepted non-monotonically (up to `free`
    times) as long as it keeps the atoms ordered and the residual finite and < 10x;
    otherwise backtrack on the max-norm residual."""
    res = np.inf
    best = (u, np.inf)
    for it in range(iters):
        F, J = system(n, u, m, centre)
        res = np.abs(F).max()
        if res < best[1]:
            best = (u, res)
        if res < tol:
            break
        d = np.linalg.lstsq(J, -F, rcond=1e-15)[0]
        lam = 1.0
        accepted = False
        while lam > 1e-8:
            un = u + lam * d
            x = un[:m]
            ok = (m == 0 or (x[0] > 0 and x[-1] < 0.5 and np.all(np.diff(x) > 0)))
            if ok:
                Fn = system(n, un, m, centre, jac=False)[0]
                rn = np.abs(Fn).max()
                if np.isfinite(rn) and (rn < (1 - 1e-4 * lam) * res or
                                        (lam == 1.0 and free > 0 and rn < growth * res)):
                    if not rn < (1 - 1e-4 * lam) * res:
                        free -= 1
                    accepted = True
                    break
            lam *= 0.5
        if not accepted:
            break
        u = un
    F = system(n, u, m, centre, jac=False)[0]
    r = np.abs(F).max()
    if r > best[1]:
        return best
    return u, r


def ang(th):
    return 2 * np.arcsin(np.sqrt(th))


def th_of(t):
    return np.sin(t / 2) ** 2


def scan(n, th, om, V, per_gap=48):
    """For each gap between consecutive atoms in [0, 1/2]: min of f, and interior local maxima."""
    logQ = logQ_of(n, th, om)
    half = th[th <= 0.5 + 1e-15]
    tt = ang(half)
    if tt[-1] < math.pi / 2 - 1e-12:
        tt = np.append(tt, math.pi / 2)          # last gap ends at the symmetry point
        endpoint_is_atom = False
    else:
        endpoint_is_atom = True
    G = len(tt) - 1
    frac = np.linspace(0, 1, per_gap + 2)[1:-1]
    grid_t = (tt[:-1, None] + (tt[1:] - tt[:-1])[:, None] * frac[None, :])
    fv = f_eval(n, th_of(grid_t.ravel()), logQ).reshape(G, per_gap) - V
    if not endpoint_is_atom:   # include the symmetry point itself in the last gap
        fmid = f_eval(n, np.array([0.5]), logQ)[0] - V
    dips, maxima = [], []
    for gi in range(G):
        row = fv[gi]
        last = (gi == G - 1) and not endpoint_is_atom
        if not last:
            dips.append(-row.min())
        # local maxima in the row (strict interior or at symmetric end)
        ext = np.concatenate([[0.0], row, [fmid if last else 0.0]])
        for i in range(1, len(ext) - 1):
            if ext[i] > ext[i - 1] and ext[i] >= ext[i + 1]:
                # refine by golden section on the bracket
                a = grid_t[gi, max(i - 2, 0)]; b = grid_t[gi, min(i, per_gap - 1)]
                if last and i == per_gap:
                    b = math.pi / 2
                t, val = golden(n, logQ, a, b, V)
                maxima.append((t, val))
        if last:
            if fmid >= row[-1]:
                maxima.append((math.pi / 2, fmid))
            # dip of the last (half) gap: min over the row
            dips.append(-min(row.min(), fmid))
    return np.array(dips), maxima


def golden(n, logQ, a, b, V, it=40):
    gr = (math.sqrt(5) - 1) / 2
    c = b - gr * (b - a); d = a + gr * (b - a)
    fc = f_eval(n, th_of(np.array([c])), logQ)[0]; fd = f_eval(n, th_of(np.array([d])), logQ)[0]
    for _ in range(it):
        if fc > fd:
            b, d, fd = d, c, fc
            c = b - gr * (b - a); fc = f_eval(n, th_of(np.array([c])), logQ)[0]
        else:
            a, c, fc = c, d, fd
            d = a + gr * (b - a); fd = f_eval(n, th_of(np.array([d])), logQ)[0]
    t = (a + b) / 2
    return t, f_eval(n, th_of(np.array([t])), logQ)[0] - V


def run_starts(n, starts, m, centre, tol_add):
    """Newton from each start.  Return the first converged solution with nonnegative
    weights and no KKT violation; otherwise the converged solution with the largest V."""
    best = None
    for u0 in starts:
        u0 = np.array(u0, float)
        x, w0, wx, wc, V = unpack(u0, m, centre)
        tot = 2 * w0 + 2 * np.sum(wx) + wc
        u0[m:-1] /= tot                                       # renormalise weights
        u = None
        for free, growth in ((0, 1.0), (40, 10.0), (200, np.inf)):
            try:
                u, res = newton(n, u0, m, centre, free=free, growth=growth)
            except (np.linalg.LinAlgError, ValueError):
                u = None; continue
            if np.isfinite(res) and res <= 1e-11:
                break
            u = None
        if u is None:
            continue
        x, w0, wx, wc, V = unpack(u, m, centre)
        if np.any(np.asarray(wx) < 0) or (centre and wc < 0):
            cand = (u, res, None, None, -1)                   # flag: negative weight
        else:
            th, om = full(np.array(x), w0, np.array(wx), wc, centre)
            dips, maxima = scan(n, th, om, V)
            nbad = sum(v > tol_add for t, v in maxima)
            cand = (u, res, dips, maxima, nbad)
            if nbad == 0:
                return cand
        if best is None or unpack(cand[0], m, centre)[-1] > unpack(best[0], m, centre)[-1]:
            best = cand
    return best


def solve(n, x, w0, wx, wc, centre, V0, tol_add=1e-12, verbose=False):
    starts = [np.concatenate([x, [w0], wx, [wc] if centre else [], [V0]])]
    for rnd in range(30):
        m = len(x)
        best = run_starts(n, starts, m, centre, tol_add)
        if best is None:
            raise RuntimeError(f"n={n}: Newton failed (m={m}, centre={centre})")
        u, res, dips, maxima, nbad = best
        x, w0, wx, wc, V = unpack(u, m, centre)
        x = np.array(x); wx = np.array(wx)
        # negative weights -> remove the offending atom (orbit)
        if nbad < 0:
            if centre and wc < 0:
                centre = False; w0 += wc / 2; wc = 0.0
                starts = [np.concatenate([x, [w0], wx, [V]])]; continue
            j = int(np.argmin(wx)); x = np.delete(x, j); wx = np.delete(wx, j)
            starts = [np.concatenate([x, [w0], wx, [wc] if centre else [], [V]])]; continue
        if nbad == 0:
            nonatom = [v for (t, v) in maxima]
            deficit = -max(nonatom) if nonatom else np.inf
            return dict(x=x, w0=w0, wx=wx, wc=wc, centre=centre, V=V, res=res,
                        dips=dips, deficit=deficit, excess=max([0.0] + [v for t, v in maxima]))
        bad = [(t, v) for (t, v) in maxima if v > tol_add]
        t, v = max(bad, key=lambda z: z[1])
        if verbose:
            print(f"  n={n} violation {v:.2e} at t={t:.6f} (m={m}, centre={centre})")
        if abs(t - math.pi / 2) < 1e-9 and not centre:            # centre birth
            centre = True
            starts = [np.concatenate([x, [w0], wx, [c], [V]]) for c in (1e-4, 1e-3, 1e-2, 3e-2, 1e-1)]
        elif centre and (m == 0 or t > ang(np.array([x[-1]]))[0]):  # centre split
            centre = False
            tl = ang(np.array([x[-1]]))[0] if m else 0.0
            cands = [t] + [math.pi / 2 - f * (math.pi / 2 - tl) for f in (0.03, 0.06, 0.1, 0.15, 0.2, 0.3, 0.4)]
            starts = [np.concatenate([np.append(x, th_of(c)), [w0], np.append(wx, wc / 2), [V]])
                      for c in cands]
            x = np.append(x, th_of(t)); wx = np.append(wx, wc / 2)
        else:                                                     # generic insertion
            xt = th_of(t); j = int(np.searchsorted(x, xt))
            starts = [np.concatenate([np.insert(x, j, xt), [w0], np.insert(wx, j, c),
                                      [wc] if centre else [], [V]]) for c in (1e-4, 1e-3, 1e-2)]
            x = np.insert(x, j, xt); wx = np.insert(wx, j, 1e-4)
    raise RuntimeError(f"n={n}: active set did not settle")


def homotopy(n, x, w0, wx, wc, centre, V):
    """Continue from the Bin(n-1) solution through the channels (n-1, lam), lam: 0 -> 1.
    With STEP > 1 the given state solves Bin(n - STEP): first walk the integers between."""
    nprev = n - 1
    for mid in range(max(DONE) + 1, n):
        r = homotopy(mid, x, w0, wx, wc, centre, V)
        DONE.add(mid)
        x, w0, wx, wc, centre, V = r["x"], r["w0"], r["wx"], r["wc"], r["centre"], r["V"]
    lam, h = 0.0, 0.05
    state = (x, w0, wx, wc, centre, V)
    while lam < 1.0:
        step = min(h, 1.0 - lam)
        ch = n if lam + step >= 1.0 else (nprev, lam + step)
        try:
            r = solve(ch, *state)
        except RuntimeError:
            h /= 2
            if h < 1e-6:
                raise RuntimeError(f"homotopy stalled at n={n}, lam={lam}")
            continue
        lam += step
        state = (r["x"], r["w0"], r["wx"], r["wc"], r["centre"], r["V"])
        h = min(2 * h, 0.25)
    return r


def main(nmax, out, nmin=1):
    # start at n = 2 from {0, 1/2, 1} (n = 1: atoms {0,1}, C_1 = log 2, recorded by hand)
    x = np.array([]); wx = np.array([]); w0 = 1 / 3; wc = 1 / 3; centre = True; V = math.log(2)
    rows = []
    with open(out, "w") as fh:
        fh.write("n,k,C_nats,C_bits,newton_res,kkt_excess,min_dip,max_dip,min_deficit,"
                 "min_gap_angle,max_gap_angle,w0\n")
        fh.write(f"1,2,{math.log(2):.15f},1.000000000000000,0,0,nan,nan,nan,{math.pi:.6e},{math.pi:.6e},0.5\n")
        nhom = 0
        ns = [n for n in range(2, nmax + 1) if n <= STEP_FROM or (n - STEP_FROM) % STEP == 0]
        for n in ns:
            _COLS.clear()
            try:
                r = solve(n, x, w0, wx, wc, centre, V, verbose=VERBOSE)
            except RuntimeError:
                r = homotopy(n, x, w0, wx, wc, centre, V)
                nhom += 1
            x, w0, wx, wc, centre, V = r["x"], r["w0"], r["wx"], r["wc"], r["centre"], r["V"]
            DONE.add(n)
            k = 2 + 2 * len(x) + (1 if centre else 0)
            th, om = full(x, w0, wx, wc, centre)
            gaps = np.diff(ang(th))
            fh.write(f"{n},{k},{V:.15f},{V / math.log(2):.15f},{r['res']:.2e},{r['excess']:.2e},"
                     f"{r['dips'].min():.3e},{r['dips'].max():.3e},{r['deficit']:.3e},"
                     f"{gaps.min():.6e},{gaps.max():.6e},{w0:.10e}\n")
            fh.flush()
            if n in SAVE:
                np.save(out.replace('.csv', f'_n{n}.npy'), np.vstack([th, om]))
            if n % 25 == 0 or n < 10:
                print("homotopy uses so far:", nhom)
                print(n, k, f"{V:.12f}", f"res={r['res']:.1e} dip=[{r['dips'].min():.1e},"
                      f"{r['dips'].max():.1e}] deficit={r['deficit']:.1e}", flush=True)


VERBOSE = False
DONE = {1}
STEP_FROM = int(sys.argv[3]) if len(sys.argv) > 3 else 10 ** 9
STEP = int(sys.argv[4]) if len(sys.argv) > 4 else 1
SAVE = {75, 100, 200, 300, 500, 750, 1000, 1500, 2000, 3000, 4000, 5000}

if __name__ == "__main__":
    main(int(sys.argv[1]), sys.argv[2])
