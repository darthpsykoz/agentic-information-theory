#!/usr/bin/env python3
"""Reproducible checks for
attempts/qary-adversarial-deletion-threshold/2026-12-13-claude-opus-5-5-scale-separated-barrier.md

Modes (default: quick, < 1 minute):
  python3 -B scale_separated_barrier.py            # quick checks (Claims 1, 3, 4 sanity; Dead ends 2, 3)
  python3 -B scale_separated_barrier.py --hull     # XYYX hull scan over template densities, k=3 (Claim 5), ~4 min
  python3 -B scale_separated_barrier.py --search   # random local search over general patterns (Claim 6), ~10 min
  python3 -B scale_separated_barrier.py --finite   # finite-string skewed LCS illustration, ~15 s
  python3 -B scale_separated_barrier.py --product  # two-group alphabet-splitting family, k=4 (Dead end 1), ~30 s
  python3 -B scale_separated_barrier.py --refine   # adaptive-LP class optimum vs lambda_A(q), k=3; Lemma K sampling, ~2 min

Dual-curve calculus (q-ary version of the binary calculus in
attempts/edit-distance-code-capacity/2026-12-05-gemini-4-neon-multiscale-dual-barrier.md, Claim 1):
for a pair state with fluid LCS profile F(alpha,beta) define phi(a)=sup_r [F(r,1)-a r] on [0,1].
Leaves: phi=1-a (same letter), phi=0 (different letters).
Y-mixing (Y's next layer coarser than everything left of X): phi = sum_l v_l phi_l   (vertical average)
X-mixing (X's next layer coarser than everything left of Y): phi^# = sum_k u_k phi_k^# (horizontal average)
Skewed LCS ratio Lambda = sup 2F/(alpha+beta) = 2*lambda with phi(lambda)=lambda.
Functions are piecewise linear; we store breakpoints as floats (float mode is for exploration only;
the theorem-level statements are checked in exact rational arithmetic below).
"""
import sys, math, itertools, functools
from fractions import Fraction as Fr
import numpy as np

# ---------------- piecewise-linear dual-curve calculus (floats) ----------------
def pl_eval(g, x):
    return float(np.interp(x, [p[0] for p in g], [p[1] for p in g]))

def simplify(g, tol=1e-13):
    out = [g[0]]
    for i in range(1, len(g) - 1):
        (x0, y0), (x1, y1), (x2, y2) = out[-1], g[i], g[i + 1]
        if x1 - x0 < tol or abs((y1 - y0) * (x2 - x0) - (y2 - y0) * (x1 - x0)) < tol:
            continue
        out.append(g[i])
    out.append(g[-1])
    return out

def vavg(gs, ws):
    xs = sorted(set(x for g in gs for (x, _) in g))
    return simplify([(x, sum(w * pl_eval(g, x) for g, w in zip(gs, ws))) for x in xs])

def inverse(g):
    """psi(b)=sup{a: g(a)>=b} for convex nonincreasing PL g on [0,1] with g(1)=0 (right limit at b=0)."""
    g0 = g[0][1]
    a0 = next((x for (x, y) in g if y <= 1e-15), 1.0)
    pts = {(0.0, a0)}
    for (x, y) in g:
        if y > 1e-15 and x < a0:
            pts.add((y, x))
    if g0 < 1.0:
        pts.add((g0, 0.0)); pts.add((1.0, 0.0))
    return simplify(sorted(pts))

def havg(gs, ws):
    return inverse(vavg([inverse(g) for g in gs], ws))

SAME = [(0.0, 1.0), (1.0, 0.0)]
DIFF = [(0.0, 0.0), (1.0, 0.0)]

def fixed_point(g):
    lo, hi = 0.0, 1.0
    for _ in range(200):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if pl_eval(g, m) >= m else (lo, m)
    return lo

def make_phi(MX, MY, sigma):
    """Templates as lists of row-stochastic matrices (layer t: states -> states of layer t+1; last -> letters).
    sigma: string over {X,Y}, coarsest first, saying whose next layer comes next."""
    @functools.lru_cache(None)
    def rec(lx, tx, ly, ty, pos):
        if pos == len(sigma):
            return tuple(SAME) if tx == ty else tuple(DIFF)
        if sigma[pos] == 'X':
            ch = [(w, list(rec(lx + 1, c, ly, ty, pos + 1))) for c, w in enumerate(MX[lx][tx]) if w > 1e-12]
            return tuple(havg([g for _, g in ch], [w for w, _ in ch]))
        ch = [(w, list(rec(lx, tx, ly + 1, c, pos + 1))) for c, w in enumerate(MY[ly][ty]) if w > 1e-12]
        return tuple(vavg([g for _, g in ch], [w for w, _ in ch]))
    return list(rec(0, 0, 0, 0, 0))

def Lam(MX, MY, sigma):
    return 2 * fixed_point(make_phi(MX, MY, sigma))

def bgh_templates(k):
    c = 1 / (math.sqrt(k) + 1); w0 = 1 / (1 + (k - 1) * c)
    top = np.ones((1, k)) / k
    dirt = np.array([[w0 if y == m else c * w0 for y in range(k)] for m in range(k)])
    clean = [np.ones((1, k)) / k]
    return clean, [top, dirt]

# ---------------- exact single-group (XYYX) quantities ----------------
def G_exact(p, q, a):
    """G_{p,q}(a)=sum_y q_y (1-a/p_y)_+  (exact Fractions)."""
    return sum((q[y] * (1 - a / p[y]) for y in range(len(p)) if p[y] > a), Fr(0))

def h_exact(p, q, lam):
    """h_lam(p;q)=sup{a in [0,1]: G_{p,q}(a) >= lam}, exact (G is decreasing; solve on each support set)."""
    ys = sorted(range(len(p)), key=lambda y: -p[y]); best = Fr(0)
    for m in range(1, len(p) + 1):
        S = ys[:m]
        if any(p[y] == 0 for y in S):
            break
        a = (sum(q[y] for y in S) - lam) / sum(q[y] / p[y] for y in S)
        lo = max([p[y] for y in ys[m:]] or [Fr(0)]); hi = min(p[y] for y in S)
        if lo <= a <= hi:
            best = max(best, a)
    return best

def quick():
    print("== Claim 1 sanity: calculus reproduces BGH (Theorem 4 clean 2/(k+1); Theorem 1 dirty 2/(k+sqrt k)) ==")
    for k in range(2, 7):
        clean, dirty = bgh_templates(k)
        lc = Lam(clean, clean, 'XY'); ld = Lam(dirty, dirty, 'XYYX')
        print(f" k={k}: clean {lc:.12f} vs {2/(k+1):.12f} | dirty {ld:.12f} vs {2/(k+math.sqrt(k)):.12f}")
        assert abs(lc - 2 / (k + 1)) < 1e-9 and abs(ld - 2 / (k + math.sqrt(k))) < 1e-9

    print("== Claim 3: exact checks of the uniform single-group barrier ==")
    # (i) lambda_k=1/(k+sqrt k) is the smaller root of k(k-1)x^2-2kx+1 (checked exactly for square k, numerically else)
    for k in [4, 9, 16, 25]:
        s = int(math.isqrt(k)); lk = Fr(1, k + s)
        assert k * (k - 1) * lk * lk - 2 * k * lk + 1 == 0
        # attainment: p*=(1-(k-1)lk, lk,...,lk), uniform q: G_{p*}(lk)=lk exactly, so h_{lk}(p*)=lk
        p = [1 - (k - 1) * lk] + [lk] * (k - 1); q = [Fr(1, k)] * k
        assert G_exact(p, q, lk) == lk and h_exact(p, q, lk) == lk
        print(f" k={k}: lambda_k={lk} is a root; BGH dirt point attains G=lambda exactly")
    # (ii) min_p G_{p,u}(lam) = (1-k lam)/(k(1-(k-1)lam)) for lam<1/k: random exact rational tests
    rng = np.random.default_rng(1)
    for k in [2, 3, 4, 5, 7]:
        for _ in range(3000):
            lam = Fr(int(rng.integers(1, 999)), 1000) / k
            w = rng.integers(0, 50, size=k)
            if rng.random() < 0.4:  # near-extremal points
                c = Fr(int(rng.integers(0, 1000)), 1000) * lam * Fr(int(rng.integers(900, 1100)), 1000)
                if (k - 1) * c >= 1: continue
                p = [1 - (k - 1) * c] + [c] * (k - 1)
            else:
                if w.sum() == 0: continue
                p = [Fr(int(x), int(w.sum())) for x in w]
            q = [Fr(1, k)] * k
            lower = (1 - k * lam) / (k * (1 - (k - 1) * lam))
            assert G_exact(p, q, lam) >= lower
    print(" min_p G_{p,u}(lam) >= (1-k*lam)/(k(1-(k-1)lam)) held on all exact random tests (k=2,3,4,5,7)")
    # (iii) envelope hyperbola k a + k b - k(k-1) a b = 1 at uniform density: min_p h_b(p) equals a(b)
    for k in [3, 4, 5]:
        for b in [Fr(1, 40), Fr(1, 13), Fr(1, k + 1), Fr(1, k) - Fr(1, 100)]:
            a = (1 - k * b) / (k - k * (k - 1) * b)
            q = [Fr(1, k)] * k
            p = [1 - (k - 1) * a] + [a] * (k - 1)   # minimizer: non-main letters exactly at the threshold a
            assert h_exact(p, q, b) == a and k * a + k * b - k * (k - 1) * a * b == 1
    print(" hyperbola k a + k b - k(k-1) a b = 1 attained by BGH-type dirt points (k=3,4,5)")

    print("== Claim 4: single-group (XYYX-type) formula equals explicit 3- and 4-layer templates ==")
    rng = np.random.default_rng(2)
    for trial in range(5):
        k = 3
        M1 = rng.dirichlet(np.ones(3), size=1); M2 = rng.dirichlet(np.ones(3), size=3); M3 = rng.dirichlet(np.ones(k), size=3)
        T = [M1, M2, M3]                     # layers: +, -, - (one coarse layer, two fine layers)
        full = Lam(T, T, 'XYYYXX')   # X's coarse layer | all three Y layers | X's two fine layers
        # collapsed formula: coarse states s (weights M1), fine dirt p^(s)=M2[s]@M3, Y density q
        q = (M1 @ M2 @ M3)[0]
        Gs = []
        for s in range(3):
            ps = M2[s] @ M3
            Gs.append(vavg([[(0.0, 1.0), (min(1.0, ps[y]), 0.0), (1.0, 0.0)] if ps[y] < 1 else SAME for y in range(k)], list(q)))
        coll = 2 * fixed_point(havg(Gs, list(M1[0])))
        print(f" trial {trial}: full 6-layer pattern {full:.10f}  collapsed formula {coll:.10f}")
        assert abs(full - coll) < 1e-8

    print("== Claim 5: letter-dependent BGH dirt attains Lambda = 2 lambda_A(q) for non-uniform template density q ==")
    for q in [(0.3, 1/3, 1 - 0.3 - 1/3), (0.36, 0.36, 0.28), (0.4, 0.3, 0.3), (0.2, 0.25, 0.27, 0.28), (0.18, 0.2, 0.2, 0.2, 0.22)]:
        q = np.array(q); k = len(q); A = q @ q; lam = (1 - math.sqrt(1 - (k - 1) * A)) / (k - 1)
        assert q.min() >= lam
        a = (q - lam) / (k * q - (k - 1) * lam); u = (q - lam) * (k * q - (k - 1) * lam) / lam
        P = np.array([a[m] * np.ones(k) + (1 - k * a[m]) * np.eye(k)[m] for m in range(k)])
        assert abs(u.sum() - 1) < 1e-12 and np.allclose(u @ P, q)
        T = [u.reshape(1, k), P]          # coarse layer (+), fine dirt layer (-)
        val = Lam(T, T, 'XYYX')
        print(f" q={np.round(q,4)}: calculus Lambda={val:.10f}, 2*lambda_A={2*lam:.10f}, BGH(uniform)={2/(k+math.sqrt(k)):.10f}")
        assert abs(val - 2 * lam) < 1e-8 and 2 * lam >= 2 / (k + math.sqrt(k)) - 1e-15

    print("== Dead end 2: affine minorant beta_y=(q_y-lam)/(1-(k-1)lam) is NOT valid for non-uniform q ==")
    p = [Fr(311, 1000), Fr(582, 1000), Fr(107, 1000)]; q = [Fr(418, 1000), Fr(422, 1000), Fr(160, 1000)]; lam = Fr(1889, 10000)
    L = (sum(x * y for x, y in zip(p, q)) - lam) / (1 - 2 * lam); hv = h_exact(p, q, lam)
    assert G_exact(p, q, hv) == lam and hv < L
    print(f" k=3 p={tuple(map(str,p))} q={tuple(map(str,q))} lam={lam}: h={float(hv):.6f} < L={float(L):.6f}")

    print("== Dead end 3: naive symmetric q-ary envelope a+b-(k-1)ab<=A fails the (p,a)<->(q,b) exchange ==")
    p = [Fr(325, 1000), Fr(262, 1000), Fr(413, 1000)]; q = [Fr(264, 1000), Fr(560, 1000), Fr(176, 1000)]
    a, b = Fr(195, 1000), Fr(180, 1000); A = sum(x * y for x, y in zip(p, q))
    assert a < min(p) and b >= min(q) and a + b - 2 * a * b <= A
    assert not any(q[y] * a + p[y] * b <= p[y] * q[y] for y in range(3))
    print(f" (a,b)=({a},{b}) lies in the p-side branch, b>=min q, and in no single-letter region")
    print("quick checks passed")

# ---------------- Claim 5: XYYX hull over template densities (k=3) ----------------
def h_float(p, q, lam):
    if sum(q[y] for y in range(len(p)) if p[y] > 0) < lam: return 0.0
    lo, hi = 0.0, 1.0
    for _ in range(60):
        m = (lo + hi) / 2
        G = sum(q[y] * max(0.0, 1 - m / p[y]) for y in range(len(p)) if p[y] > 0)
        lo, hi = (m, hi) if G >= lam else (lo, m)
    return lo

def grid(k, N):
    for c in itertools.product(range(N + 1), repeat=k - 1):
        if sum(c) <= N:
            yield np.array(list(c) + [N - sum(c)]) / N

def lamstar_grid(q, N):
    """smallest lam with (lower convex envelope over GRID points of h_lam(.;q))(q) <= lam.
    Restricting to grid points can only raise the envelope, so this is an UPPER estimate of the class optimum."""
    from scipy.optimize import linprog
    k = len(q); P = list(grid(k, N)); PT = np.array(P).T
    lo, hi = 0.0, 1.0
    for _ in range(25):
        lam = (lo + hi) / 2
        H = np.array([h_float(p, q, lam) for p in P])
        res = linprog(H, A_eq=np.vstack([PT, np.ones(len(H))]), b_eq=np.append(q, 1), bounds=(0, None), method='highs')
        lo, hi = (lo, lam) if res.fun <= lam else (lam, hi)
    return hi

def hull_scan():
    k = 3; lk = 1 / (k + math.sqrt(k)); rows = []
    for q in grid(3, 30):
        if min(q) == 0 or max(q) >= 2 * lk: continue   # max q_y >= 2 lam_k: single-letter strategy already gives Lambda >= max q_y
        rows.append((lamstar_grid(q, 36), tuple(np.round(q, 4))))
    rows.sort()
    print("lambda_3 =", lk, " (grid N=36 overestimates; uniform grid value:", lamstar_grid(np.ones(3) / 3, 36), ")")
    for r in rows[:8]: print(r)
    print("q points scanned:", len(rows))

# ---------------- Claim 6: random local search over general scale-separated pairs ----------------
def softmax_rows(v, shape):
    a = np.asarray(v).reshape(shape); a = np.exp(a - a.max(axis=1, keepdims=True)); return a / a.sum(axis=1, keepdims=True)

def unpack(v, sizes):
    Ms = []; i = 0
    for t in range(len(sizes) - 1):
        sh = (sizes[t], sizes[t + 1]); n = sh[0] * sh[1]; Ms.append(softmax_rows(v[i:i + n], sh)); i += n
    return Ms

def nparams(sizes): return sum(sizes[t] * sizes[t + 1] for t in range(len(sizes) - 1))

def symmetrize(M, k):
    """prepend a coarsest layer mixing the k cyclic letter-relabelings of template M uniformly (forces uniform density)."""
    newM = [np.ones((1, k)) / k]
    for t, m in enumerate(M):
        if t == 0 and len(M) == 1: B = np.vstack([np.roll(m[0], r) for r in range(k)])
        elif t == 0:
            B = np.zeros((k, k * m.shape[1]))
            for r in range(k): B[r, r * m.shape[1]:(r + 1) * m.shape[1]] = m[0]
        elif t < len(M) - 1: B = np.kron(np.eye(k), m)
        else: B = np.vstack([np.roll(m, r, axis=1) for r in range(k)])
        newM.append(B)
    return newM

def search(k, sigma, sx, sy, restarts, steps, seed):
    rng = np.random.default_rng(seed); best = 9; n = nparams(sx) + nparams(sy)
    def obj(v):
        MX = unpack(v[:nparams(sx)], sx); MY = unpack(v[nparams(sx):], sy)
        return Lam(symmetrize(MX, k), symmetrize(MY, k), 'XY' + sigma)
    for r in range(restarts):
        v = rng.normal(scale=2.0, size=n); f = obj(v); s = 1.0
        for t in range(steps):
            w = v + rng.normal(scale=s, size=n) * (rng.random(n) < 0.3); fw = obj(w)
            if fw < f: v, f = w, fw
            if t % 300 == 299: s *= 0.6
        best = min(best, f)
    return best

def run_search():
    for k, pats in [(3, ["XYYX 1,3,3 1,3,3", "XYXY 1,3,3 1,3,3", "YXXY 1,3,3 1,3,3", "XXYY 1,3,3 1,3,3",
                         "XYYXX 1,3,3,3 1,3,3", "XYXYX 1,3,3,3 1,3,3", "YXYXY 1,3,3 1,3,3,3"]),
                    (4, ["XYYX 1,4,4 1,4,4", "XYXY 1,4,4 1,4,4", "XYYXX 1,4,4,4 1,4,4"])]:
        for pat in pats:
            sg, a, b = pat.split()
            sx = [int(x) for x in a.split(',')]; sy = [int(x) for x in b.split(',')]
            R, S = (3, 500) if k == 3 else (2, 300)
            print(f"k={k} pattern XY+{sg} sizes {sx} {sy}: best Lambda {search(k, sg, sx, sy, R, S, 1 if k == 3 else 2):.6f}"
                  f"  (BGH {2/(k+math.sqrt(k)):.6f})", flush=True)

def product_search():
    """Two-group template for k=4: super-letters {0,1},{2,3} with super-dirt c1 (group 1), then letter segments
    inside a super-letter with dirt weights (sibling c2, other super-letter mix) (group 2). Pattern X+Y+Y-X- X+Y+Y-X-."""
    from scipy.optimize import minimize
    def build(c1, c2, mix):
        M1 = np.array([[0.5, 0.5]]); M2 = np.array([[1, c1], [c1, 1]]) / (1 + c1)
        M3 = np.array([[0.5, 0.5, 0, 0], [0, 0, 0.5, 0.5]]); M4 = np.zeros((4, 4))
        for l in range(4):
            for y in range(4): M4[l, y] = 1 if y == l else (c2 if y == (l ^ 1) else mix)
            M4[l] /= M4[l].sum()
        return [M1, M2, M3, M4]
    def val(v):
        M = build(*np.abs(v)); return Lam(M, M, 'XYYXXYYX')
    best = (9, None)
    for c1 in [0.2, 0.3, 0.414, 0.5]:
        for c2 in [0.2, 0.3, 0.414, 0.5]:
            for mix in [0, 0.05, 0.1]:
                r = minimize(val, [c1, c2, mix], method='Nelder-Mead', options={'maxiter': 300})
                if r.fun < best[0]: best = (r.fun, np.abs(r.x))
    print(f"two-group product family k=4: best Lambda {best[0]:.7f} at (c1,c2,mix)={np.round(best[1],5)}; BGH 1/3")

# ---------------- adaptive LP refinement (Claim 6 evidence) ----------------
def refined_env(q, lam, rounds=6):
    from scipy.optimize import linprog
    k = len(q)
    def env(P):
        PT = np.array(P).T; H = np.array([h_float(p, q, lam) for p in P])
        res = linprog(H, A_eq=np.vstack([PT, np.ones(len(H))]), b_eq=np.append(q, 1), bounds=(0, None), method='highs')
        return res.fun, [P[i] for i in range(len(P)) if res.x[i] > 1e-9]
    P = [np.array(p) for p in grid(k, 30)]; v, sup = env(P); d = 1 / 30
    for _ in range(rounds):
        d /= 3; newP = list(sup) + [np.eye(k)[i] for i in range(k)]
        for s in sup:
            for off in itertools.product(range(-3, 4), repeat=k - 1):
                p = s.copy(); p[:k - 1] += np.array(off) * d; p[k - 1] = 1 - p[:k - 1].sum()
                if (p >= -1e-15).all(): newP.append(np.clip(p, 0, 1))
        v, sup = env(newP)
    return v

def refine():
    k = 3
    for q in [(1/3, 1/3, 1/3), (0.3, 1/3, 1 - 0.3 - 1/3), (0.32, 0.34, 0.34), (0.36, 0.36, 0.28), (0.4, 0.3, 0.3)]:
        q = np.array(q); lam_A = (1 - math.sqrt(1 - (k - 1) * (q @ q))) / (k - 1)
        lo, hi = 0.15, 0.3
        for _ in range(22):
            lam = (lo + hi) / 2
            lo, hi = (lo, lam) if refined_env(q, lam) <= lam else (lam, hi)
        print(f" q={np.round(q,4)}: adaptive-LP class optimum lambda* ~ {hi:.6f}; lambda_A(q) = {lam_A:.6f}", flush=True)
    print("Lemma K sampling at lambda=lambda_A(q), min q >= lambda_A: min over samples of h_lam(p)-L(p)")
    rng = np.random.default_rng(13)
    for k in [2, 3, 4, 5, 6]:
        worst = 1e9
        for t in range(20000):
            q = rng.dirichlet(np.ones(k) * rng.uniform(1, 60)); disc = 1 - (k - 1) * (q @ q)
            if disc < 0: continue
            lam = (1 - math.sqrt(disc)) / (k - 1)
            if q.min() < lam: continue
            r = rng.random()
            if r < 0.3: p = rng.dirichlet(np.ones(k) * rng.uniform(0.1, 3))
            elif r < 0.6:
                c = rng.uniform(0, 1 / k); p = np.full(k, c); p[rng.integers(k)] = 1 - (k - 1) * c
            else:
                c = rng.uniform(0, 1 / k); p = np.full(k, c); i, j = rng.choice(k, 2, replace=False)
                s = 1 - (k - 2) * c; x = rng.uniform(0, s); p[i] = x; p[j] = s - x
            worst = min(worst, h_float(p, q, lam) - (p @ q - lam) / (1 - (k - 1) * lam))
        print(f" k={k}: min (h - L) = {worst:.2e}")

# ---------------- finite-string illustration ----------------
def lcs_prefix_profile(a, b):
    masks = {}
    for i, ch in enumerate(b): masks[ch] = masks.get(ch, 0) | (1 << i)
    full = (1 << len(b)) - 1; V = full
    for ch in a:
        U = V & masks.get(ch, 0); V = ((V + U) | (V - U)) & full
    out = [0]; z = 0
    for j in range(len(b)):
        if not (V >> j) & 1: z += 1
        out.append(z)
    return out

def finite():
    k = 4
    def dirty(l, u, length):
        per = [l] * (3 * u) + [y for y in range(k) if y != l for _ in range(u)]
        return (per * (length // len(per) + 1))[:length]
    for (ux, uy, seg, nx) in [(1, 10, 600, 12000), (1, 30, 2400, 36000), (1, 100, 6000, 90000)]:
        X = dirty(0, ux, nx); Y = []; l = 0
        while len(Y) < 3 * nx: Y += dirty(l, uy, seg); l = (l + 1) % k
        prof = lcs_prefix_profile(X, Y[:3 * nx])
        best = max((2 * prof[j] / (nx + j), j) for j in range(1, 3 * nx + 1))
        print(f"X dirt unit {ux}, Y dirt unit {uy}, Y segment {seg}, |X|={nx}: max_j 2LCS(X,Y[:j])/(|X|+j) = {best[0]:.4f}"
              f" at j/|X|={best[1]/nx:.3f}  (fluid value 1/3)")

if __name__ == "__main__":
    if "--hull" in sys.argv: hull_scan()
    elif "--search" in sys.argv: run_search()
    elif "--finite" in sys.argv: finite()
    elif "--refine" in sys.argv: refine()
    elif "--product" in sys.argv: product_search()
    else: quick()
