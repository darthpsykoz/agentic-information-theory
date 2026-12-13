"""Referee (2026-12-13) independent numerical checks of the 2026-12-12 claude-opus-5-5 attempt.
Uses only referee_tools.py (written from scratch). Floating point (HiGHS LP, Clarabel conic);
HB values are PRIMAL grid values = explicit HB schemes, i.e. upper bounds on R_HB.
Run: python3 referee_check.py  (about 10 minutes)."""
import sys, time
import numpy as np
from referee_tools import h, star, wz1, hb_primal, minimax, new_bound, ln_admissible

T0 = time.time()
def log(*a):
    print(*a, flush=True)

def breve_g(p, e, t):
    s = np.linspace(0, 0.5, 200001)
    g = e - h(star(p, s)) + (1 - e) * h(s)
    # lower convex envelope at t: min over pairs (a<=t<=b) of chords -- via hull
    from scipy.spatial import ConvexHull
    pts = np.column_stack([s, g]); big = g.max() + 10
    hull = ConvexHull(np.vstack([pts, [0, big], [0.5, big]]))
    v = np.array(sorted(i for i in hull.vertices if i < len(s)))
    return float(np.interp(t, s[v], g[v]))

log("== Claim 2: thresholds at the uniform input")
for p in [0.05, 0.11, 0.2]:
    s = np.unique(np.concatenate([np.linspace(1e-9, 0.5 - 1e-9, 400001), np.geomspace(1e-15, 1e-3, 3000)]))
    sr = s[s < 0.45]   # near s=1/2 the ratio is 0/0 (limit 4p(1-p) < h(p)); avoid cancellation
    estar = np.max((h(star(p, sr)) - h(sr)) / (1 - h(sr)))
    # reverse direction: largest e with min_s [h(p*s) - (1-e)h(s)] >= e
    lo, hi = 0.0, 1.0
    for _ in range(60):
        m = 0.5 * (lo + hi)
        if np.all(h(star(p, s)) - (1 - m) * h(s) >= m - 1e-13): lo = m
        else: hi = m
    log("p=%.2f  sup ratio=%.9f  h(p)=%.9f | BEC>=LN BSC up to e=%.9f, 4p(1-p)=%.9f" % (p, estar, h(p), lo, 4*p*(1-p)))
log("admissible (e',zeta) must satisfy e' h(zeta) >= h(p): spot check",
    all((not ln_admissible(0.11, ep, z)) or ep * h(z) >= h(0.11) - 1e-9
        for ep in np.linspace(0, 0.75, 31) for z in np.linspace(0, 0.5, 26)))

log("== Claim 1: benchmark (p,e,D1,D2) = (0.11,0.45,0.05,0.05)")
log("minimax(alpha=0) =", minimax(0.11, 0.45, 0.05, 0.05))
log("HB primal (fine grid, upper bound) =", hb_primal(0.11, 0.45, 0.05, 0.05, nq=161, nr=481,
    extra_q=[0.0263769, 0.31, 0.32], extra_r=[0.0263769]))
log("q=0.04: a(q)=%.8f  minimax=%.8f  HBprimal=%.8f" % (h(star(0.11, 0.04)) - h(0.04),
    minimax(0.11, 0.45, 0.04, 0.45 * 0.04), hb_primal(0.11, 0.45, 0.04, 0.018, extra_q=[0.04], extra_r=[0.04])))

log("== Claim 4: D1 = 0 edge closed forms")
for (p, e, t) in [(0.11, 0.6, 1/30), (0.11, 0.6, 0.1), (0.11, 0.6, 0.2), (0.11, 0.6, 0.35), (0.11, 0.75, 0.25)]:
    z = p / e
    hb_cf = h(p) + breve_g(p, e, t)
    mm_cf = max(h(p), e * (1 + h(z) - h(star(z, t))))
    hbp = hb_primal(p, e, 0.0, e * t, nq=121, nr=241, extra_q=[t], extra_r=[t])
    mmn = minimax(p, e, 0.0, e * t)
    log("p=%.2f e=%.2f t=%.4f  HB closed=%.6f  HB primal=%.6f | MM closed=%.6f  MM cvx=%.6f | new_opt=%.6f"
        % (p, e, t, hb_cf, hbp, mm_cf, mmn, new_bound(p, e, 0.0, e * t)))

log("== Claim 6: excerpt rows (p,e)=(0.11,0.6)")
for (D1, D2) in [(0, 0.02), (0, 0.15), (0.02, 0.085), (0.04, 0.15), (0.06, 0.085)]:
    log("D1=%.2f D2=%.3f  maxWZ=%.5f  minimax=%.5f  new=%.5f  HBprimal=%.5f" % (
        D1, D2, max(wz1(0.11, D1), 0.6 * (1 - h(D2 / 0.6))), minimax(0.11, 0.6, D1, D2),
        new_bound(0.11, 0.6, D1, D2), hb_primal(0.11, 0.6, D1, D2, nq=101, nr=241)))

log("== Claim 7: BEC-less-noisy sample (p,e)=(0.11,0.30), (D1,D2)=(0.06,0.02)")
log("minimax=%.5f  HBprimal=%.5f  maxWZ=%.5f" % (minimax(0.11, 0.3, 0.06, 0.02),
    hb_primal(0.11, 0.3, 0.06, 0.02, nq=121, nr=241), max(wz1(0.11, 0.06), 0.3 * (1 - h(0.02 / 0.3)))))

log("== Falsification: new bound must never exceed an explicit HB scheme (random instances, e>h(p))")
rng = np.random.default_rng(20261213)
worst = -1.0; n = 0
while n < 30 and time.time() - T0 < 900:
    p = rng.uniform(0.02, 0.3)
    e = rng.uniform(h(p) + 0.01, 0.98) if h(p) < 0.97 else None
    if e is None: continue
    D1 = rng.choice([0.0, rng.uniform(0, p)]); D2 = rng.uniform(0, e / 2)
    nb = new_bound(p, e, D1, D2, nep=41)
    hb = hb_primal(p, e, D1, D2, nq=61, nr=161)
    worst = max(worst, nb - hb); n += 1
    log("p=%.4f e=%.4f D1=%.4f D2=%.4f  new=%.6f  HBprimal=%.6f  gap=%.6f" % (p, e, D1, D2, nb, hb, hb - nb))
log("instances=%d  max(new - HBprimal) = %.3e  (must be <= ~1e-6)" % (n, worst))
log("elapsed %.0fs" % (time.time() - T0))
