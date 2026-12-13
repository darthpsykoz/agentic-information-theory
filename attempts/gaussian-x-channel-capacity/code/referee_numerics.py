"""Referee numerics for 2026-12-12-claude-opus-5-5-hk-tdma-certificate.md (floating point; not certified).
  (a) falsification test of Claim 1/2: random 2- and 3-phase Gaussian superposition-HK schemes with
      power control; the exact HK sum-rate LP never exceeds C(2P) at (1/2,10).
  (b) Claim 4: P-band where max G* <= T* (grid + Nelder-Mead + bisection), alpha in {0.3,0.5,0.9}.
  (c) Claim 4: Gaussian HK-TS optimum by an independent LP over a log-spaced power grid.
  (d) Claim 5: correlated-genie bound, symmetric and asymmetric minimisation; identity check.
  (e) Dead-end constants.
Usage: python3 referee_numerics.py   (about 2-4 minutes)"""
import numpy as np
from scipy.optimize import linprog, minimize
rng = np.random.default_rng(12345)
C = lambda x: 0.5 * np.log2(1 + x)
# ---- HK superposition LP. vars (a1,c1,a2,c2) = private1, common1, private2, common2
A8 = np.array([[1,0,0,0],[1,0,0,1],[1,1,0,0],[1,1,0,1],[0,0,1,0],[0,1,1,0],[0,0,1,1],[0,1,1,1]], float)
def hk_r(al, x, u, y, w):  # x,y private powers; u,w common powers
    a = al * al; N1 = 1 + a * y; N2 = 1 + a * x
    return np.array([C(x / N1), C((x + a * w) / N1), C((x + u) / N1), C((x + u + a * w) / N1),
                     C(y / N2), C((y + a * u) / N2), C((y + w) / N2), C((y + w + a * u) / N2)])
def hk_ts_value(al, phases, probs):
    b = sum(p * hk_r(al, *ph) for p, ph in zip(probs, phases))
    r = linprog(-np.ones(4), A_ub=A8, b_ub=b, bounds=[(0, None)] * 4, method='highs')
    return -r.fun
def part_a(al=0.5, P=10.0, trials=20000):
    worst = -1e9
    for _ in range(trials):
        k = rng.integers(2, 4); probs = rng.dirichlet(np.ones(k))
        pw = rng.exponential(1.0, size=(k, 4)) * rng.choice([0, 1], size=(k, 4), p=[.3, .7])
        tot1 = probs @ (pw[:, 0] + pw[:, 1]); tot2 = probs @ (pw[:, 2] + pw[:, 3])
        if tot1 > 0: pw[:, :2] *= P / tot1
        if tot2 > 0: pw[:, 2:] *= P / tot2
        v = hk_ts_value(al, [tuple(r) for r in pw], probs)
        worst = max(worst, v - C(2 * P))
    # TDMA itself and TDMA perturbations
    tdma = hk_ts_value(al, [(2 * P, 0, 0, 0), (0, 0, 2 * P, 0)], [.5, .5])
    print("(a) random HK-TS trials:", trials, " max(value - C(2P)) =", worst, " TDMA value - C(2P) =", tdma - C(2 * P))
# ---- (b) certificate band
def Gstar(x, y, a, lam):
    m = a / lam
    phi = lambda s: np.where(s >= m, np.log(np.maximum(s, 1e-300)), np.log(m) - 1 + s / m)
    return phi(1 + x + a * y) - np.log(1 + a * y) + phi(1 + y + a * x) - np.log(1 + a * x) - lam * (x + y)
def cert_margin(al, P, n=500):
    a = al * al; lam = 1 / (1 + 2 * P); T = np.log(1 + 2 * P) - 2 * P * lam
    Xm = max(20 * P, 60)
    g = np.unique(np.concatenate([np.linspace(0, Xm, n), np.geomspace(1e-5, Xm, n)]))
    X, Y = np.meshgrid(g, g, indexing='ij'); Z = Gstar(X, Y, a, lam)
    best = Z.max()
    idx = np.argsort(Z.ravel())[-10:]
    for i in idx:
        r = minimize(lambda v: -Gstar(abs(v[0]), abs(v[1]), a, lam), [X.ravel()[i], Y.ravel()[i]],
                     method='Nelder-Mead', options={'xatol': 1e-11, 'fatol': 1e-15, 'maxiter': 4000})
        best = max(best, -r.fun)
    return best - T
def bisect(al, lo, hi, holds_at_lo):
    for _ in range(30):
        mid = np.sqrt(lo * hi); ok = cert_margin(al, mid) <= 1e-9
        if ok == holds_at_lo: lo = mid
        else: hi = mid
    return lo, hi
def part_b():
    for al, Ps in [(0.5, [4.5, 4.6, 10, 17.3, 17.5]), (0.3, [78, 80, 134, 136]), (0.9, [0.42, 0.44, 10])]:
        print("(b) alpha", al, [(P, round(cert_margin(al, P), 6)) for P in Ps])
    print("(b) alpha .5 lower endpoint", bisect(0.5, 4.0, 10.0, False), " upper", bisect(0.5, 10.0, 30.0, True))
# ---- (c) HK-TS LP over a power grid (independent parametrisation: powers on log grid, split fractions)
def hk_ts_grid(al, P, npow=26, nf=9, Pmax_fac=4.0):
    pg = np.concatenate([[0], np.geomspace(P / 50, Pmax_fac * P, npow - 1)])
    fg = np.linspace(0, 1, nf)
    cols = []; R = []
    for P1 in pg:
        for P2 in pg:
            for f1 in fg:
                for f2 in fg:
                    if (P1 == 0 and f1 > 0) or (P2 == 0 and f2 > 0): continue
                    x = f1 * P1; y = f2 * P2
                    cols.append((P1, P2)); R.append(hk_r(al, x, P1 - x, y, P2 - y))
    cols = np.array(cols); R = np.array(R); G = len(cols)
    import scipy.sparse as sp
    c = np.concatenate([-np.ones(4), np.zeros(G)])
    Aub = sp.vstack([sp.hstack([sp.csr_matrix(A8), -sp.csr_matrix(R.T)]),
                     sp.hstack([sp.csr_matrix((2, 4)), sp.csr_matrix(cols.T)])]).tocsr()
    r = linprog(c, A_ub=Aub, b_ub=np.concatenate([np.zeros(8), [P, P]]),
                A_eq=sp.hstack([sp.csr_matrix((1, 4)), sp.csr_matrix(np.ones((1, G)))]), b_eq=[1],
                bounds=[(0, None)] * (4 + G), method='highs')
    return -r.fun
def part_c():
    for al, P in [(0.5, 4), (0.5, 5), (0.5, 10), (0.5, 30), (0.5, 33), (0.5, 35), (0.5, 50), (0.9, 10)]:
        v = hk_ts_grid(al, P)
        print("(c) alpha %.1f P %g: HK-TS grid LP %.6f  TDMA C(2P) %.6f  diff %+.2e" % (al, P, v, C(2 * P), v - C(2 * P)))
# ---- (d) genie bound
def Gi(al, P, s1, v2):  # codex form, receiver i bound with s_i, v_j (symmetric gains)
    p = al * al * P; L = 1 + p; b = al * L
    c = np.sqrt(s1 * (1 - v2))
    V = P + L - (al * P + c) ** 2 / (p + s1)
    return 0.5 * np.log2((p + s1) * V / (s1 * (L - 1 + v2)))
def Gi_alt(al, P, s1, v2):
    p = al * al * P; L = 1 + p; b = al * L; c = np.sqrt(s1 * (1 - v2)); T = 0.5 * np.log2(1 + P / L)
    return T + 0.5 * np.log2(1 + P * (b - c) ** 2 / ((P + L) * (L * s1 - c * c)))
def part_d(al=0.5, P=10.0):
    errs = [abs(Gi(al, P, s, v) - Gi_alt(al, P, s, v)) for s, v in rng.uniform(0.01, 0.99, (1000, 2))]
    print("(d) identity max abs err", max(errs))
    print("(d) codex point 2G(49/58,49/58) =", 2 * Gi(al, P, 49 / 58, 49 / 58), " log2(7883/1358) =", np.log2(7883 / 1358))
    f = lambda s: 2 * Gi(al, P, s, s)
    ss = np.linspace(1e-3, 1 - 1e-3, 200001); vals = f(ss); k = vals.argmin()
    print("(d) symmetric s=v optimum: s=%.6f  bound=%.7f" % (ss[k], vals[k]))
    # symmetric with s<v (dropping the -(1-lam)d(s) term): 2*G(s,v) with s<=v
    best = 1e9
    for s in np.linspace(0.01, 0.99, 491):
        v = np.linspace(s, 0.999, 300); best = min(best, (2 * Gi(al, P, s, v)).min())
    print("(d) symmetric s<=v grid optimum:", best)
    # asymmetric: G1(s1,v2)+G2(s2,v1), s_i<=v_i
    def obj(z):
        s1, s2, v1, v2 = 1 / (1 + np.exp(-z))
        if s1 > v1 or s2 > v2: return 10.0
        return Gi(al, P, s1, v2) + Gi(al, P, s2, v1)
    bb = 1e9
    for _ in range(300):
        r = minimize(obj, rng.normal(0, 2, 4), method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-12, 'maxiter': 5000})
        bb = min(bb, r.fun)
    print("(d) asymmetric 4-parameter optimum:", bb)
def part_e(al=0.5, P=10.0):
    a = al * al; H = np.array([[1, al], [al, 1]])
    print("(e) TIN", 2 * C(P / (1 + a * P)), " MIMO coop", 0.5 * np.log2(np.linalg.det(np.eye(2) + P * H @ H.T)),
          " ETW-type", np.log2(1 + a * P + P / (1 + a * P)), " Sato/Kramer", C(P) + C(P / (1 + a * P)),
          " 2a+2a^2P", 2 * a + 2 * a * a * P, " TDMA", C(2 * P))
if __name__ == "__main__":
    part_e(); part_d(); part_a(); part_c(); part_b()
