"""One-sided KKT data (M2 = 0, M1 >= 0 of random rank, scaled up to the
boundary L >= 0) in dimension d; tests the lifting SDP.  Usage: python3 kkt_onesided.py SEED d N"""
import numpy as np, cvxpy as cp, warnings, sys
warnings.filterwarnings('ignore')
rng = np.random.default_rng(int(sys.argv[1])); d = int(sys.argv[2]); N = int(sys.argv[3])
def lift_eps(s, L):
    S = np.diag(s); I = np.eye(d); O = 0*I
    V = (I - S@S) @ L @ S
    G1 = cp.Variable((d, d), symmetric=True); G2 = cp.Variable((d, d), symmetric=True); eps = cp.Variable()
    E = np.block([[I, S],[S, I]]); G = cp.bmat([[G1, O],[O, G2]]); Nn = np.block([[O, V],[V.T, O]])
    pr = cp.Problem(cp.Maximize(eps), [G1 >> eps*I, G2 >> eps*I, E - G >> 0, Nn + G >> 0, eps <= 1])
    try: pr.solve(solver=cp.CLARABEL)
    except Exception:
        try: pr.solve(solver=cp.SCS, eps=1e-9)
        except Exception: return None
    return eps.value
def Tinv(s, X): return X / (1 - np.outer(s**2, s**2))
cnt=0; fails=[]; worst=9
for t in range(N):
    s = np.sort(rng.uniform(0, 1, d)) ** rng.choice([1, 0.3])
    S = np.diag(s); r = int(rng.integers(1, d+1))
    U = rng.standard_normal((d, r)); Mdir = U @ U.T; Mdir /= np.trace(Mdir)
    lo, hi = 0, 20
    for _ in range(50):
        m = (lo+hi)/2
        if np.linalg.eigvalsh(Tinv(s, np.eye(d) - S@S - m*Mdir)).min() >= 0: lo = m
        else: hi = m
    frac = rng.choice([1.0, rng.uniform()])
    L = Tinv(s, np.eye(d) - S@S - frac*lo*Mdir); L = (L+L.T)/2
    e = lift_eps(s, L); cnt += 1
    if e is None or e < 1e-8: fails.append((s, r, frac, e))
    else: worst = min(worst, e)
print(cnt, len(fails), worst); print(fails[:5])
