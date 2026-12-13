"""Random KKT data in normalised rotated coordinates (C = diag(sigma)), sum rate:
M1, M2 >= 0 of random ranks, L from the KKT equations, kept if L >= 0; tests the
lifting SDP over block-diagonal G only.  Reports failures by (rank M1, rank M2).
Usage: python3 kkt_random.py SEED N d"""
import numpy as np, cvxpy as cp, sys, warnings
warnings.filterwarnings('ignore')
rng = np.random.default_rng(int(sys.argv[1])); d = int(sys.argv[3])
def Lsolve(s, M1, M2):
    w = 1 - np.outer(s**2, s**2); so = np.outer(s, s)
    return (np.diag(1 - s**2) - M1 + so * M2) / w, (np.diag(1 - s**2) - M2 + so * M1) / w
def lift(s, L1, L2, M1, M2):
    C = np.diag(s); I = np.eye(d); O = np.zeros((d,d))
    E = np.block([[I, C], [C, I]]); L = np.block([[L1, O], [O, L2]]); M = np.block([[M1, O], [O, M2]])
    N = E @ L @ E + M - E
    G1 = cp.Variable((d, d), symmetric=True); G2 = cp.Variable((d, d), symmetric=True); eps = cp.Variable()
    G = cp.bmat([[G1, O], [O, G2]])
    pr = cp.Problem(cp.Maximize(eps), [G1 >> eps*I, G2 >> eps*I, E - G >> 0, N + G >> 0, eps <= 1])
    try: pr.solve(solver=cp.CLARABEL)
    except Exception: return None
    return eps.value
from collections import Counter
tot = Counter(); bad = Counter()
for t in range(int(sys.argv[2])):
    s = rng.uniform(0, 1, d)
    ks = []
    def rM(k):
        if k == 0: return np.zeros((d,d))
        v = rng.standard_normal((d, k)); return rng.uniform(0,1.5) * v @ v.T / np.trace(v@v.T)
    k1 = int(rng.integers(0, d+1)); k2 = int(rng.integers(0, d+1))
    M1, M2 = rM(k1), rM(k2)
    L1, L2 = Lsolve(s, M1, M2)
    if min(np.linalg.eigvalsh(L1).min(), np.linalg.eigvalsh(L2).min()) < 0: continue
    key = (min(k1,k2), max(k1,k2)); tot[key] += 1
    e = lift(s, L1, L2, M1, M2)
    if e is None or e < 1e-7: bad[key] += 1
print('tot', dict(tot)); print('bad', dict(bad))
