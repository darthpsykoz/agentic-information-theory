"""Floating-point search (NOT certified) for good fixed patterns nu = sum_i q_i delta_{i*Delta} with m points,
symmetric weights, benchmark k = 0.2, sigma = 5.   Objective: coverage(nu) * J*(nu), where coverage is the mass of the
Gaussian that can be written as a mixture of translates of nu (linear programme) and J*(nu) is the optimal cost of the
m-point prior nu (inner global minimisation over m-1 gaps: pattern enumeration + local refinement)."""
import itertools, sys, time
import numpy as np
from scipy.optimize import minimize
from lb_float import F_gaps, refine
from packing_float import coverage
k = 0.2

def J(x, p, Delta, opts=None, ntop=12):
    m = len(x); opts = np.array([0.03*Delta, Delta, 6.5]) if opts is None else np.array(opts)
    pats = opts[np.array(list(itertools.product(range(len(opts)), repeat=m-1)))]
    Fp = F_gaps(pats, x, p, k)
    return min(refine(pats[i], x, p, k) for i in np.argsort(Fp)[:ntop])

def weights(z, m):
    """symmetric weights from free parameters (softmax of half the pattern)"""
    h = (m + 1)//2; a = np.exp(np.concatenate([[0.0], z[:h-1]]))
    full = np.concatenate([a, a[::-1][(m % 2):]]); return full/full.sum()

def obj(z, m, with_cov=True):
    Delta = z[-1]
    if not (0.8 <= Delta <= 5.5): return 0.0
    p = weights(z, m); x = Delta*np.arange(m)
    v = J(x, p, Delta)
    return v*(coverage(p, Delta, ns=6) if with_cov else 1.0)

if __name__ == "__main__":
    m = int(sys.argv[1]); nrand = int(sys.argv[2]); rng = np.random.default_rng(m); h = (m + 1)//2; t0 = time.time()
    cands = []
    for _ in range(nrand):
        z = np.concatenate([rng.uniform(-1.2, 1.2, h-1), [rng.uniform(1.0, 4.6)]]); cands.append((obj(z, m), tuple(z)))
    cands.sort(reverse=True); print("m=%d random stage best: %.5f  (%.0fs)" % (m, cands[0][0], time.time()-t0), flush=True)
    best = (0, None)
    for v0, z0 in cands[:4]:
        r = minimize(lambda z: -obj(z, m), np.array(z0), method="Nelder-Mead", options={"xatol": 2e-3, "fatol": 2e-6, "maxfev": 160})
        best = max(best, (-r.fun, tuple(r.x)))
        print("  refined from %.5f -> %.5f  Delta=%.4f weights=%s  (%.0fs)" % (v0, -r.fun, r.x[-1], np.round(weights(r.x, m), 4), time.time()-t0), flush=True)
    z = np.array(best[1]); p = weights(z, m); Delta = z[-1]; x = Delta*np.arange(m)
    # more thorough inner minimisation at the final pattern (5 start values per gap, more refinements)
    Jr = min(J(x, p, Delta, ntop=25), J(x, p, Delta, opts=[0.03*Delta, Delta, 4.5, 6.5, 9.0], ntop=40))
    cov = coverage(p, Delta, ns=12)
    print("RESULT m=%d: Delta=%.4f span=%.2f weights=%s  J*(nu)=%.5f (robust inner search)  coverage=%.5f  bound=%.5f" % (m, Delta, Delta*(m-1), np.round(p, 4), Jr, cov, Jr*cov), flush=True)
