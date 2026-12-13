"""Independent check of the finite-length first intercept in Claim 2 of
2026-12-12-codex-new-r1-a.md.  After twirling, slot t of a length-n code has
P(00) = p_t q_t and P(11) = (1-p_t)(1-q_t) with independent sector laws, and the
length-n intercept is max min(sum_t p_t q_t, b sum_t (1-p_t)(1-q_t)) / n, b = log2 3.
We compare a direct optimisation over (p_t, q_t) with the closed form
max_s min{s, b[1 - s - 2(sqrt r - r)/n]}, r = ns - floor(ns)."""
import numpy as np
from scipy.optimize import minimize

b = np.log2(3)


def closed(n, grid=200001):
    s = np.linspace(0, 1, grid)
    r = n * s - np.floor(n * s)
    return np.max(np.minimum(s, b * (1 - s - 2 * (np.sqrt(r) - r) / n)))


def direct(n, restarts=200, seed=0):
    rng = np.random.default_rng(seed)
    best = 0
    for _ in range(restarts):
        x0 = rng.uniform(-3, 3, size=2 * n)

        def f(x):
            p, q = 1 / (1 + np.exp(-x[:n])), 1 / (1 + np.exp(-x[n:]))
            return -min((p * q).sum(), b * ((1 - p) * (1 - q)).sum()) / n
        res = minimize(f, x0, method='Nelder-Mead', options={'xatol': 1e-10, 'fatol': 1e-12, 'maxiter': 20000})
        best = max(best, -res.fun)
    return best


if __name__ == '__main__':
    print('limit b/(1+b) =', b / (1 + b))
    for n in range(1, 6):
        print(n, 'closed=%.6f direct=%.6f' % (closed(n), direct(n)))
    for n in [10, 100, 1000]:
        print(n, 'closed=%.6f' % closed(n))
