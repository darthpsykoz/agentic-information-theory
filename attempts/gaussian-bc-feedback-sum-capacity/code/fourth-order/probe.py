"""Probe which ingredients of the M=3 optimum matter (scratch exploration)."""
import numpy as np
from scipy.optimize import minimize
from k4 import K_exact

M = 3


def build(p, mask):
    a = np.zeros(M); b = np.zeros(M); k = np.zeros((M, M)); m = np.zeros((M, M))
    it = iter(p)
    for name, idx in mask:
        v = next(it)
        if name == 'a': a[idx] = v
        if name == 'b': b[idx] = v
        if name == 'k': k[idx] = v
        if name == 'm': m[idx] = v
    return a, b, k, m


def best(mask, tries=5):
    out = -np.inf; arg = None
    rng = np.random.default_rng(0)
    for _ in range(tries):
        f = lambda p: -(lambda r: r[0] / r[1] ** 2)(K_exact(*build(p, mask), Rs=(10, 20)))
        res = minimize(f, rng.normal(size=len(mask)), method='Nelder-Mead',
                       options={'maxiter': 4000, 'xatol': 1e-10, 'fatol': 1e-12})
        if -res.fun > out:
            out, arg = -res.fun, res.x
    return out, arg


full = [('b', 0), ('a', 1), ('a', 2), ('k', (1, 0)), ('k', (2, 0)), ('m', (2, 1))]
for drop in [None] + list(range(len(full))):
    mask = [x for i, x in enumerate(full) if i != drop]
    v, arg = best(mask)
    print('drop', None if drop is None else full[drop], '-> K/E^2 =', round(v, 6), np.round(arg, 3))
