"""Float helper: optimized symmetric five-point inputs {0, +-r, +-A} on a grid of A.
Output refgrid.json: list of [A, r/A, w0, wr] (w_A = 1 - w0 - wr).  These are only
*seeds*: the certificate re-evaluates the mutual information of whatever input it uses
in ball arithmetic, so its validity never depends on the optimality of these numbers."""
import json
import numpy as np
from scipy.optimize import minimize
t = np.arange(-440, 441) * 0.025
wt = 0.025 * np.exp(-t * t / 2) / np.sqrt(2 * np.pi)


def logM(groups, y):
    terms = []
    for r, w in groups:
        if w <= 0:
            continue
        lc = np.logaddexp(r * y, -r * y) - np.log(2) if r > 0 else 0 * y
        terms.append(np.log(w) - r * r / 2 + lc)
    return np.logaddexp.reduce(np.array(terms), axis=0)


def f(groups, x):
    return x * x / 2 - np.sum(wt * logM(groups, x + t))


def I(groups):
    return sum(w * f(groups, r) for r, w in groups)


def five(A, v):
    rho = 1 / (1 + np.exp(-v[0]))
    e = np.exp([v[1], v[2], 0.0]); e /= e.sum()
    return [(0.0, e[0]), (rho * A, e[1]), (A, e[2])]


if __name__ == "__main__":
    out = []
    v = np.array([np.log(1.244 / 4.03 / (1 - 1.244 / 4.03)), np.log(0.0055 / 0.583), np.log(0.411 / 0.583)])
    for A in np.round(np.arange(4.02, 5.95, 0.01), 4):
        r = minimize(lambda u: -I(five(A, u)), v, method='BFGS', options=dict(gtol=1e-12))
        v = r.x
        g = five(A, v)
        out.append([float(A), float(g[1][0] / A), float(g[0][1]), float(g[1][1])])
        print(A, -r.fun, out[-1], flush=True)
    json.dump(out, open("refgrid.json", "w"), indent=0)
