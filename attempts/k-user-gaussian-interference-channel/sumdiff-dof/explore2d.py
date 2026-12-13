"""Exploratory float search: U, V independent on {0..m}^2 (arbitrary joint pmf on
the grid), minimizing H(U+V)/H(U-V).  By a Freiman embedding (x,y) -> x + M y,
M > 4m, the same ratio is attained by integer-valued variables.
Usage: python3 explore2d.py m iid|pair restarts seed"""
import sys
import numpy as np
from scipy.signal import convolve2d
from scipy.optimize import minimize

def H(p):
    p = p[p > 1e-300]; return -(p * np.log2(p)).sum()

def softmax(z):
    z = z - z.max(); w = np.exp(z); return w / w.sum()

def ratio(u, v):
    s = convolve2d(u, v); d = convolve2d(u, v[::-1, ::-1])
    return H(s.ravel()) / H(d.ravel())

if __name__ == "__main__":
    m = int(sys.argv[1]); iid = sys.argv[2] == "iid"; R = int(sys.argv[3])
    rng = np.random.default_rng(int(sys.argv[4])); n = (m + 1) ** 2
    best = (9, None)
    for _ in range(R):
        z0 = rng.normal(scale=4, size=n if iid else 2 * n)
        def f(z):
            u = softmax(z[:n]).reshape(m + 1, m + 1)
            v = u if iid else softmax(z[n:]).reshape(m + 1, m + 1)
            return ratio(u, v)
        r = minimize(f, z0, method="BFGS")
        if r.fun < best[0]:
            best = (r.fun, r.x)
    z = best[1]
    np.set_printoptions(precision=5, suppress=True)
    print("ratio", best[0], "DoF lb", 2 - best[0])
    print(softmax(z[:n]).reshape(m + 1, m + 1))
    if not iid:
        print(softmax(z[n:]).reshape(m + 1, m + 1))
