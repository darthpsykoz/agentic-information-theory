"""Exploratory float search for small ratio H(U+V)/H(U-V), U,V independent on {0..m}.
Not a proof; certify.py re-evaluates the reported distributions rigorously."""
import sys
import numpy as np
from scipy.optimize import minimize

def H(p):
    p = p[p > 1e-300]
    return -(p * np.log2(p)).sum()

def ratio_from(u, v):
    s = np.convolve(u, v)
    d = np.convolve(u, v[::-1])
    return H(s) / H(d)

def sb():
    e = 0.08
    u = np.array([e**3, e**2, e, 1 - e - e**2 - e**3])
    return ratio_from(u, u)

def softmax(z):
    z = z - z.max()
    w = np.exp(z)
    return w / w.sum()

def search(m, iid, trials, seed):
    rng = np.random.default_rng(seed)
    best = (9, None)
    for t in range(trials):
        n = m + 1 if iid else 2 * (m + 1)
        z0 = rng.normal(scale=3.0, size=n)
        def f(z):
            u = softmax(z[: m + 1])
            v = u if iid else softmax(z[m + 1 :])
            return ratio_from(u, v)
        r = minimize(f, z0, method="Nelder-Mead",
                     options={"maxiter": 20000, "xatol": 1e-10, "fatol": 1e-13})
        r = minimize(f, r.x, method="BFGS")
        if r.fun < best[0]:
            best = (r.fun, r.x.copy())
    z = best[1]
    u = softmax(z[: m + 1]); v = u if iid else softmax(z[m + 1 :])
    return best[0], u, v

if __name__ == "__main__":
    print("Stotz-Bolcskei distribution: ratio", sb(), "DoF lb", 2 - sb())
    m = int(sys.argv[1]); iid = sys.argv[2] == "iid"; trials = int(sys.argv[3])
    val, u, v = search(m, iid, trials, 0)
    np.set_printoptions(precision=6, linewidth=150)
    print(m, iid, "ratio", val, "DoF lb", 2 - val)
    print("u", u); print("v", v)
