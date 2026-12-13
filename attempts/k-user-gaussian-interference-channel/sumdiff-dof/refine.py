"""Local refinement from a geometric start: U on {0..m}, V on {0..m} independent,
minimize H(U+V)/H(U+lam*V) for integer or rational lam = a/b (computed on the
lattice: b*U + a*V has the same entropy as U + (a/b) V).
Usage: python3 refine.py m a b iid|pair"""
import sys
import numpy as np
from scipy.optimize import minimize

def H(p):
    p = p[p > 1e-300]; return -(p * np.log2(p)).sum()

def lincomb(u, v, a, b):
    # pmf of b*U + a*V (a may be negative), U,V on {0..m}
    m = len(u) - 1
    out = {}
    for i in range(m + 1):
        for j in range(m + 1):
            k = b * i + a * j
            out[k] = out.get(k, 0.0) + u[i] * v[j]
    return np.array(list(out.values()))

def ratio(u, v, a, b):
    return H(np.convolve(u, v)) / H(lincomb(u, v, a, b))

def softmax(z):
    z = z - z.max(); w = np.exp(z); return w / w.sum()

if __name__ == "__main__":
    m, a, b = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); iid = sys.argv[4] == "iid"
    best = (9, None)
    rng = np.random.default_rng(0)
    for eps in [0.03, 0.05, 0.0666, 0.1, 0.2, 0.4]:
        for rev in [False, True]:
            for trial in range(3):
                z0 = np.arange(m + 1) * np.log(eps)
                if rev: z0 = z0[::-1]
                z0 = z0 + rng.normal(scale=0.3 * trial, size=m + 1)
                z0 = z0 if iid else np.concatenate([z0, z0 + rng.normal(scale=0.3, size=m + 1)])
                def f(z):
                    u = softmax(z[: m + 1]); v = u if iid else softmax(z[m + 1 :])
                    return ratio(u, v, a, b)
                r = minimize(f, z0, method="BFGS", options={"gtol": 1e-12})
                if r.fun < best[0]: best = (r.fun, r.x)
    z = best[1]; u = softmax(z[: m + 1]); v = u if iid else softmax(z[m + 1 :])
    np.set_printoptions(precision=8, linewidth=160)
    print(f"m={m} lam={a}/{b} iid={iid} ratio={best[0]:.8f} DoF_lb={2-best[0]:.8f}")
    print("u", u); print("v", v)
