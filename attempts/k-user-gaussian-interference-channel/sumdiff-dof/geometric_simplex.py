"""Float evaluations quoted in Claim 3 and Dead ends (not certificates).
(a) i.i.d. geometric U,V: P[U=k] = (1-e) e^k, truncated at k < 400; optimize e.
(b) 'simplex' law: U = 0 w.p. 1-e, else uniform on {e_1..e_D} in Z^D; optimize e.
Run: python3 geometric_simplex.py"""
import numpy as np
from scipy.optimize import minimize_scalar

def H(p):
    p = p[p > 1e-300]; return -(p * np.log2(p)).sum()

def geo(e, M=400):
    k = np.arange(M); u = (1 - e) * e**k
    return H(np.convolve(u, u)) / H(np.convolve(u, u[::-1]))

r = minimize_scalar(geo, bounds=(1e-4, 0.9), method="bounded")
print("geometric: eps", r.x, "ratio", r.fun, "DoF lb", 2 - r.fun)

def Hm(ps, ms):
    ps = np.array(ps, float); ms = np.array(ms, float); m = ps > 0
    return -(ms[m] * ps[m] * np.log2(ps[m])).sum()

def simplex(e, D):
    a = 1 - e
    Hs = Hm([a * a, 2 * e * a / D, 2 * e * e / D / D, e * e / D / D], [1, D, D * (D - 1) / 2, D])
    Hd = Hm([a * a + e * e / D, e * a / D, e * e / D / D], [1, 2 * D, D * (D - 1)])
    return Hs / Hd

for D in [1, 2, 3, 5, 10, 100]:
    r = minimize_scalar(lambda e: simplex(e, D), bounds=(1e-6, 0.999), method="bounded")
    print("simplex D =", D, "eps", r.x, "ratio", r.fun)
