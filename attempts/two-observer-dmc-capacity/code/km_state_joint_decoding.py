"""Inner bounds for the Korner-Marton state channel W_q (attempt
2026-12-12-claude-opus-5-5-km-state-coset-side-info.md).

Achievable corner points (R1, R2, r), u = h(D), F(u) = h(q * D), c = 1 - h(q):
  O    origin                                   (0, 0, 0)
  DF   decode-and-forward at observer 2         (0, c, c)
  N(u) nested scheme of the 2026-12-03 attempt  (F(u), 1 + F(u) - u, 1)
  M(u) coset-side-information scheme (new)      (u, 1, 1 + u - F(u))
  M(u, r) hashed variant (new, sketch)          (u, r + F(u) - u, r),  r <= 1 + u - F(u)
Time sharing gives the convex hull; free disposal of link rate is built into the LP (A_ub).
Every LP column is an achievable point, so each LP value is an achievable rate up to float error.
Exact parameters: q = 1/16; D grid of 401 points on [0, 1/2]; r grid of 41 points for M(u, r).
"""
import numpy as np
from scipy.optimize import linprog

h = lambda x: 0.0 if x <= 0 or x >= 1 else -x*np.log2(x) - (1-x)*np.log2(1-x)
q = 1/16; c = 1 - h(q)
Ds = np.linspace(0, 0.5, 401)
base = [(0, 0, 0), (0, c, c)]
Npts = [(h(q+(1-2*q)*D), 1 + h(q+(1-2*q)*D) - h(D), 1) for D in Ds]
Mpts = [(h(D), 1, 1 + h(D) - h(q+(1-2*q)*D)) for D in Ds]
Mred = []
for D in Ds:
    u, F = h(D), h(q+(1-2*q)*D)
    for t in np.linspace(0, 1, 41):
        r = t*(1 + u - F)
        Mred.append((u, r + F - u, r))

def env(pts, R1, R2, verbose=False):
    pts = np.array(pts)
    res = linprog(-pts[:, 2], A_ub=np.vstack([pts[:, 0], pts[:, 1]]), b_ub=[R1, R2],
                  A_eq=np.ones((1, len(pts))), b_eq=[1], bounds=(0, None), method='highs')
    if verbose:
        for i in np.nonzero(res.x > 1e-7)[0]:
            print(f"      weight {res.x[i]:.5f} on (R1,R2,r) = ({pts[i,0]:.5f}, {pts[i,1]:.5f}, {pts[i,2]:.5f})")
    return -res.fun

print(f"q = {q}, h(q) = {h(q):.6f}, c = {c:.6f}")
print("(R1,R2): old envelope {O,DF,N} | +M(u) | +M(u,r) | cut-set")
for R1, R2 in [(0.5, 1), (0.35, 1), (0.7, 1), (0.9, 1), (0.2, 1), (0.5, 0.9), (0.3, 0.9), (0.5, 1.1), (0.2, 0.95)]:
    a = env(base + Npts, R1, R2)
    b = env(base + Npts + Mpts, R1, R2)
    d = env(base + Npts + Mpts + Mred, R1, R2)
    print(f"  ({R1}, {R2}): {a:.5f} | {b:.5f} | {d:.5f} | {min(1, R2, c + R1):.5f}")
print("optimal mixture at (1/2, 1) with all points:")
env(base + Npts + Mpts + Mred, 0.5, 1, verbose=True)
print("single corner M(1/2): r = 1 + 1/2 - F(1/2) =", end=" ")
from scipy.optimize import brentq
D12 = brentq(lambda D: h(D) - 0.5, 1e-9, 0.5)
print(f"{1.5 - h(q + (1-2*q)*D12):.6f}  (D = h^-1(1/2) = {D12:.6f})")
