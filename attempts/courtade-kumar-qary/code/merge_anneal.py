"""Bit-flip simulated annealing over subsets A of [k1]x[k2]x[k3] (uniform) maximizing
   objective = min_pair g_pair   (mode 'min': attacks the exists-a-good-merge hypothesis EM)
or            g_(1,2)            (mode 'p12': attacks pairwise merging of coordinates 1,2)
with g_pair = E Phi(c + T^{x3} 1_A) - E Phi(c + (R_pair x T) 1_A), Phi(u)=u ln u, c=0.
Usage: python3 merge_anneal.py k1 k2 k3 mode restarts steps seed
"""
import numpy as np, sys

def Phi(u):
    out = np.zeros_like(u); m = u > 0; out[m] = u[m]*np.log(u[m]); return out

def noise(F, axes, r):
    return r*F + (1-r)*F.mean(axis=axes, keepdims=True)

def gaps(A, r):
    F = A.astype(float)
    full = noise(noise(noise(F, 0, r), 1, r), 2, r)
    L = Phi(full).mean()
    return [L-Phi(noise(noise(F, pr, r), o, r)).mean() for pr, o in [((0, 1), 2), ((0, 2), 1), ((1, 2), 0)]]

k1, k2, k3 = (int(v) for v in sys.argv[1:4]); mode = sys.argv[4]
R, STEPS, seed = (int(v) for v in sys.argv[5:8])
rng = np.random.default_rng(seed)
obj = (lambda g: min(g)) if mode == "min" else (lambda g: g[0])
best = (-1, None)
for rs in range(R):
    r = float(rng.choice([0.15, 0.3, 0.43, 0.6, 0.8]))
    A = rng.random((k1, k2, k3)) < rng.uniform(0.2, 0.8)
    cur = obj(gaps(A, r)); T0 = 1e-4
    for s in range(STEPS):
        B = A.copy(); i = tuple(rng.integers(0, [k1, k2, k3])); B[i] = ~B[i]
        if B.sum() in (0, B.size): continue
        v = obj(gaps(B, r)); temp = T0*(1-s/STEPS)+1e-12
        if v > cur or rng.random() < np.exp((v-cur)/temp):
            A, cur = B, v
        if cur > best[0]: best = (cur, (r, A.astype(int).copy()))
print("best objective", best[0], "r =", best[1][0] if best[1] else None)
if best[1] is not None: print(best[1][1].tolist())
