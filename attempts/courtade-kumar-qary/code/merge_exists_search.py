"""Search for sets A in [k1] x [k2] x Omega3 (Omega3 atomless, described by the law w of
the sections) violating EVERY pairwise merge, i.e. maximize
     min_{pairs} [ E Phi(c + T^{x3} 1_A) - E Phi(c + (R_pair x T) 1_A) ].
A positive value refutes the 'exists a good merge' hypothesis (EM).
Also reports the largest violation of the single pair (1,2) found and the smallest
SSCI slack seen.
Usage: python3 merge_exists_search.py k1 k2 samples seed
"""
import numpy as np, sys

def Phi(u):
    u = np.asarray(u, float); out = np.zeros_like(u); m = u > 0
    out[m] = u[m]*np.log(u[m]); return out

def types(k1, k2):
    cells = k1*k2
    return np.array([[(t >> j) & 1 for j in range(cells)] for t in range(2**cells)], float).reshape(-1, k1, k2)

def noise(F, w, axes, r):
    """F has shape (T,k1,k2); axis 0 is Omega3 with weights w. Resample `axes` jointly."""
    a = 1-r
    M = F
    if 1 in axes: M = M.mean(axis=1, keepdims=True)
    if 2 in axes: M = M.mean(axis=2, keepdims=True)
    if 0 in axes: M = np.tensordot(w, M, axes=1)[None]
    return r*F + a*M

def EPhi(F, w, c):
    return float(np.dot(w, Phi(c+F).mean(axis=(1, 2))))

def gaps(w, S, r, c):
    full = noise(noise(noise(S, w, (0,), r), w, (1,), r), w, (2,), r)
    L = EPhi(full, w, c)
    out = []
    for pair, other in [((1, 2), (0,)), ((0, 1), (2,)), ((0, 2), (1,))]:
        out.append(L-EPhi(noise(noise(S, w, pair, r), w, other, r), w, c))
    p = float(np.dot(w, S.mean(axis=(1, 2))))
    a = 1-r
    G = p*Phi(np.array([r+a*p]))[0]+(1-p)*Phi(np.array([a*p]))[0]
    return out, G-L

if __name__ == "__main__":
    k1, k2, N, seed = (int(v) for v in sys.argv[1:5])
    rng = np.random.default_rng(seed)
    S = types(k1, k2)
    bestmin, best12, minssci = -1, -1, 1
    for it in range(N):
        r = rng.choice([0.05, 0.15, 0.3, 0.43, 0.6, 0.8, 0.95])
        c = rng.choice([0.0, 0.0, 0.05, 0.5])
        support = rng.choice(len(S), size=rng.integers(2, 7), replace=False)
        w = np.zeros(len(S)); w[support] = rng.dirichlet(np.ones(len(support))*0.7)
        g, sl = gaps(w, S, r, c)
        # local refinement of the min-gap on the chosen support
        cur = min(g)
        for _ in range(60):
            w2 = w.copy(); w2[support] = np.abs(w2[support]+rng.normal(size=len(support))*0.03)
            w2 /= w2.sum()
            g2, sl2 = gaps(w2, S, r, c)
            if min(g2) > cur: w, cur, g, sl = w2, min(g2), g2, sl2
        if cur > bestmin: bestmin, argmin = cur, (r, c, {int(i): round(float(w[i]), 4) for i in support})
        if g[0] > best12: best12 = g[0]
        if c == 0: minssci = min(minssci, sl)
    print("max over sets of min-over-pairs (L-R):", bestmin, argmin)
    print("max single-pair (1,2) violation seen:", best12)
    print("min SSCI slack (c=0) seen:", minssci)
