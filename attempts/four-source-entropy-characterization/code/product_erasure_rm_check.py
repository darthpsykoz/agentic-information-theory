"""Sanity check for 2026-12-12-claude-opus-5-5-product-erasure-nested-binning-gap.md.

Source: X=(A,B), A,B iid fair bits; Y1 = (BEC_e(A), BEC_e(B)) with independent
erasures; Y2 = B; Y3 = A.  Weight w = (0, 2, -1, -1).

For random finite chains U1 - U2 - X (the R_2 family of the gemini 12-06 attempt,
Claim 2) we compute I(Y_j;U_r) exactly from the joint law (Y1 built as a 9-ary
channel), check the identity I(V;Y1) = (1-e)^2 I(V;AB) + e(1-e)(I(V;A)+I(V;B)),
and maximise w.v - const over a grid of feasible (t1,t2,t3).  The proved bound is
max(e, 3e-1) (= 1/2 at e = 1/2), whereas s_P(w) - const = 2e.

This is a sanity check only (random chains + grid = lower estimates of the R_2
maximum); the bound itself is proved by hand in the attempt file.

Usage: python3 product_erasure_rm_check.py [trials=300] [seed=0] [e=0.5]
"""
import itertools
import sys

import numpy as np


def H(p):
    p = np.asarray(p, float).ravel()
    p = p[p > 1e-15]
    return float(-(p * np.log2(p)).sum())


def channels(e):
    xs = [(a, b) for a in (0, 1) for b in (0, 1)]
    Y1 = np.zeros((4, 9))
    for i, (a, b) in enumerate(xs):
        for ea in (0, 1):
            for eb in (0, 1):
                ya = 2 if ea else a
                yb = 2 if eb else b
                Y1[i, 3 * ya + yb] += (e if ea else 1 - e) * (e if eb else 1 - e)
    Y2 = np.array([[1 - b, b] for (a, b) in xs], float)  # Y2 = B
    Y3 = np.array([[1 - a, a] for (a, b) in xs], float)  # Y3 = A
    return Y1, Y2, Y3


def mi(pu_x, px, W):
    """I(U;Y) for joint p(u,x) = px[x] * pu_x[x,u] and channel W[x,y]."""
    joint = px[:, None] * pu_x
    pu = joint.sum(0)
    py = px @ W
    puy = joint.T @ W
    return H(pu) + H(py) - H(puy)


def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    e = float(sys.argv[3]) if len(sys.argv) > 3 else 0.5
    rng = np.random.default_rng(seed)
    W1, W2, W3 = channels(e)
    px = np.full(4, 0.25)
    worst_id = 0.0
    best = -1e9
    grid = np.linspace(0, 1, 21)
    for _ in range(trials):
        k2 = rng.integers(2, 6)
        k1 = rng.integers(1, 4)
        conc = rng.choice([0.1, 0.5, 2.0])
        p2_x = rng.dirichlet([conc] * k2, size=4)   # U2 | X
        p1_2 = rng.dirichlet([conc] * k1, size=k2)  # U1 | U2
        chain = [p2_x @ p1_2, p2_x, np.eye(4)]      # U1, U2, U3 = X
        I = []
        for pux in chain:
            Ij = [mi(pux, px, W) for W in (W1, W2, W3)]
            z = mi(pux, px, np.eye(4))
            xa, yb = Ij[2], Ij[1]
            worst_id = max(worst_id, abs(Ij[0] - ((1 - e) ** 2 * z + e * (1 - e) * (xa + yb))))
            I.append((Ij, z))
        cond = [I[0][1], I[1][1] - I[0][1], I[2][1] - I[1][1]]
        for f1, f2, f3 in itertools.product(grid, grid, grid):
            t1 = f1 * cond[0]
            t2 = f2 * (t1 + cond[1])
            t3 = f3 * (t2 + cond[2])
            ts = [t1, t2, t3]
            g = [max([0.0] + [I[r][0][j] - ts[r] for r in range(3)]) for j in range(3)]
            best = max(best, -2 * g[0] + g[1] + g[2])
    print(f"e={e} trials={trials} seed={seed}")
    print(f"max |I(V;Y1) - (1-e)^2 I(V;X) - e(1-e)(I(V;A)+I(V;B))| = {worst_id:.2e}")
    print(f"best random-chain R_2 value (w.v - const) = {best:.6f}")
    print(f"proved R_m bound max(e,3e-1) = {max(e, 3 * e - 1):.6f}; s_P(w) - const = 2e = {2 * e:.6f}")


if __name__ == "__main__":
    main()
