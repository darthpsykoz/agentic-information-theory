"""Floating-point (not certified) computation of the best i.i.d. high-SNR constant
   J_iid(p0,p1) = sup_f  h(f) - (1/2) E log(p0 U2 + p1 U1),  U1, U2 iid ~ f on [0,1],
versus the Markov optimum log rho(p0,p1).  By the Markov-genie bound with an i.i.d. input,
i.i.d. inputs achieve at least (1/2)log A + log p0 + J_iid - (1/2)log(2 pi e) + o(1) (p0 >= p1).
Stationarity condition: f(y) ∝ exp(-(1/2) int f(x)[log(p0 y + p1 x) + log(p0 x + p1 y)] dx).
"""
import numpy as np

def J_iid(p0, p1, N=1200, iters=600):
    x = np.array([(i / N) ** 3 for i in range(N + 1)]); mid = 0.5 * (x[1:] + x[:-1]); w = np.diff(x)
    L = np.log(p0 * mid[:, None] + p1 * mid[None, :])        # L[y, x] = log(p0 y + p1 x)
    f = np.ones(N)
    for _ in range(iters):
        pot = 0.5 * ((L + L.T) @ (f * w))
        g = np.exp(-(pot - pot.min())); g /= np.sum(g * w)
        f = 0.5 * f + 0.5 * g
    h = -np.sum(f * np.log(f) * w)
    e = 0.5 * np.sum((f * w)[:, None] * (f * w)[None, :] * L)
    return h - e

def log_rho(p0, p1, N=1200):
    x = np.array([(i / N) ** 3 for i in range(N + 1)]); mid = 0.5 * (x[1:] + x[:-1])
    A = (2.0 / p0) * (np.sqrt(p0 * x[None, 1:] + p1 * mid[:, None]) - np.sqrt(p0 * x[None, :-1] + p1 * mid[:, None]))
    f = np.ones(N)
    for _ in range(3000):
        g = A @ f; r = g.max() / f.max(); f = g / g.max()
    return np.log(r)

if __name__ == "__main__":
    for p0, p1 in [(1.0, 0.25), (1.0, 0.5), (1.0, 1.0)]:
        ji, lr = J_iid(p0, p1), log_rho(p0, p1)
        print(f"p0={p0} p1={p1}: J_iid ~ {ji:.5f}   log rho ~ {lr:.5f}   Markov gain over best iid (lower-bound sense) ~ {lr - ji:.5f} nats")
