"""Penalty-method search for the worst increment g_n(p) = H(p^{*(n+1)}) - H(p^{*n}) - b_n
at input entropy ~h, compared with the centred discrete Gaussian at exactly the same entropy.

p = softmax(theta) on {0..N-1};  minimise g_n(p) + mu*(H(p)-h)^2 with L-BFGS-B from
starts: centred/shifted discrete Gaussians (perturbed), random Dirichlet windows, sparse
random.  For the best point found we report H(p), g_n(p), and g_n(Gauss) at the same H.
float64: |g| below ~1e-11 is not resolved.
Usage: python3 worst_deficit_penalty.py n N seed starts h1 h2 ...
"""
import sys
import numpy as np
from scipy.optimize import minimize, brentq


def H(p):
    q = p[p > 0]
    return float(-(q * np.log(q)).sum())


def gauss(x, v, c):
    w = np.exp(-(x - c) ** 2 / (2 * v))
    return w / w.sum()


def g_and_grad(p, n):
    P = [np.array([1.0])]
    for _ in range(n + 1):
        P.append(np.convolve(P[-1], p))

    def gH(k):
        L = -(np.log(np.maximum(P[k], 1e-300)) + 1.0)
        return k * np.correlate(L, P[k - 1], mode="valid")
    val = H(P[n + 1]) - H(P[n]) - 0.5 * np.log((n + 1) / n)
    return val, gH(n + 1) - gH(n)


def gauss_g(n, h, K=40):
    x = np.arange(-K, K + 1)
    v = brentq(lambda v: H(gauss(x, v, 0.0)) - h, 1e-4, 50)
    return g_and_grad(gauss(x, v, 0.0), n)[0]


def run(n, N, h, seed, starts, mu=1e5):
    rng = np.random.default_rng(seed)
    x = np.arange(N) - (N - 1) // 2

    def F(th):
        th = th - th.max()
        p = np.exp(th)
        p /= p.sum()
        val, gp = g_and_grad(p, n)
        Hp = H(p)
        gHp = -(np.log(np.maximum(p, 1e-300)) + 1.0)
        tot = val + mu * (Hp - h) ** 2
        gtot = gp + 2 * mu * (Hp - h) * gHp
        return tot, p * (gtot - gtot @ p)

    best = (np.inf, None)
    for t in range(starts):
        kind = t % 4
        if kind == 0:
            c = [0.0, 0.25, 0.5][(t // 4) % 3]
            if H(gauss(x, 1e-4, c)) > h:
                c = 0.0
            v = brentq(lambda v: H(gauss(x, v, c)) - h, 1e-4, 50)
            p0 = gauss(x, v, c) * np.exp(0.2 * (t >= 12) * rng.standard_normal(N))
        elif kind == 1:
            w = rng.integers(2, N + 1)
            p0 = np.zeros(N)
            st = rng.integers(0, N - w + 1)
            p0[st:st + w] = rng.dirichlet(np.ones(w) * rng.uniform(0.3, 3))
        elif kind == 2 and best[1] is not None:
            p0 = best[1] * np.exp(0.4 * rng.standard_normal(N))
        else:
            p0 = rng.exponential(size=N) * (rng.random(N) < rng.uniform(0.2, 1))
        th0 = np.log(np.maximum(p0 / p0.sum(), 1e-30))
        res = minimize(F, th0, jac=True, method="L-BFGS-B",
                       options={"maxiter": 5000, "ftol": 1e-16, "gtol": 1e-13})
        th = res.x - res.x.max()
        p = np.exp(th) / np.exp(th).sum()
        if abs(H(p) - h) > 2e-3:
            continue
        val = g_and_grad(p, n)[0]
        # compare against the Gaussian at the *same* entropy
        score = val - gauss_g(n, H(p))
        if val < best[0]:
            best = (val, p, score)
    return best


if __name__ == "__main__":
    n, N, seed, starts = map(int, sys.argv[1:5])
    for h in map(float, sys.argv[5:]):
        val, p, *rest = run(n, N, h, seed, starts)
        if p is None:
            print(f"n={n} h={h}: no feasible point")
            continue
        Hp = H(p)
        gg = gauss_g(n, Hp)
        sup = np.nonzero(p > 1e-7)[0]
        print(f"n={n} N={N} target h={h:.3f} H(p)={Hp:.5f} g_best={val:.6e} "
              f"g_gauss(same H)={gg:.6e} ratio={val / gg:.4f} "
              f"p={np.round(p[sup.min():sup.max() + 1], 5).tolist()}", flush=True)
