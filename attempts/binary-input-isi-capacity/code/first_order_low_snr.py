"""Low-SNR checks for first-order Markov inputs on the dicode channel.

Normalisation: Y_t = s*(X_t - X_{t-1}) + Z_t, Z_t ~ N(0,1), s = 1/sigma, rates in nats.

Part 1: the closed-form Gaussian (spectral) upper bound G(lam, s) for a
        stationary symmetric first-order chain with X-autocorrelation lam^|k|,
          G = 0.5*log((a + sqrt(a^2 - b^2))/2),
          a = 1 + lam^2 + 2 s^2 (1 - lam^2),  b = 2 lam + 2 s^2 (1 - lam^2),
        is (i) compared with direct quadrature of 0.5*int log(1+s^2 S_D) dw/2pi,
        (ii) maximised over lam, and (iii) checked against 2s^2 - 4s^3 + 28 s^4.
Part 2: Monte Carlo (forward recursion) estimate of the actual information rate
        of the symmetric first-order chain with U-change probability p = s
        (X flip probability 1 - s), compared with 2s^2 - 4s^3 and with G.

Run: python3 attempts/binary-input-isi-capacity/code/first_order_low_snr.py
Deterministic seed; Part 2 takes about a minute.
"""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar


def G(lam, s):
    a = 1 + lam**2 + 2 * s**2 * (1 - lam**2)
    b = 2 * lam + 2 * s**2 * (1 - lam**2)
    return 0.5 * np.log((a + np.sqrt(max(a * a - b * b, 0.0))) / 2)


def G_quad(lam, s):
    def f(w):
        SD = (1 - lam**2) * 2 * (1 - np.cos(w)) / (1 + lam**2 - 2 * lam * np.cos(w))
        return 0.5 * np.log1p(s**2 * SD)
    return quad(f, -np.pi, np.pi, limit=400, points=[np.pi * 0.999])[0] / (2 * np.pi)


def Gmax(s):
    # parametrise lam = -1 + eps, eps in (0, 2); maximise over log(eps)
    res = minimize_scalar(lambda le: -G(-1 + np.exp(le), s),
                          bounds=(np.log(1e-12), np.log(1.999)), method="bounded",
                          options={"xatol": 1e-12})
    # safety: dense grid
    grid = -1 + np.exp(np.linspace(np.log(1e-12), np.log(1.999), 20001))
    gv = max(G(l, s) for l in grid)
    return max(-res.fun, gv), np.exp(res.x)


def part1():
    print("Part 1: closed form vs quadrature")
    for s in [0.3, 0.1, 0.03]:
        for lam in [-0.99, -0.9, -0.5, 0.0, 0.5]:
            print(f"  s={s:5.3f} lam={lam:6.2f}  closed={G(lam, s):.12e}  quad={G_quad(lam, s):.12e}")
    print("Part 1: max over lam;  coef=(2s^2-Gmax)/s^3 (-> 4),  eps*/(2s) (-> 1)")
    worst = np.inf
    for s in [1/6, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002, 0.001]:
        gm, eps = Gmax(s)
        bound = 2 * s**2 - 4 * s**3 + 28 * s**4
        worst = min(worst, bound - gm)
        print(f"  s={s:7.4f}  Gmax={gm:.10e}  coef={(2*s**2-gm)/s**3:.6f}  eps*/(2s)={eps/(2*s):.5f}  "
              f"bound-Gmax={bound-gm:.3e}")
    print("  min over listed s of (2s^2-4s^3+28s^4 - Gmax):", worst, "(must be >= 0)")


def mc_rate(s, p, nchains=4000, nsteps=6000, burn=500, seed=1):
    """Forward-recursion estimate of the information rate (nats/use) of the
    stationary symmetric first-order X-chain with P(X_t = X_{t-1}) = p."""
    rng = np.random.default_rng(seed)
    x_prev = rng.choice([-1.0, 1.0], size=nchains)
    states = np.array([-1.0, 1.0])
    P = np.array([[p, 1 - p], [1 - p, p]])  # P[i,j] = P(x_t = states[j] | x_{t-1} = states[i])
    alpha = np.full((nchains, 2), 0.5)      # filtering law of x_{t-1}
    acc = 0.0
    cnt = 0
    for t in range(nsteps):
        flip = rng.random(nchains) > p
        x = np.where(flip, -x_prev, x_prev)
        y = s * (x - x_prev) + rng.standard_normal(nchains)
        # joint over (x_{t-1}=i, x_t=j)
        mean = s * (states[None, None, :] - states[None, :, None])  # [1,i,j]
        lik = np.exp(-0.5 * (y[:, None, None] - mean) ** 2)        # without 1/sqrt(2pi)
        joint = alpha[:, :, None] * P[None, :, :] * lik
        norm = joint.sum(axis=(1, 2))
        if t >= burn:
            # log p(y_t|y^{t-1}) + 0.5*log(2pi) = log norm ; noise log-density term
            # I-rate = E[-log p(y|past)] - h(Z) = E[-log norm] + 0.5*log(2pi) - 0.5*log(2pi e)
            acc += np.sum(-np.log(norm)) - nchains * 0.5
            cnt += nchains
        alpha = joint.sum(axis=1) / norm[:, None]
        x_prev = x
    return acc / cnt


def part2():
    print("Part 2: Monte Carlo rate of symmetric first-order chain with p=s")
    for s in [0.25, 0.15, 0.1]:
        est = []
        for seed in range(1, 4):
            est.append(mc_rate(s, s, seed=seed))
        est = np.array(est)
        lam = -(1 - 2 * s)
        print(f"  s={s:5.3f}  MC rate={est.mean():.6f} +- {est.std(ddof=1)/np.sqrt(len(est)):.6f}"
              f"  G(lam,s)={G(lam, s):.6f}  2s^2-4s^3={2*s**2-4*s**3:.6f}  Gmax={Gmax(s)[0]:.6f}"
              f"  iud~G(0,s)={G(0.0, s):.6f}")


if __name__ == "__main__":
    part1()
    part2()
