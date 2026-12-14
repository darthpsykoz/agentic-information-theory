"""Referee check (2026-12-14, claude-opus-5-5): first-order Markov capacity of
the (1,inf)-RLL BEC and BSC at high noise, testing the m = 1 instance of
Claim 1 of 2026-12-13-codex-scheduled.md:
    (C0 - C_1) / t^{5/3} -> 3/2 (J_s/2)^{2/3}
    = 0.4062705536 (BEC),  0.375 (BSC).

BEC (deterministic, float64): for the chain P(1|0)=p, P(0|1)=1 the
nearest-revelation formula is exact (Li-Han Cor. 2.5 / Rameshwar Thm 4.4.3):
    C0 - R = t D(d) + t^2 sum_{k>=1} (1-t)^{k-1} I(X_0;X_{-k}),
with I_k from the closed-form k-step matrix (eigenvalue -p).  C_1 is the
maximum over p (bounded scalar search, then golden refinement).

BSC (Monte Carlo, labelled as such): the exact sign filter
    M+ = (M + sqrt(t) Y)/(1 + sqrt(t) M Y),  M_next = q - (1-q) M+
is simulated on many parallel chains, and C0 - R = E D(sqrt(t) M) is
estimated, at q = P(0|0) = 2a/s with a = 1/2 (the claimed optimiser).
This tests the filtering identity in the attempt; it is not a certificate.
"""
import math
import numpy as np
from scipy.optimize import minimize_scalar

LN2 = math.log(2)


def hb(x):
    x = np.clip(x, 1e-300, 1 - 1e-16)
    return -(x * np.log(x) + (1 - x) * np.log1p(-x))


def D(u):
    u = np.asarray(u, dtype=float)
    return LN2 - hb((1 - u) / 2)


def bec_loss(p, t):
    pi1 = p / (1 + p)
    pi0 = 1 - pi1
    d = pi0 - pi1  # E (-1)^X = P(00)
    H0 = hb(pi1)
    K = int(50 / (1 - p)) + 100  # I_k = O(p^(2k)); tail < e^-90
    k = np.arange(1, K + 1, dtype=float)
    pk = np.exp(k * np.log(p)) * np.where(k % 2 == 0, 1.0, -1.0)
    q01 = pi1 * (1 - pk)
    q11 = pi1 + pi0 * pk
    Ik = H0 - (pi0 * hb(q01) + pi1 * hb(q11))
    w = np.exp((k - 1) * np.log1p(-t))
    return t * float(D(d)) + t * t * float(np.sum(w * Ik))


def bec_C1_loss(t):
    s = t ** (-1 / 3)
    f = lambda a: bec_loss(1 - 2 * a / s, t)
    r = minimize_scalar(f, bounds=(0.05, 3.0), method="bounded",
                        options={"xatol": 1e-10})
    return r.fun, r.x


def bsc_loss_mc(t, a=0.5, chains=20000, burn=None, steps=None, seed=1):
    rng = np.random.default_rng(seed)
    s = t ** (-1 / 3)
    q = 2 * a / s
    st = math.sqrt(t)
    burn = burn or int(30 * s)
    steps = steps or int(400 * s)
    d = q / (2 - q)
    x = (rng.random(chains) < 1 / (1 + (1 - q))).astype(int)  # rough init
    M = np.full(chains, d)
    acc = 0.0
    acc2 = 0.0
    n = 0
    for i in range(burn + steps):
        Z = 1 - 2 * x
        noise = np.where(rng.random(chains) < (1 + st) / 2, 1, -1)
        Y = Z * noise  # E[Y|Z] = sqrt(t) Z
        if i >= burn:
            v = D(st * M)
            acc += v.mean()
            acc2 += (M * M).mean()
            n += 1
        Mp = (M + st * Y) / (1 + st * M * Y)
        M = q - (1 - q) * Mp
        # next input
        u = rng.random(chains)
        x = np.where(x == 1, 0, (u >= q).astype(int))
    return acc / n, acc2 / n


def main():
    target_bec = 0.4062705536
    print("BEC first-order: t, a_opt, (C0-C1)/t^(5/3)  [limit claimed %.10f]"
          % target_bec)
    for t in (1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8):
        loss, a = bec_C1_loss(t)
        print("  t=%.0e  a_opt=%.6f  ratio=%.8f" % (t, a, loss / t ** (5 / 3)))
    print("BSC first-order, a=1/2, Monte Carlo: t, E D(sqrt t M)/t^(5/3)"
          "  [limit claimed 0.375]")
    for t in (1e-4, 1e-5, 1e-6):
        val, m2 = bsc_loss_mc(t)
        print("  t=%.0e  ratio=%.5f  (t E M^2/2)/t^(5/3)=%.5f" %
              (t, val / t ** (5 / 3), t * m2 / 2 / t ** (5 / 3)))


if __name__ == "__main__":
    main()
