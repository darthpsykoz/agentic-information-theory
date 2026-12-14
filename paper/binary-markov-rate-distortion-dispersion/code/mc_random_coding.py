"""Monte Carlo illustration (NOT a proof) of the random-coding bound used in Section VI.

Source: stationary symmetric binary Markov chain, p = 1/4, eps = 0.1, natural logarithms.
Codebook law: Q_{n,d}, the two-state hidden-Markov reconstruction law of Lemma 1, d = D <= D_c.
For N_SAMP source words x ~ P_n we compute log Q_{n,d}(B_k(x)), k = floor(nD), EXACTLY by a
forward recursion over (hidden state, number of errors), using
    Pr(X = x, K = j) = Q_{n,d}(S_j(x)) (1-d)^{n-j} d^j      (Lemma 1, item (e)).
We then find, by bisection, the smallest ln M with  mean_x exp(-M Q(B_k(x))) <= eps
(the Monte Carlo estimate of the random-coding bound), and print
    resid   = ln M - [n h(p) + ln w_D(k) + sqrt(nV) Qinv(eps) + 0.5 ln n]   (should stay bounded)
on the pooled sample, together with the range of the same quantity over the individual batches
(a crude indication of Monte Carlo noise).
where w_D(k) = (1-D)^{n-k} D^k.  Seed fixed for reproducibility.  Runtime: a few minutes.
"""
import math
import numpy as np
from statistics import NormalDist

SEED, N_BATCH, BATCH, EPS, P = 20261214, 4, 4000, 0.1, 0.25
N_SAMP = N_BATCH * BATCH
NS = (50, 100, 200, 400, 800)
rng = np.random.default_rng(SEED)
rho = 1 - 2 * P
r = math.sqrt(rho)
DC = (1 - r) ** 2 / (2 * (1 + rho))
h = lambda q: -q * math.log(q) - (1 - q) * math.log(1 - q)
V = P * (1 - P) * math.log((1 - P) / P) ** 2
QINV = NormalDist().inv_cdf(1 - EPS)


def Amat(y, d):
    z = 1 - 2 * d
    return np.array([[(1 + rho + 2 * y * r / z) / 4, (1 - rho) / 4],
                     [(1 - rho) / 4, (1 + rho - 2 * y * r / z) / 4]])


def sample_x(N, n):
    x = np.empty((N, n), int)
    x[:, 0] = rng.choice([1, -1], N)
    flips = rng.random((N, n - 1)) < P
    for i in range(1, n):
        x[:, i] = np.where(flips[:, i - 1], -x[:, i - 1], x[:, i - 1])
    return x


def log_joint_shells(x, d):
    """log Pr(X = x, K = j), j = 0..n, for each sampled x (rows)."""
    N, n = x.shape
    Ap, Am = Amat(1, d), Amat(-1, d)
    al = np.zeros((N, 2, n + 1))
    al[:, :, 0] = 0.5
    logZ = np.zeros(N)
    for i in range(n):
        xp = (x[:, i] == 1)[:, None, None]
        M_same = np.where(xp, Ap[None], Am[None])
        M_err = np.where(xp, Am[None], Ap[None])
        new = (1 - d) * np.einsum('nhj,nhk->nkj', al, M_same)
        new[:, :, 1:] += d * np.einsum('nhj,nhk->nkj', al[:, :, :-1], M_err)
        s = new.sum(axis=(1, 2))
        al = new / s[:, None, None]
        logZ += np.log(s)
    with np.errstate(divide='ignore'):
        return np.log(al.sum(axis=1)) + logZ[:, None]


print(f"p = {P}, eps = {EPS}, D_c = {DC:.6f}, V = {V:.6f}, samples = {N_SAMP} ({N_BATCH} batches), seed = {SEED}")
print(f"{'D':>8} {'n':>5} {'0.5 ln n':>9} {'resid':>8} {'batch min':>10} {'batch max':>10}")


def lnM_rc(lQB):
    lo, hi = 0.0, 5000.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        fail = np.exp(-np.exp(np.minimum(mid + lQB, 700))).mean()
        lo, hi = (mid, hi) if fail > EPS else (lo, mid)
    return 0.5 * (lo + hi)


for D in (0.02, DC):
    d = D
    for n in NS:
        k = int(math.floor(n * D))
        j = np.arange(n + 1)
        lw = (n - j) * math.log(1 - d) + j * math.log(d)
        parts = []
        for _ in range(N_BATCH):
            x = sample_x(BATCH, n)
            lj = log_joint_shells(x, d)
            terms = lj[:, :k + 1] - lw[None, :k + 1]          # log Q(S_j(x))
            mx = terms.max(axis=1)
            parts.append(mx + np.log(np.exp(terms - mx[:, None]).sum(axis=1)))
        lwk = (n - k) * math.log(1 - D) + k * math.log(D)
        centre = n * h(P) + lwk + math.sqrt(n * V) * QINV + 0.5 * math.log(n)
        resid = lnM_rc(np.concatenate(parts)) - centre
        rb = [lnM_rc(q) - centre for q in parts]
        print(f"{D:8.4f} {n:5d} {0.5 * math.log(n):9.3f} {resid:8.3f} {min(rb):10.3f} {max(rb):10.3f}")
