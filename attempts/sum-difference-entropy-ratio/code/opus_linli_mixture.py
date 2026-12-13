"""Entropic version of the Lin-Li / Bloom sum-difference construction.

X = (U, 0) with prob 1-lam, (V, T) with prob lam, on G x H, where U is uniform on G,
V uniform on B (subset of G), T uniform on a Sidon set S in H.  Checks
  Delta_pm(X) = lam(1-lam)(log|G| - H(V) + H(T)) + lam^2 (Delta_pm(V) + Delta_pm(T)) + err,
  -h(lam) <= err <= 2 h(lam),
and reports the base ratios of the building blocks.  Natural logs.
"""
import itertools, math
import numpy as np


def ent(p):
    p = p[p > 1e-18]
    return float(-np.sum(p * np.log(p)))


def conv2(p, q, sign):
    # cyclic convolution on Z_m x Z_n of p and (+/-) q
    if sign < 0:
        q = np.roll(np.roll(q[::-1, ::-1], 1, axis=0), 1, axis=1)
    return np.real(np.fft.ifft2(np.fft.fft2(p) * np.fft.fft2(q)))


def deltas(p):
    h = ent(p)
    return ent(conv2(p, p, 1)) - h, ent(conv2(p, p, -1)) - h


def group_ratio(B, m):
    p = np.zeros((m, 1)); p[list(B), 0] = 1 / len(B)
    a, b = deltas(p)
    return a, b, a / b


def binent(x):
    return -x * math.log(x) - (1 - x) * math.log(1 - x)


def tensor(p1, p2):
    return np.kron(p1, p2)


if __name__ == '__main__':
    for B, m in [((0, 1, 2, 4, 5, 9), 12), ((0, 1, 3), 7), ((0, 1, 2), 7)]:
        a, b, r = group_ratio(B, m)
        print(f"B={B} in Z_{m}: D+={a:.6f} D-={b:.6f} ratio D+/D-={r:.6f}")
    # concrete check on G x H = Z_12 x Z_101
    m, n = 12, 101
    S = [1, 2, 4, 8, 13, 21, 31, 45]  # greedy Sidon set mod 101
    sums = [(a + b) % n for a, b in itertools.combinations_with_replacement(S, 2)]
    difs = [(a - b) % n for a, b in itertools.permutations(S, 2)]
    assert len(set(sums)) == len(sums) and len(set(difs)) == len(difs) and 0 not in difs
    Bp = (0, 1, 2, 4, 5, 9)
    for lam in [0.3, 0.6, 0.9, 0.99]:
        pU = np.zeros((m, n)); pU[:, 0] = 1 / m
        pW = np.zeros((m, n))
        for b_ in Bp:
            for s in S:
                pW[b_, s] = 1 / (len(Bp) * len(S))
        p = (1 - lam) * pU + lam * pW
        dp, dm = deltas(p)
        pV = np.zeros((m, 1)); pV[list(Bp), 0] = 1 / len(Bp)
        pT = np.zeros((1, n)); pT[0, S] = 1 / len(S)
        vp, vm = deltas(pV); tp, tm = deltas(pT)
        C = math.log(m) - ent(pV) + ent(pT)
        mp = lam * (1 - lam) * C + lam ** 2 * (vp + tp)
        mm = lam * (1 - lam) * C + lam ** 2 * (vm + tm)
        hl = binent(lam)
        ok = (-hl - 1e-12 <= dp - mp <= 2 * hl + 1e-12) and (-hl - 1e-12 <= dm - mm <= 2 * hl + 1e-12)
        print(f"lam={lam}: D+={dp:.5f} (main {mp:.5f}) D-={dm:.5f} (main {mm:.5f}) ratio={dp/dm:.5f} "
              f"W-ratio={(vp+tp)/(vm+tm):.5f} bounds_ok={ok}")
