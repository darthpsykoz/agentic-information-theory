"""Referee-2 side checks for 2026-12-13-codex-scheduled.md (written from scratch).

K1  Reveal identity of Claim 2, exact (Fractions) on random small configurations:
    E[1/L_T] = Pr_I(output compatible with a chosen neighbour) / (K p^{ns}).
K2  Reveal derivative of Claim 2 (mpmath, 40 digits): d/du E ln(K/L_u)
    = E sum_{j in I \\ Y_u} -b_j ln b_j, on the same configurations.
K3  Integration of the piecewise tangent ODE gives F(1) >= A s^2/(1-w) - B(w-s)
    with the closed-form A, B of the target (numerical integration vs closed form).
K4  Exponent identity behind the truncated Krawtchouk estimate:
    2ln(1+r) - 2 tau ln r - h(tau) + v[2 ln((1-r)/(1+r)) - ln z] = (T/2) v + ln2 - h(v),
    r = sqrt(tau/(1-tau)), tau = 1/2 - sqrt(v(1-v)); and T q/2 + S = a.
K5  Supporting line used for E_sp(R_cr) = a - R_cr (floating point grid):
    max_Q E_0(rho, Q) <= a + (rho - 1) t for rho in [0, 60].
K1, K2 and K4 are exact / high-precision; K3 and K5 are floating-point evidence.
"""
import itertools
import random
from fractions import Fraction as Fr
import mpmath as mp
import numpy as np

mp.mp.dps = 40
rng = random.Random(20261214)


def random_config(n, w, s, K):
    I = frozenset(range(w))
    out = list(range(w, n))
    nbrs = set()
    while len(nbrs) < K:
        drop = rng.sample(sorted(I), s)
        add = rng.sample(out, s)
        nbrs.add(frozenset((I - set(drop)) | set(add)))
    return I, sorted(nbrs, key=sorted)


def subsets(S):
    S = sorted(S)
    for k in range(len(S) + 1):
        for c in itertools.combinations(S, k):
            yield frozenset(c)


def K1_K2():
    worst_deriv = mp.mpf(0)
    cases = 0
    for trial in range(40):
        n = rng.randint(7, 11)
        w = rng.randint(3, n // 2 + 1)
        s = rng.randint(1, min(w, n - w) - 0)
        from math import comb
        maxK = comb(w, s) * comb(n - w, s)
        K = rng.randint(2, min(maxK, 12)) if maxK >= 2 else 1
        if K < 2:
            continue
        I, nbrs = random_config(n, w, s, K)
        p = Fr(rng.randint(1, 9), 10)
        # exact identity at time T (reveal probability 1-p)
        lhs = Fr(0)
        for J in nbrs:
            core = I & J
            for Y in subsets(core):
                pr = (1 - p) ** len(Y) * p ** (len(core) - len(Y)) / K
                L = sum(1 for J2 in nbrs if Y <= J2)
                lhs += pr / L
        comp = Fr(0)
        for Y in subsets(I):
            if any(Y <= J for J in nbrs):
                comp += (1 - p) ** len(Y) * p ** (w - len(Y))
        rhs = comp / (K * p ** s)
        assert lhs == rhs, (trial, lhs, rhs)

        # derivative identity at a random time u
        def f(u):
            pi = 1 - mp.e ** (-u)
            tot = mp.mpf(0)
            for J in nbrs:
                core = I & J
                for Y in subsets(core):
                    pr = pi ** len(Y) * (1 - pi) ** (len(core) - len(Y)) / K
                    L = sum(1 for J2 in nbrs if Y <= J2)
                    tot += pr * mp.log(mp.mpf(K) / L)
            return tot

        def g(u):
            pi = 1 - mp.e ** (-u)
            tot = mp.mpf(0)
            for J in nbrs:
                core = I & J
                for Y in subsets(core):
                    pr = pi ** len(Y) * (1 - pi) ** (len(core) - len(Y)) / K
                    lst = [J2 for J2 in nbrs if Y <= J2]
                    L = len(lst)
                    for j in I - Y:
                        b = mp.mpf(sum(1 for J2 in lst if j in J2)) / L
                        if b > 0:
                            tot += pr * (-b * mp.log(b))
            return tot
        u = mp.mpf(rng.uniform(0.05, 2.0))
        d = mp.diff(f, u)
        worst_deriv = max(worst_deriv, abs(d - g(u)))
        cases += 1
    print(f"K1: E[1/L_T] identity exact (Fractions) in {cases} random configurations")
    print(f"K2: reveal derivative identity, max |d/du E ln(K/L) - E sum -b ln b| = {mp.nstr(worst_deriv, 3)} over {cases} configs")


def K3():
    worst = 0.0
    for trial in range(200):
        N = rng.randint(1, 6)
        lams = [rng.uniform(1.0, 2.2) for _ in range(N)]
        T = rng.uniform(0.2, 1.2)
        w = rng.uniform(0.3, 0.6)
        s = rng.uniform(0.05, 0.25)
        sig = s * s / (1 - w)
        lam = lambda x: lams[min(int(x * N), N - 1)]
        # integrate F' = lam (sig - F) - (lam-1-ln lam)(w-s) e^{-T x}, F(0)=0 (the comparison ODE)
        M = 20000
        F = 0.0
        for k in range(M):
            x = (k + 0.5) / M
            l = lam(x)
            F += (l * (sig - F) - (l - 1 - np.log(l)) * (w - s) * np.exp(-T * x)) / M
        A = 1 - np.exp(-sum(lams) / N)
        B = 0.0
        for k, l in enumerate(lams):
            x0, x1 = k / N, (k + 1) / N
            tail = sum(lams[k + 1:]) / N
            B += (l - 1 - np.log(l)) * np.exp(-tail - l * x1) * (np.exp((l - T) * x1) - np.exp((l - T) * x0)) / (l - T)
        G = A * sig - B * (w - s)
        worst = max(worst, abs(F - G))
    print(f"K3: closed-form A,B vs Euler solution of the tangent ODE, max |diff| = {worst:.2e} (200 random cases)")


def K4():
    worst = mp.mpf(0)
    worst2 = mp.mpf(0)
    for z in [mp.mpf(x) for x in ('0.3', '0.5', '0.6772', '0.678', '0.7', '0.9')]:
        q = z / (1 + z)
        T = -2 * mp.log(z)
        hq = -q * mp.log(q) - (1 - q) * mp.log(1 - q)
        a = mp.log(2) - mp.log(1 + z)
        S = mp.log(2) - hq
        worst2 = max(worst2, abs(T * q / 2 + S - a))
        for v in [q, q + mp.mpf('0.01'), q + mp.mpf('0.05')]:
            if v >= mp.mpf(1) / 2:      # the estimate is stated for q <= v < 1/2 only
                continue
            tau = mp.mpf(1) / 2 - mp.sqrt(v * (1 - v))
            r = mp.sqrt(tau / (1 - tau))
            ht = -tau * mp.log(tau) - (1 - tau) * mp.log(1 - tau)
            hv = -v * mp.log(v) - (1 - v) * mp.log(1 - v)
            lhs = 2 * mp.log(1 + r) - 2 * tau * mp.log(r) - ht + v * (2 * mp.log((1 - r) / (1 + r)) - mp.log(z))
            rhs = T / 2 * v + mp.log(2) - hv
            worst = max(worst, abs(lhs - rhs))
            # circle-radius condition of the estimate: ratio v/((1-v) z) >= 1 iff v >= q
            assert v / ((1 - v) * z) >= 1 - mp.mpf(10) ** -30
    print(f"K4: Krawtchouk exponent identity max error {mp.nstr(worst, 3)}; T q/2 + S = a max error {mp.nstr(worst2, 3)}")


def K5():
    worst = -1e9
    Qs = np.linspace(1e-6, 1 - 1e-6, 4001)
    for z in np.linspace(0.60, 0.995, 80):
        p = z * z
        q = z / (1 + z)
        hq = -q * np.log(q) - (1 - q) * np.log(1 - q)
        a = np.log(2) - np.log(1 + z)
        t = np.log(2) - (1 + z) * hq / 2
        for rho in np.concatenate([np.linspace(0, 3, 301), np.linspace(3, 60, 115)]):
            s = 1 / (1 + rho)
            E0 = -np.log(((1 - Qs) + Qs * p ** s) ** (1 + rho) + Qs ** (1 + rho) * (1 - p))
            worst = max(worst, float(np.max(E0) - (a + (rho - 1) * t)))
    print(f"K5: max over z in [0.60,0.995], rho in [0,60], Q of E0 - [a+(rho-1)t] = {worst:.2e} (should be <= ~0)")


if __name__ == "__main__":
    K1_K2()
    K3()
    K4()
    K5()
