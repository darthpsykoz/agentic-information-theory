#!/usr/bin/env python3
"""Referee numerical check of Claim 5 (binary Wyner-type sqrt(2) bound) of the
2026-12-13 gemini-4-neon attempt.  Uses mpmath at 40 digits (needs mpmath):
    .venv/bin/python attempts/binary-multiple-descriptions-excess-rate/code/referee_claim5_grid.py

What it does (floating point at 40 digits; this is evidence, not a proof):
  (i)  builds the explicit auxiliary Z from the joint law of (A,B) with equal
       marginals a and covariance c >= 0, checks A indep B given Z and that Z
       reproduces the law, and checks the three g-identities of Claim 5(a);
  (ii) evaluates  ratio = I(A,B;Z)/sqrt(2 I(A;B))  (nats) on a log-spaced grid
       a in [1e-6, 1/2], r = sqrt(rho) in [1e-5, 1] and reports the max;
  (iii) checks Lemmas I1, I2, I3 on grids;
  (iv) checks the Claim 5(b) boundary function on tau in (0,1].
"""
from mpmath import mp, mpf, log, sqrt

mp.dps = 40


def g(t):
    t = mpf(t)
    if t == -1:
        return mpf(1)
    return (1 + t) * log(1 + t) - t


def H(ps):
    return -sum(p * log(p) for p in ps if p > 0)


def joint(a, r):
    c = r * r * a * (1 - a)
    p11 = a * a + c
    p10 = p01 = a * (1 - a) - c
    p00 = (1 - a) ** 2 + c
    return p00, p01, p10, p11


def mi_ab(a, r):
    P = joint(a, r)
    return 2 * H([a, 1 - a]) - H(P)


def z_construction(a, r):
    sodd = a / (1 - a)
    lam = 1 / (1 + sodd)
    a0, a1 = a * (1 - r), a * (1 + r / sodd)
    return lam, a0, a1


def mi_abz(a, r):
    lam, a0, a1 = z_construction(a, r)
    # I(AB;Z) = H(AB) - H(AB|Z), with A,B iid Bern(a_z) given Z=z
    P = joint(a, r)
    HABZ = lam * 2 * H([a0, 1 - a0]) + (1 - lam) * 2 * H([a1, 1 - a1])
    # consistency: mixture reproduces the law
    mix11 = lam * a0 * a0 + (1 - lam) * a1 * a1
    mix1 = lam * a0 + (1 - lam) * a1
    assert abs(mix11 - P[3]) < mpf(10) ** -35 and abs(mix1 - a) < mpf(10) ** -35
    return H(P) - HABZ


def check_identities(a, r):
    sodd = a / (1 - a)
    w1, w2, w3 = 2 * sodd / (1 + sodd) ** 2, 1 / (1 + sodd) ** 2, sodd ** 2 / (1 + sodd) ** 2
    Iab = w1 * g(-r * r) + w2 * g(sodd * r * r) + w3 * g(r * r / sodd)
    Iaz = w1 * g(-r) + w2 * g(sodd * r) + w3 * g(r / sodd)
    assert abs(Iab - mi_ab(a, r)) < mpf(10) ** -30
    assert abs((2 * Iaz - Iab) - mi_abz(a, r)) < mpf(10) ** -30


def main():
    # (i)+(ii)
    worst = mpf(0)
    worst_at = None
    N_a, N_r = 60, 60
    for i in range(N_a + 1):
        a = mpf(10) ** (-6 + 6 * mpf(i) / N_a) * mpf(0.5) if i < N_a else mpf(0.5)
        a = min(a, mpf(0.5))
        for j in range(N_r + 1):
            r = mpf(10) ** (-5 + 5 * mpf(j) / N_r)
            if r > 1:
                r = mpf(1)
            if r == 1 and a < mpf(0.5):
                pass
            check_identities(a, r) if r < 1 else None
            Iab = mi_ab(a, r)
            Iabz = mi_abz(a, r)
            ratio = Iabz / sqrt(2 * Iab)
            if ratio > worst:
                worst, worst_at = ratio, (a, r)
    print(f"[5a] max I(AB;Z)/sqrt(2 I(A;B)) over {(N_a+1)*(N_r+1)} grid points = {mp.nstr(worst, 15)} "
          f"at a={mp.nstr(worst_at[0], 6)}, r={mp.nstr(worst_at[1], 6)}")
    assert worst <= 1

    # (iii) lemmas
    def d1(r):
        return 2 * g(-r) - g(-r * r) - sqrt(2 * g(-r * r))

    def phi(u, r):
        return (2 * g(u * r) - g(u * r * r) - u * sqrt(2 * g(u * r * r))) / u

    m1 = m2 = m3 = mpf(-10)
    for j in range(1, 201):
        r = mpf(j) / 200
        m1 = max(m1, (d1(r) - r ** 3 / 3) / r ** 3)
        for i in range(1, 101):
            sodd = mpf(i) / 100
            m2 = max(m2, (phi(sodd, r) + sodd ** 2 * r ** 3 / 3) / r ** 3)
            u = 1 / sodd
            m3 = max(m3, (phi(u, r) + (2 - u ** -2) * r ** 3 / 3) / r ** 3)
    print(f"[5a] Lemma slacks (max of (lhs-rhs)/r^3, must be <= 0): I1 {mp.nstr(m1, 8)}, "
          f"I2 {mp.nstr(m2, 8)}, I3 {mp.nstr(m3, 8)}")
    assert m1 <= 0 and m2 <= 0 and m3 <= 0

    # (iv) boundary function
    worstb = mpf(0)
    for j in range(1, 2001):
        tau = mpf(j) / 2000
        val = (g(sqrt(tau)) + g(-sqrt(tau))) / sqrt(g(-tau))
        worstb = max(worstb, val / sqrt(2))
    print(f"[5b] max over tau of [g(sqrt t)+g(-sqrt t)]/sqrt(g(-t)) / sqrt2 = {mp.nstr(worstb, 12)}")
    assert worstb <= 1
    print("CLAIM 5 NUMERICAL CHECKS PASSED")


if __name__ == "__main__":
    main()
