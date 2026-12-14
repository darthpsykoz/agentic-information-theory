#!/usr/bin/env python3
"""Referee checks of the one-cap computations inside Claim 1 of
attempts/fbl-fourth-order-term/2026-12-14-codex-scheduled.md.

Checks (numerical, mpmath 30 digits; sanity checks of the limit computations, not proofs):
 (A) identity (2):  int_R lam e^{-lam u} Q((c a^2/2 - u)/(a sqrt(1-c^2))) du = 1,
     lam = c/(1-c^2), for several (c, a);
 (B) finite-n ratio E p(U) / v_n(c) -> 1, where
       p(y) = Pr{ x.G >= n (b_n - x.y)/a },  x.G ~ N(0, 1-(x.y)^2),
       b_n = c sqrt(1 + a^2 (n - n^{3/4})/n^2);
 (C) the tail limit (1):  n v_n(c + d/n)/f_n(c) -> e^{-lam d}/lam;
 (D) the step-size constants: k_a = -ln(1-2q_a)/q_a, q_a = Q(c a/8), tends to 2, and the
     resulting finite-a bound (1 - t e^{-lam c a^2/4}) exp(-k_a t/(1 - t e^{-lam c a^2/4}))
     increases to e^{-2t} as a grows (so the limit order a -> infinity after n is harmless).
"""
import mpmath as mp

mp.mp.dps = 30


def Q(x):
    return mp.ncdf(-x)


def check_A():
    for c in [mp.mpf("0.2"), mp.mpf("0.5"), mp.sqrt(mp.mpf(1) / 2), mp.mpf("0.9")]:
        lam = c / (1 - c * c)
        for a in [mp.mpf("0.5"), mp.mpf(2), mp.mpf(6)]:
            sig = a * mp.sqrt(1 - c * c)
            f = lambda u: lam * mp.exp(-lam * u) * Q((c * a * a / 2 - u) / sig)
            val = mp.quad(f, [-mp.inf, -20 * sig, 0, c * a * a / 2, 20 / lam + 20 * sig, mp.inf])
            print(f"(A) c={mp.nstr(c,4)} a={mp.nstr(a,3)}: integral = {mp.nstr(val, 20)}")
            assert abs(val - 1) < mp.mpf(10) ** -15


def cos_density(s, n):
    logc = mp.loggamma(mp.mpf(n) / 2) - mp.loggamma(mp.mpf(n - 1) / 2) - mp.log(mp.pi) / 2
    return mp.exp(logc + (mp.mpf(n - 3) / 2) * mp.log(1 - s * s))


def v(s, n):  # Pr(U.x >= s), s > 0
    return mp.betainc(mp.mpf(n - 1) / 2, mp.mpf(1) / 2, 0, 1 - s * s, regularized=True) / 2


def check_B():
    for c in [mp.mpf("0.5"), mp.mpf("0.8")]:
        lam = c / (1 - c * c)
        for a in [mp.mpf(1), mp.mpf(4)]:
            out = []
            for n in [10**3, 10**4, 10**5, 10**6, 10**8]:
                bn = c * mp.sqrt(1 + a * a * (n - mp.mpf(n) ** mp.mpf("0.75")) / n**2)

                def integrand(u):
                    s = c + u / n
                    if s <= -1 or s >= 1:
                        return mp.mpf(0)
                    return cos_density(s, n) * Q(n * (bn - s) / (a * mp.sqrt(1 - s * s))) / n

                sig = a
                lo_u, hi_u = -60 * sig, 200 / lam + 60 * sig  # integrand is negligible outside
                pts = [lo_u + (hi_u - lo_u) * i / 300 for i in range(301)]  # fine panels
                Ep = mp.quad(integrand, pts)
                # the n^{3/4} truncation shifts n(b_n - c) by -(c a^2/2) n^{-1/4}, so the
                # finite-n prediction is exp(lam c a^2 n^{-1/4} / 2) -> 1 (slow, n^{-1/4})
                pred = mp.exp(lam * c * a * a * mp.mpf(n) ** mp.mpf("-0.25") / 2)
                out.append((n, Ep / v(c, n), Ep / v(c, n) / pred))
            print(f"(B) c={mp.nstr(c,3)} a={mp.nstr(a,3)}: " +
                  "  ".join(f"n={n}: ratio {mp.nstr(r, 8)} (/pred {mp.nstr(q, 8)})" for n, r, q in out))
            assert abs(out[-1][2] - 1) < 1e-3 and abs(out[-1][1] - 1) < abs(out[0][1] - 1)


def check_C():
    c = mp.mpf("0.6")
    lam = c / (1 - c * c)
    for d in [0, 1, 3]:
        rs = [n * v(c + mp.mpf(d) / n, n) / cos_density(c, n) for n in [10**3, 10**5, 10**7]]
        tgt = mp.exp(-lam * d) / lam
        print(f"(C) d={d}: ratios {[mp.nstr(r, 10) for r in rs]}  target {mp.nstr(tgt, 10)}")
        assert abs(rs[-1] / tgt - 1) < 1e-5


def check_D():
    c = mp.sqrt(mp.mpf(1) / 2)  # P = 1
    lam = c / (1 - c * c)
    for t in [mp.mpf("0.9"), mp.mpf(1), mp.mpf(2)]:
        vals = []
        for a in [10, 20, 40, 80, 160]:
            q = Q(c * a / 8)
            k = -mp.log1p(-2 * q) / q
            pe = 1 - t * mp.exp(-lam * c * a * a / 4)
            vals.append((a, k, pe * mp.exp(-k * t / pe) if pe > 0 else mp.mpf(0)))
        print(f"(D) t={mp.nstr(t,3)} e^-2t={mp.nstr(mp.exp(-2*t),10)}: " +
              "  ".join(f"a={a}: k={mp.nstr(k,8)} bound={mp.nstr(b,10)}" for a, k, b in vals))
        assert vals[-1][2] <= mp.exp(-2 * t) and mp.exp(-2 * t) - vals[-1][2] < 1e-6


if __name__ == "__main__":
    check_A()
    check_B()
    check_C()
    check_D()
    print("all referee cap-lemma checks passed")
