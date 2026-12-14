"""Referee check (2026-12-14, claude-opus-5-5): high-noise constants for the
(1,inf)-RLL BEC/BSC attempts, recomputed independently with mpmath
(50 significant digits, adaptive tanh-sinh quadrature) and, where a printed
bound is claimed, with exact rationals.

Checks
 (a) J = int_0^1 F,  J_s = int_0^1 F(u)/u du  (BEC: D(u)=ln2-h((1-u)/2); BSC: u^2/2)
     against the closed forms ln2-1/2, 1/6, ln2-pi^2/24, 1/4 and the series
     sum 1/((2n)^2(2n-1)).
 (b) the leading constants 3/2 (J/2)^{2/3} (unrestricted, 2026-12-12-codex-new-r1-b)
     and 3/2 (J_s/2)^{2/3} (memory o(s), 2026-12-13-codex-scheduled), and ratios.
 (c) the explicit-construction constant A_N^2/(2 lam^2) + lam J_N of
     2026-12-13-codex-scheduled-bec Claim 1, the N=32, lam=1 numbers of its
     Claim 2, and the bound 0 <= J_N - J < 1/(2N+1).
 (d) SHARPENING: for a memory budget m ~ b s, the best constant achievable by
     that construction family, min over N>=1, lam>0 with (N+1) lam <= b; the
     smallest b at which it beats the o(s)-memory constant.
 (e) feedback comparison: C0 - C_FB = (ln2/2) t^2 + O(t^3) from the
     Sabag-Permuter-Kashyap formula, so C_FB - C ~ (3/2) a*^2 t^{5/3}.
"""
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 50
LN2 = mp.log(2)


def h(p):
    if p <= 0 or p >= 1:
        return mp.mpf(0)
    return -p * mp.log(p) - (1 - p) * mp.log(1 - p)


def D(u):
    return LN2 - h((1 - u) / 2)


F = {"BEC": D, "BSC": lambda u: u * u / 2}


def J_N(ch, N):
    f = F[ch]
    g1 = lambda x: f(1 - x + x / (2 * N + 1))
    g2 = lambda x: f((2 - x) ** 2 / (2 * N + 1))
    return mp.quad(g1, [0, 1]) + mp.quad(g2, [1, 2])


def main():
    out = {}
    for ch in ("BEC", "BSC"):
        J = mp.quad(F[ch], [0, 1])
        Js = mp.quad(lambda u: F[ch](u) / u, [0, 1])
        out[ch] = (J, Js)
    assert abs(out["BEC"][0] - (LN2 - mp.mpf(1) / 2)) < mp.mpf(10) ** -40
    assert abs(out["BSC"][0] - mp.mpf(1) / 6) < mp.mpf(10) ** -40
    assert abs(out["BEC"][1] - (LN2 - mp.pi ** 2 / 24)) < mp.mpf(10) ** -40
    assert abs(out["BSC"][1] - mp.mpf(1) / 4) < mp.mpf(10) ** -40
    ser = mp.nsum(lambda n: 1 / ((2 * n) ** 2 * (2 * n - 1)), [1, mp.inf])
    assert abs(ser - (LN2 - mp.pi ** 2 / 24)) < mp.mpf(10) ** -40
    print("PASS (a): J and J_s closed forms (BEC ln2-1/2, ln2-pi^2/24; BSC 1/6, 1/4)")
    const = {}
    for ch in ("BEC", "BSC"):
        J, Js = out[ch]
        cu = mp.mpf(3) / 2 * (J / 2) ** (mp.mpf(2) / 3)
        cs = mp.mpf(3) / 2 * (Js / 2) ** (mp.mpf(2) / 3)
        const[ch] = (cu, cs)
        print("(b) %s: unrestricted const %s, o(s)-memory const %s, ratio %s"
              % (ch, mp.nstr(cu, 12), mp.nstr(cs, 12), mp.nstr(cs / cu, 8)))
    # (c) N = 32, lam = 1
    for ch, claimed in (("BEC", Fraction(390, 1000)), ("BSC", Fraction(363, 1000))):
        N = 32
        A = mp.mpf(N + 7) / (2 * N + 1)
        val = A ** 2 / 2 + J_N(ch, N)
        assert val < mp.mpf(claimed.numerator) / claimed.denominator
        print("(c) %s N=32 lam=1 construction constant = %s (claimed < %s);"
              " o(s) const %s" % (ch, mp.nstr(val, 10), float(claimed),
                                   mp.nstr(const[ch][1], 10)))
        for N in (1, 2, 4, 8, 32, 128, 1024):
            d = J_N(ch, N) - out[ch][0]
            assert 0 <= d < mp.mpf(1) / (2 * N + 1)
    print("PASS (c): 0 <= J_N - J < 1/(2N+1) at N in {1,2,4,8,32,128,1024}")
    # (d) best constant of the construction under memory budget b
    print("(d) best construction constant under memory budget m ~ b*s")
    for ch in ("BEC", "BSC"):
        cu, cs = const[ch]
        Jc = {}

        def best(b):
            bestv = None
            for N in range(1, 400):
                if N not in Jc:
                    Jc[N] = J_N(ch, N)
                A = mp.mpf(N + 7) / (2 * N + 1)
                lam_free = (A ** 2 / Jc[N]) ** (mp.mpf(1) / 3)
                lam = min(lam_free, mp.mpf(b) / (N + 1))
                v = A ** 2 / (2 * lam ** 2) + lam * Jc[N]
                if bestv is None or v < bestv[0]:
                    bestv = (v, N, lam)
                if mp.mpf(b) / (N + 1) < mp.mpf("0.05"):
                    break
            return bestv
        lo, hi = mp.mpf(1), mp.mpf(60)
        for _ in range(60):
            mid = (lo + hi) / 2
            if best(mid)[0] < cs:
                hi = mid
            else:
                lo = mid
        print("  %s: construction first beats the o(s) constant at b ~ %s" %
              (ch, mp.nstr(hi, 6)))
        for b in (10, 20, 34, 68, 136, 272, 544):
            v, N, lam = best(b)
            print("  %s b=%4d: best %s (N=%d, lam=%s); excess over "
                  "unrestricted %s, b*excess %s" % (
                      ch, b, mp.nstr(v, 8), N, mp.nstr(lam, 5),
                      mp.nstr(v - cu, 5), mp.nstr(b * (v - cu), 5)))
    # (e) feedback capacity near e = 1 (nats): C_FB = max_{p<=1/2} h(p)/(p+1/t)
    for t in (mp.mpf("1e-2"), mp.mpf("1e-3"), mp.mpf("1e-4")):
        cfb = mp.findroot(lambda p: mp.diff(lambda q: h(q) / (q + 1 / t), p),
                          mp.mpf("0.49"))
        cfb = min(cfb, mp.mpf(1) / 2)
        val = h(cfb) / (cfb + 1 / t)
        val = max(val, h(mp.mpf(1) / 2) / (mp.mpf(1) / 2 + 1 / t))
        gap = t * LN2 - val
        print("(e) t=%s: (C0 - C_FB)/t^2 = %s  (ln2/2 = %s)" %
              (mp.nstr(t, 3), mp.nstr(gap / t ** 2, 10), mp.nstr(LN2 / 2, 10)))


if __name__ == "__main__":
    main()
