#!/usr/bin/env python3
"""Independent Pass-2 referee certification of every printed constant.

Written from the statements in main.tex only (certify_constants.py was not
read or reused).  Uses python-flint arb balls at 256 bits and exact rationals.
Every check is a rigorous ball comparison: "truncated digits" 0.ddd... means
the true value lies in [0.ddd, 0.ddd + 10^-k); a printed upper bound U means
value < U; a printed lower bound means value > bound.

Independent routes (different from the paper's appendix):
  * J and J_s are re-derived from their power series with rigorous tails,
    not only from the closed forms.
  * The BEC renewal constant J_32 is computed without the antiderivative
    Phi_D: int_delta^1 D = (ln2 - 1/2) - sum_n delta^(2n+1)/((2n+1)2n(2n-1)).
  * The BSC renewal constant is recomputed in exact rationals.
  * Lemma 10's range claim v in [qL/4, 3qL/4] is checked exhaustively in
    integer arithmetic for 1 <= N <= 60 and every admissible L up to 4000.
"""
from fractions import Fraction as Fr
from flint import arb, ctx

ctx.prec = 256
ok_all = True


def check(name, cond):
    global ok_all
    print(("PASS " if cond else "FAIL ") + name)
    ok_all &= bool(cond)


def trunc_ok(x, s):
    """x (arb ball) has truncated decimal expansion s (e.g. '0.315740')."""
    k = len(s.split(".")[1])
    lo = arb(s)
    hi = lo + arb(10) ** (-k)
    return bool(x > lo) and bool(x < hi)


ln2 = arb(2).log()
pi = arb.pi()

# ---- J and J_s from series (independent of the closed forms) ----------------
# int_0^1 D = sum_{n>=1} 1/((2n+1)2n(2n-1)), tail <= 1/(12 N^2)
# int_0^1 D/u = sum_{n>=1} 1/((2n)^2 (2n-1)),  tail <= 1/(12 N^2)
N = 20000
sJ = arb(0)
sJs = arb(0)
for n in range(1, N + 1):
    sJ += arb(1) / ((2 * n + 1) * (2 * n) * (2 * n - 1))
    sJs += arb(1) / ((2 * n) ** 2 * (2 * n - 1))
tail = arb(1) / (12 * N * N)
sJ = sJ + arb(0, tail)
sJs = sJs + arb(0, tail)
J_bec = ln2 - arb(1) / 2
Js_bec = ln2 - pi ** 2 / 24
check("series J (BEC) overlaps ln2-1/2", sJ.overlaps(J_bec))
check("series Js (BEC) overlaps ln2-pi^2/24", sJs.overlaps(Js_bec))

J = {"BEC": J_bec, "BSC": arb(1) / 6}
Js = {"BEC": Js_bec, "BSC": arb(1) / 4}

printed = {
    "BEC": dict(a="0.458795", c="0.315740", lam="1.089809", cs="0.406270",
                ratio="1.286723", diff="0.090530", twoJ="0.070", as_="0.520429",
                lam4="1.0898", K1="21.26"),
    "BSC": dict(a="0.436790", c="0.286178", lam="1.144714", cs=None,
                ratio="1.310370", diff="0.088821", twoJ="0.047", as_=None,
                lam4="1.1447", K1="20.60"),
}
third = arb(1) / 3
for ch in ("BEC", "BSC"):
    p = printed[ch]
    a = (J[ch] / 2) ** third
    c = arb(3) / 2 * a * a
    lam = 1 / (2 * a)
    as_ = (Js[ch] / 2) ** third
    cs = arb(3) / 2 * as_ * as_
    # minimizer sanity: g'(a)=a - J/(2a^2)=0
    check(f"{ch} g'(a_*)=0", abs(a - J[ch] / (2 * a * a)) < arb(10) ** -60)
    check(f"{ch} kappa(lambda_*) = c_*",
          abs(1 / (8 * lam * lam) + lam * J[ch] - c) < arb(10) ** -60)
    check(f"{ch} a_* = {p['a']}...", trunc_ok(a, p["a"]))
    check(f"{ch} c_* = {p['c']}...", trunc_ok(c, p["c"]))
    check(f"{ch} lambda_* = {p['lam']}...", trunc_ok(lam, p["lam"]))
    check(f"{ch} lambda_* = {p['lam4']}...", trunc_ok(lam, p["lam4"]))
    if p["cs"]:
        check(f"{ch} c_s = {p['cs']}...", trunc_ok(cs, p["cs"]))
        check(f"{ch} a_s = {p['as_']}...", trunc_ok(as_, p["as_"]))
    else:
        check(f"{ch} c_s = 3/8 exactly", abs(cs - arb(3) / 8) < arb(10) ** -60)
        check(f"{ch} a_s = 1/2 exactly", abs(as_ - arb(1) / 2) < arb(10) ** -60)
    check(f"{ch} c_s/c_* = {p['ratio']}...", trunc_ok(cs / c, p["ratio"]))
    check(f"{ch} c_s - c_* = {p['diff']}...", trunc_ok(cs - c, p["diff"]))
    check(f"{ch} 2J - c_* = {p['twoJ']}...", trunc_ok(2 * J[ch] - c, p["twoJ"]))
    check(f"{ch} 4c_*+5 <= 7", 4 * c + 5 < 7)
    K1 = arb(247) / (12 * lam) + 2 * lam * lam
    check(f"{ch} K_1 = {p['K1']}...", trunc_ok(K1, p["K1"]))
    check(f"{ch} K_1 < 22", K1 < 22)
    pct = cs / c - 1
    print(f"   {ch}: c_*/ln2 = {(c/ln2).str(8)}, short-memory penalty {(100*pct).str(5)} %,"
          f" 1/(2a_*) = {lam.str(6)}")

# approximate values printed with "approx"
check("c_*/ln2 BEC ~ 0.45552 (rounded)",
      abs(arb(3) / 2 * (J_bec / 2) ** (2 * third) / ln2 - arb("0.45552")) < arb("0.000005"))
check("c_*/ln2 BSC ~ 0.41287 (rounded)",
      abs(arb(3) / 2 * (arb(1) / 12) ** (2 * third) / ln2 - arb("0.41287")) < arb("0.000005"))
phi = (1 + arb(5).sqrt()) / 2
check("ln phi ~ 0.48121", abs(phi.log() - arb("0.48121")) < arb("0.000005"))
check("log2 phi ~ 0.69424", abs(phi.log() / ln2 - arb("0.69424")) < arb("0.000005"))

# ---- Corollary 1 cubic constant ---------------------------------------------
cub = (ln2 * ln2 + ln2) / 4
check("((ln2)^2+ln2)/4 = 0.2934000486... (truncated)", trunc_ok(cub, "0.2934000486"))
check("((ln2)^2+ln2)/4 < 0.2935", cub < arb("0.2935"))
check("((ln2)^2+ln2)/4 > 0.2934 (so 0.2934 would be false)", cub > arb("0.2934"))

# ---- Lemma 8 analytic constant ----------------------------------------------
check("ln3/4 + 1/8 < 1/2", arb(3).log() / 4 + arb(1) / 8 < arb(1) / 2)


# ---- renewal constants -------------------------------------------------------
def JN_bec(Nc):
    d = arb(1) / (2 * Nc + 1)
    c = 1 - d
    # int_0^d D(u) du = sum delta^(2n+1)/((2n+1)2n(2n-1)), geometric tail
    s0 = arb(0)
    s1 = arb(0)
    for n in range(1, 80):
        s0 += d ** (2 * n + 1) / ((2 * n + 1) * (2 * n) * (2 * n - 1))
        s1 += d ** (2 * n) / ((4 * n + 1) * (2 * n) * (2 * n - 1))
    tl = d ** 161 / (1 - d * d)
    s0 += arb(0, tl)
    s1 += arb(0, tl)
    return (J_bec - s0) / c + s1


def JN_bsc(Nc):
    d = Fr(1, 2 * Nc + 1)
    c = 1 - d
    return Fr(1, 2) * (1 - c + c * c / 3) + d * d / 10


A32 = Fr(32 + 7, 2 * 32 + 1)
check("A_32 = 3/5", A32 == Fr(3, 5))
k_bsc = A32 ** 2 / 2 + JN_bsc(32)
print("   BSC kappa_32(1) =", k_bsc, float(k_bsc))
check("BSC kappa_32(1) = 44273/126750", k_bsc == Fr(44273, 126750))
check("BSC kappa_32(1) < 0.3493", k_bsc < Fr(3493, 10000))
check("BSC kappa_32(1) < c_s = 3/8", k_bsc < Fr(3, 8))
k_bec = arb(9) / 50 + JN_bec(32)
print("   BEC kappa_32(1) =", k_bec.str(15))
check("BEC kappa_32(1) in [0.376188158, 0.376188159]",
      bool(k_bec > arb("0.376188158")) and bool(k_bec < arb("0.376188159")))
check("BEC kappa_32(1) < 0.3762", k_bec < arb("0.3762"))
for Nc in (1, 2, 3, 5, 10, 32, 100, 1000):
    dd = arb(1) / (2 * Nc + 1)
    e1 = JN_bec(Nc) - J_bec
    e2 = arb(JN_bsc(Nc).numerator) / JN_bsc(Nc).denominator - arb(1) / 6
    check(f"Lemma 8: 0 < J_N - J < 1/(2N+1), N={Nc}",
          bool(e1 > 0) and bool(e1 < dd) and bool(e2 > 0) and bool(e2 < dd))

# ---- Lemma 10: range of v ----------------------------------------------------
bad = 0
cnt = 0
for Nc in range(1, 61):
    q = 2 * Nc + 4
    for L in range(max(20, 8 * q), 4001):
        M = (Nc + 1) * L + 8
        h = L // 2
        T = q * (Nc * L + 8) + (q * L) // 2 + (M + h + 1) // 2
        base = T - q * (Nc * L + 8)
        vmax = base - 0 - 1          # a = 0, r = 1
        vmin = base - h - M          # a = floor(L/2), r = M
        cnt += 1
        if not (4 * vmin >= q * L and 4 * vmax <= 3 * q * L):
            bad += 1
        # T <= q(M+L)
        if T > q * (M + L):
            bad += 1
        # restricted U range inside [0, L] and count >= L/(8q)
        w = L // (8 * q)
        if 2 * w * 8 * q < L:
            bad += 1
check(f"Lemma 10 integer range checks ({cnt} (N,L) pairs)", bad == 0)

print("ALL PASS" if ok_all else "SOME CHECK FAILED")
