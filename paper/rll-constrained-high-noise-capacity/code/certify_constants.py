"""Certified (ball/interval arithmetic) evaluation of every numerical constant
printed in the paper "Capacity of the No-Consecutive-Ones Constrained Erasure
and Binary Symmetric Channels at High Noise".

Dependencies: python-flint (arb ball arithmetic, tested with 0.9.0) and the
standard library (fractions).  All rates are in nats.

Every assertion below is a rigorous statement: an arb comparison `x < y`
returns True only if it holds for every point of both balls, so a passing
assertion certifies the printed inequality.  Exact rational arithmetic is used
where the quantity is rational (BSC constants).

Notation (as in the paper):
  D(u) = ((1+u)/2) ln(1+u) + ((1-u)/2) ln(1-u)      (= ln2 - h((1-u)/2))
  F = D (BEC),  F(u) = u^2/2 (BSC)
  J   = int_0^1 F(u) du            (BEC: ln2 - 1/2,       BSC: 1/6)
  J_s = int_0^1 F(u)/u du          (BEC: ln2 - pi^2/24,   BSC: 1/4)
  c_* = (3/2) (J/2)^(2/3)          unrestricted high-noise constant (Thm 1)
  c_s = (3/2) (J_s/2)^(2/3)        short-memory constant (Thm 3)
  J_N = int_0^2 F(f_N(x)) dx, f_N(x) = 1-x+x/(2N+1) on [0,1], (2-x)^2/(2N+1) on [1,2]
  construction constant  kappa_N(lam) = A_N^2/(2 lam^2) + lam J_N,  A_N = (N+7)/(2N+1)
"""
from fractions import Fraction as Q
from flint import arb, ctx

ctx.prec = 256
LN2 = arb.const_log2()
PI = arb.pi()
ONE = arb(1)


def phi_bec(u):
    """Antiderivative of D with phi(0)=0 (valid for 0 <= u < 1); phi(1) = ln2 - 1/2."""
    u = arb(u)
    a = (1 + u) ** 2 * (1 + u).log() / 2 - (1 + u) ** 2 / 4
    b = (1 - u) ** 2 * (1 - u).log() / 2 - (1 - u) ** 2 / 4
    return (a - b) / 2


def D(u):
    u = arb(u)
    return (1 + u) * (1 + u).log() / 2 + (1 - u) * (1 - u).log() / 2


def J_N_bec(N):
    """J_N for the BEC, rigorously enclosed.
    Part 1: int_0^1 D(1 - c x) dx = (phi(1) - phi(delta)) / c, c = 1 - delta.
    Part 2: int_0^1 D(delta y^2) dy = sum_{n>=1} delta^(2n) / ((4n+1) 2n (2n-1)),
            truncated after n_max terms with the tail bounded by
            delta^(2 n_max + 2) / (1 - delta^2) (each later term < delta^(2n))."""
    delta = ONE / (2 * N + 1)
    c = 1 - delta
    part1 = ((LN2 - ONE / 2) - phi_bec(delta)) / c
    n_max = 60
    s = arb(0)
    for n in range(1, n_max + 1):
        s += delta ** (2 * n) / ((4 * n + 1) * (2 * n) * (2 * n - 1))
    tail = delta ** (2 * n_max + 2) / (1 - delta ** 2)
    part2 = s + arb(0, tail.upper())  # add [-tail, +tail] (one-sided would also do)
    return part1 + part2


def J_N_bsc(N):
    """Exact rational J_N for the BSC (F(u) = u^2/2)."""
    delta = Q(1, 2 * N + 1)
    c = 1 - delta
    part1 = Q(1, 2) * (1 - c + c * c / 3)          # (1/2) int_0^1 (1 - c x)^2 dx
    part2 = Q(1, 2) * delta ** 2 / 5               # (1/2) int_0^1 (delta y^2)^2 dy
    return part1 + part2


def main():
    print("ball arithmetic precision:", ctx.prec, "bits")
    # ---------------------------------------------------------------- (a)
    J = {"BEC": LN2 - ONE / 2, "BSC": ONE / 6}
    Js = {"BEC": LN2 - PI ** 2 / 24, "BSC": ONE / 4}
    # series cross-check of J_s(BEC) = sum 1/((2n)^2 (2n-1)), tail < 1/(4 n_max)^2 ... rigorous:
    n_max = 20000
    s = arb(0)
    for n in range(1, n_max + 1):
        s += ONE / ((2 * n) ** 2 * (2 * n - 1))
    tail_hi = ONE / (8 * n_max ** 2)  # sum_{n>n_max} 1/(8 n^3 - 4n^2) <= sum 1/(4 n^3) <= 1/(8 n_max^2)
    assert (Js["BEC"] - s) >= 0 and (Js["BEC"] - s) < tail_hi
    # J(BEC) via the antiderivative
    assert (phi_bec(arb(0))).contains(0)
    print("(a) J(BEC) = ln2-1/2 =", J["BEC"].str(12), "; J_s(BEC) = ln2-pi^2/24 =", Js["BEC"].str(12),
          "(series check passed)")
    # ---------------------------------------------------------------- (b)
    two_thirds = arb(2) / 3
    out = {}
    for ch in ("BEC", "BSC"):
        a_star = (J[ch] / 2) ** (ONE / 3)
        a_s = (Js[ch] / 2) ** (ONE / 3)
        c_star = arb(3) / 2 * a_star ** 2
        c_s = arb(3) / 2 * a_s ** 2
        out[ch] = (a_star, a_s, c_star, c_s)
        print("(b) %s: a_* = %s, 1/(2a_*) = %s, c_* = %s" % (ch, a_star.str(10), (1 / (2 * a_star)).str(10),
                                                          c_star.str(12)))
        print("        a_s = %s, c_s = %s, c_s/c_* = %s" % (a_s.str(10), c_s.str(12), (c_s / c_star).str(10)))
    a_b, as_b, c_b, cs_b = out["BEC"]
    a_q, as_q, c_q, cs_q = out["BSC"]
    # printed digits (truncations) and printed rounded values
    assert arb("0.315740") < c_b < arb("0.315741")
    assert arb("0.286178") < c_q < arb("0.286179")
    assert arb("0.406270") < cs_b < arb("0.406271")
    assert cs_q.contains(arb(3) / 8) and (cs_q - arb(3) / 8).abs_upper() < arb("1e-60")
    assert arb("0.45879") < a_b < arb("0.45880")
    assert arb("0.43679") < a_q < arb("0.43680")
    assert arb("0.52042") < as_b < arb("0.52043")
    assert as_q.contains(ONE / 2) and (as_q - ONE / 2).abs_upper() < arb("1e-60")
    assert arb("1.0898") < 1 / (2 * a_b) < arb("1.0899")
    assert arb("1.1447") < 1 / (2 * a_q) < arb("1.1448")
    assert arb("1.2867") < cs_b / c_b < arb("1.2868")
    assert arb("1.3103") < cs_q / c_q < arb("1.3104")
    assert c_b > cs_b * 0 and cs_b > c_b and cs_q > c_q
    # differences and auxiliary constants printed in the text
    assert arb("0.090530") < cs_b - c_b < arb("0.090531")
    assert arb("0.088821") < cs_q - c_q < arb("0.088822")
    assert arb("0.070") < 2 * J["BEC"] - c_b < arb("0.071")
    assert arb("0.047") < 2 * J["BSC"] - c_q < arb("0.048")
    lam_b, lam_q = 1 / (2 * a_b), 1 / (2 * a_q)
    K1_b = arb(247) / (12 * lam_b) + 2 * lam_b ** 2
    K1_q = arb(247) / (12 * lam_q) + 2 * lam_q ** 2
    assert arb("21.26") < K1_b < arb("21.27") and arb("20.60") < K1_q < arb("20.61")
    assert K1_b < 22 and K1_q < 22
    assert arb("0.4555") < c_b / LN2 < arb("0.4556") and arb("0.4128") < c_q / LN2 < arb("0.4129")
    print("    c_s-c_*: %s (BEC), %s (BSC); 2J-c_*: %s, %s; K_1: %s, %s; c_*/ln2: %s, %s" % (
        (cs_b - c_b).str(8), (cs_q - c_q).str(8), (2 * J["BEC"] - c_b).str(5), (2 * J["BSC"] - c_q).str(5),
        K1_b.str(6), K1_q.str(6), (c_b / LN2).str(6), (c_q / LN2).str(6)))
    print("PASS (b): printed digits of a_*, 1/(2a_*), c_*, a_s, c_s and ratios certified")
    # ---------------------------------------------------------------- (c)
    N = 32
    A = Q(N + 7, 2 * N + 1)
    assert A == Q(3, 5)
    kb = arb(A.numerator) ** 2 / arb(A.denominator) ** 2 / 2 + J_N_bec(N)
    kq = A * A / 2 + J_N_bsc(N)
    print("(c) N=32, lam=1: kappa(BEC) =", kb.str(12), "; kappa(BSC) =", float(kq), "=", kq)
    assert kb < arb("0.3762") and kb > arb("0.3761")
    assert kq < Q(3493, 10000) and kq > Q(3492, 10000)
    assert kb < arb("0.390") and kq < Q(363, 1000)
    assert kb < cs_b and arb(kq.numerator) / kq.denominator < cs_q
    print("PASS (c): kappa_32(1) < 0.3762 (BEC) and < 0.3493 (BSC), both below c_s")
    # ---------------------------------------------------------------- (d)
    for N in (1, 2, 3, 4, 8, 16, 32, 64, 128, 1024):
        db = J_N_bec(N) - J["BEC"]
        dq = J_N_bsc(N) - Q(1, 6)
        assert db > 0 and db < ONE / (2 * N + 1)
        assert dq > 0 and dq < Q(1, 2 * N + 1)
    # the analytic constants used in the proof of Lemma (J_N - J < 1/(2N+1))
    assert LN2 * 0 + arb(3).log() / 4 + ONE / 8 < ONE / 2
    assert arb(3).log() / 4 + ONE / 8 + ONE / 3 < 1
    print("PASS (d): 0 < J_N - J < 1/(2N+1) for N in {1,2,3,4,8,16,32,64,128,1024};"
          " (ln 3)/4 + 1/8 < 1/2")
    # ---------------------------------------------------------------- (e)
    fb = LN2 / 2
    c3 = (LN2 ** 2 + LN2) / 4
    assert arb("0.34657") < fb < arb("0.34658")
    assert arb("0.2934") < c3 < arb("0.2935")
    print("(e) feedback: ln2/2 =", fb.str(10), "; cubic remainder constant ((ln2)^2+ln2)/4 =", c3.str(6))
    # sanity: SPK formula in nats, C_fb(t) = max_{0<=p<=1/2} t h(p)/(1+tp); check the two-sided
    # bound (ln2/2) t^2 - c3 t^3 <= C_0 - C_fb <= (ln2/2) t^2 on a grid of p (necessary condition only)
    for t in (arb("0.1"), arb("0.01"), arb("0.001")):
        best = arb(0)
        for i in range(0, 2001):
            p = arb(i) / 4000
            hp = arb(0) if i == 0 else -(p * p.log() + (1 - p) * (1 - p).log())
            val = t * hp / (1 + t * p)
            best = best.max(val)
        gap = t * LN2 - best
        assert gap <= fb * t ** 2 + arb("1e-40")
        assert gap >= fb * t ** 2 - c3 * t ** 3
    print("PASS (e): grid consistency of the feedback-gap bounds at t in {0.1,0.01,0.001}")
    print("ALL CERTIFIED CHECKS PASSED")


if __name__ == "__main__":
    main()
