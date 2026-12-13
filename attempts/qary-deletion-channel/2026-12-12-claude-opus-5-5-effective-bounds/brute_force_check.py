# Exact (truncated) evaluation, for fixed short input words, of the two
# per-input inequalities behind the converse of
# attempts/qary-deletion-channel/2026-12-12-codex-scheduled.md, Claim 2:
#   (9)  H(Y | N, x) >= sum_a e^{-x_a} / (2 x_a) E S_a
#   (12) E[-ln Q_K(Y) | x] - H(Y | x) <= sum_a x_a Phi_a,
#        Phi_a = ln(x_a/s) - 1 + A u(x_a)/x_a + max(0, D - e^{-x_a}/(2 x_a)) r(x_a),
#        A = B + ln Z, D = -ln w + ln Z, Z = e^s - 1, B = ln q.
# Channel: each of the n input cells is copied Pois(lam) times (x_a = lam * #cells of a).
# Counts per cell are truncated at M; the omitted mass is printed and is < 1e-7.
# This is a sanity check of the inequalities on small cases, not a proof.
from itertools import product, groupby
from math import exp, log, factorial, expm1
from collections import defaultdict


def r(x):
    return 1 - (-expm1(-x)) / x


def check(word, lam, q, s, w, M=9):
    n = len(word)
    pois = [exp(-lam) * lam ** c / factorial(c) for c in range(M + 1)]
    PY = defaultdict(float)
    total = 0.0
    for cs in product(range(M + 1), repeat=n):
        p = 1.0
        for c in cs:
            p *= pois[c]
        y = "".join(ch * c for ch, c in zip(word, cs))
        PY[y] += p
        total += p
    letters = sorted(set(word))
    x = {a: lam * word.count(a) for a in letters}
    B = log(q)
    Z = expm1(s)
    A, D = B + log(Z), -log(w) + log(Z)
    HY = -sum(p * log(p) for p in PY.values() if p > 0)
    PN = defaultdict(float)
    ES = defaultdict(float)
    EnegQ = 0.0
    for y, p in PY.items():
        PN[tuple(y.count(a) for a in letters)] += p
        runs = [(a, len(list(g))) for a, g in groupby(y)]
        seen = set()
        lq = 0.0
        for a, j in runs:
            lq += -B if a not in seen else log(w)
            lq += j * log(s) - log(factorial(j)) - log(Z)
            seen.add(a)
        EnegQ += p * (-lq)
        for a in letters:
            ra = sum(1 for b, _ in runs if b == a)
            ES[a] += p * max(ra - 1, 0)
    HN = -sum(p * log(p) for p in PN.values() if p > 0)
    HYgN = HY - HN
    rhs9 = sum(exp(-x[a]) / (2 * x[a]) * ES[a] for a in letters)
    lhs12 = EnegQ - HY
    rhs12 = sum(x[a] * (log(x[a] / s) - 1 + A * (-expm1(-x[a])) / x[a]
                        + max(0.0, D - exp(-x[a]) / (2 * x[a])) * r(x[a])) for a in letters)
    ok9 = HYgN >= rhs9 - 1e-6
    ok12 = lhs12 <= rhs12 + 1e-6
    print(f"{word:8s} lam={lam:<4} missing={1-total:.1e} H(Y|N)={HYgN:.4f} >= {rhs9:.4f} [{ok9}]  "
          f"E[-lnQ]-H(Y)={lhs12:.4f} <= {rhs12:.4f} [{ok12}]")
    return ok9 and ok12


if __name__ == "__main__":
    allok = True
    for word in ["abab", "abcabc", "aabbaa", "abacad", "abcdab", "aaaaaa"]:
        for lam in [0.3, 1.0, 2.0]:
            M = 9 if lam <= 1 else 13
            if lam > 1 and len(word) > 5:
                M = 11
            allok &= check(word, lam, q=16, s=0.5, w=0.1, M=M)
    print("all inequalities hold:", allok)
