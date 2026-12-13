"""Optimize the explicit strict-converse inequality of
attempts/two-way-relay-channel-capacity/2026-12-12-codex-new-r1-a.md (Claim 1),
in its original form ("orig") and with the tightened constants of
2026-12-12-claude-opus-5-5-audit-and-bounds.md, Claim 2 ("tight").

Everything is in nats.  For a deficit x >= 0 and parameters 0 < d <= 4S,
integer m >= 1, the converse says  LHS(x,d,m) <= RHS(x,d)  must hold.  If it
FAILS at some x*, it fails for every x <= x* (LHS decreasing, RHS increasing
in x), so C_sym(S) <= (C(S) - x*)/ln 2 bits.

Arithmetic: Python decimal at 80 significant digits; ln, sqrt, exp are
correctly rounded by the decimal spec, so the accumulated rounding error is
< 1e-70, far below every reported violation margin (printed).
Usage: python3 converse_constants.py
"""
from decimal import Decimal as D, getcontext

getcontext().prec = 80
ONE, TWO = D(1), D(2)
LN2 = TWO.ln()


def C(t):  # (1/2) ln(1+t)
    return (ONE + t).ln() / 2


def F(eta):  # noise-replacement cost
    return 2 * eta + (2 * eta * (4 * eta + 2 * LN2)).sqrt()


def sides(S, x, d, m, variant):
    b = ONE + S
    c = C(S)
    v = ONE + d * b
    if variant == "orig":
        kap = (2 * b * S * x).sqrt()
        G = 2 * (c - x) - C(2 * S + 2 * kap)
        u = (ONE - d) ** 2 + d / b * (ONE + (ONE + d) ** 2 * S)
        power = S * d * d / (2 * v)
    else:  # tightened constants (Claim 2 of the audit file)
        p = b * (ONE - (-2 * x).exp())
        kap = (S * p).sqrt()  # |E<X_A,X_B>|/n <= kap
        G = 2 * (c - x) - C(2 * S + 2 * kap)
        u = (ONE - d) ** 2 + d / b * (ONE + (ONE + d * d) * S + 2 * d * kap)
        power = d * d * (S + kap) / (4 * v)
    lhs = (G - b / (m * d)) / (2 * m)
    rhs = x + ((ONE + d) * u).ln() / 2 + power + 2 * F(2 * x)
    return lhs, rhs


def violated(S, x, variant):
    """Search (d, m) on a log grid; return best (margin, d, m), margin = lhs - rhs."""
    best = None
    b = ONE + S
    G0 = 2 * C(S) - C(2 * S)
    for k in range(0, 480):
        d = D(10) ** (D(-6) + D(k) / D(80))  # d from 1e-6 up to 4S
        if d > 4 * S:
            break
        m0 = int(2 * b / (G0 * d)) + 1  # near-optimal m
        for m in sorted({max(1, m0 // 2), max(1, m0 - 1), m0, m0 + 1, 2 * m0}):
            l, r = sides(S, x, d, D(m), variant)
            if best is None or l - r > best[0]:
                best = (l - r, d, m)
    return best


def largest_x(S, variant):
    lo, hi = D(0), D("1e-2")
    for _ in range(200):  # geometric bisection
        mid = (lo * hi).sqrt() if lo > 0 else hi / D(10) ** 3
        if violated(S, mid, variant)[0] > 0:
            lo = mid
        else:
            hi = mid
        if lo > 0 and hi / lo < D("1.001"):
            break
    return lo


if __name__ == "__main__":
    l, r = sides(D(1), D("1e-16"), D(1) / D(2000), D(80000), "orig")
    print("codex example S=1, x=1e-16, d=1/2000, m=80000: lhs=%.6e rhs=%.6e" % (l, r))
    for S in ("0.5", "1", "3", "10", "100"):
        S = D(S)
        for variant in ("orig", "tight"):
            xs = largest_x(S, variant)
            marg, d, m = violated(S, xs, variant)
            bits = (C(S) - xs) / LN2
            print("S=%-5s %-5s x*=%.4e nats (d=%.4e, m=%d, margin=%.2e) "
                  "C_sym <= cut - %.4e bits"
                  % (S, variant, xs, d, m, marg, C(S) / LN2 - bits))
