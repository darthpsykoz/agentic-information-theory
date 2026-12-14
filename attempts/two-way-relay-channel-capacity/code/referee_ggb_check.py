"""Referee check of Claim 8 of 2026-12-13-claude-opus-5-5-immse-probes.md
(Ghasemi-Goojani--Behroozi, arXiv:1408.4100v1, Theorem 2 with regions (9)-(10)).

Region (9), SNR = S, 0 <= alpha <= 1:
    R1 <= A(alpha) = 1/2 log2( S / ((alpha-1)^2 S + alpha^2) )
    R2 <= B(alpha) = 1/2 log2( alpha^2 S / ((alpha-1)^2 S + alpha^2) )
(10) is the mirror image, and (12) is cl conv of the union.  Rates are nonnegative, so
R1(alpha) is nonempty iff B(alpha) >= 0 (A >= B always since alpha <= 1).

The largest symmetric rate in a swap-symmetric convex hull is
    max over nonempty R1(alpha) of (A+B)/2.
The attempt's value 1/2 log2((S + a*(1+S))/2), a* = sqrt(S/(1+S)), is the unconstrained
maximum of (A+B)/2; it is an UPPER bound, attained only if B(a*) >= 0.  This script
computes both (dense grid + local refinement, floats; this is a sanity check, the
"does not beat 1/2 log2(1/2+S)" conclusion follows from the closed-form upper bound).
"""
import math


def AB(S, al):
    den = (al - 1) ** 2 * S + al ** 2
    return 0.5 * math.log2(S / den), 0.5 * math.log2(al ** 2 * S / den)


def best_feasible(S, N=200000):
    best = (-1.0, None)
    for k in range(N + 1):
        al = k / N
        if al == 0:
            continue
        A, B = AB(S, al)
        if B >= 0 and (A + B) / 2 > best[0]:
            best = ((A + B) / 2, al)
    return best


for S in [0.5, 1, 1.5, 2, 3, 10, 100]:
    a_star = math.sqrt(S / (1 + S))
    ub = 0.5 * math.log2((S + a_star * (1 + S)) / 2)
    A, B = AB(S, a_star)
    feas, al = best_feasible(S)
    lat = 0.5 * math.log2(0.5 + S)
    df = 0.25 * math.log2(1 + 2 * S)
    print("S=%-6g upper(A+B)/2=%.6f  B(a*)=%+.4f  true max over nonempty regions=%s  lattice=%.6f  DF=%.6f"
          % (S, ub, B, ("%.6f (alpha=%.4f)" % (feas, al)) if al else "none (all regions empty)", lat, df))
