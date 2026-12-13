"""Choose the ramification set S in the Duursma-Mak tower criterion for the Ma-Xing-Xing field k.

Data (verified by places.py / conductors.py):  g(k) = 334, t = a_1(k) = 192, and
a_6 = 2, a_7 = 1, a_8 = 16, a_9 = 0, a_10 = 96, a_11 = 0, a_12 = 240, a_13 = 448, a_14 = 912.

Criterion (Duursma-Mak, Compositio 149 (2013), Thm 1.1, p = 2, all nu_p = 2;
identical to Ma-Xing-Xing Thm 1.1 for nu_p = 2):  with N = sum_{p in S} f_p,
     (1 + N - t)^2 - 2 sum f_p (f_p + 1) - 4 N  >= 0        (DM, non-strict)
we use the strict version  (N + 1 - t)^2 > 2 sum (f_p^2 + 3 f_p)  to be safe.
Bound (DM Thm 1.1 + average-conductor estimate; = MXX Cor 5.5 for nu = 2):
     A(2) >= t / (g - 1 + sum_{p in S} f_p (1 - 2^{-f_p})).
"""
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 40
G, T = 334, 192
SUPPLY = {6: 2, 7: 1, 8: 16, 10: 96, 12: 240, 13: 448, 14: 912}


def cost(f):
    return Fraction(f) * (1 - Fraction(1, 2 ** f))


def burden(f):
    return 2 * (f * f + 3 * f)


def feasible(counts, strict=True):
    N = sum(f * c for f, c in counts.items())
    B = sum(burden(f) * c for f, c in counts.items())
    D = N + 1 - T
    if D < 1:
        return False
    return D * D > B if strict else D * D >= B


def bound(counts):
    den = G - 1 + sum(cost(f) * c for f, c in counts.items())
    return Fraction(T) / den


def search(strict=True, nmax=700):
    """Exact bounded-knapsack DP: state N -> Pareto front {B: max bonus}, bonus = sum f 2^-f,
    so cost = N - bonus.  Returns the configuration maximising the bound."""
    items = []
    for f, s in sorted(SUPPLY.items()):
        items += [f] * min(s, nmax // f)
    # front[N] = dict B -> (bonus, counts tuple)
    front = {0: {0: (Fraction(0), ())}}
    for f in items:
        new = {}
        for N, fr in front.items():
            for B, (bo, cs) in fr.items():
                for (N2, B2, bo2, cs2) in ((N, B, bo, cs), (N + f, B + burden(f), bo + f * Fraction(1, 2 ** f), cs + (f,))):
                    if N2 > nmax:
                        continue
                    d = new.setdefault(N2, {})
                    if B2 not in d or d[B2][0] < bo2:
                        d[B2] = (bo2, cs2)
        # prune dominated: keep for each N the entries with strictly increasing bonus as B increases
        front = {}
        for N, d in new.items():
            keep, bestbo = {}, None
            for B in sorted(d):
                if bestbo is None or d[B][0] > bestbo:
                    keep[B] = d[B]; bestbo = d[B][0]
            front[N] = keep
    best = None
    for N, fr in front.items():
        D = N + 1 - T
        if D < 1:
            continue
        for B, (bo, cs) in fr.items():
            if (D * D > B) if strict else (D * D >= B):
                b = Fraction(T) / (G - 1 + N - bo)
                if best is None or b > best[0]:
                    c = {}
                    for f in cs:
                        c[f] = c.get(f, 0) + 1
                    best = (b, c)
    return best


if __name__ == "__main__":
    mxx = {6: 2, 8: 16, 10: 12, 12: 1}
    print("MXX choice feasible:", feasible(mxx), " bound =",
          Decimal(bound(mxx).numerator) / Decimal(bound(mxx).denominator))
    b, c = search(strict=True)
    print("best (strict):", c, " bound =", b, "=", Decimal(b.numerator) / Decimal(b.denominator))
    N = sum(f * x for f, x in c.items()); B = sum(burden(f) * x for f, x in c.items())
    print("   N =", N, " D =", N + 1 - T, " D^2 =", (N + 1 - T) ** 2, " 2*sum(f^2+3f) =", B)
