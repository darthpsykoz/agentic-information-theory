"""Certified constants for the strict-suboptimality theorem (ball arithmetic, python-flint/arb).

For p in a list of rational insertion probabilities this script prints
  * Kbar(p): a certified UPPER bound for K(p) = sum_{m>=1} (a(p) - a_m(p)),
      Kbar(p) = sum_{m>=1} min{ h(p), hbar(u_m) },
      u_m = 2 exp(-d p q / 16) + 2^(1 - d p q / 4),  d = floor(m/4),
    where hbar(u) = h(min(u, 1/2)) (binary entropy in bits).  This is the bound of
    Theorem 1(a) of the paper; a - a_m <= a <= h(p) gives the min with h(p).
    Terms m = 1..4(D+1)-1 are summed in ball arithmetic; the tail d > D is bounded
    by the closed-form geometric bound of Appendix A (h(u) <= u log2(e/u),
    u_d <= 4 r^d with r = exp(-pq/16)).
  * delta'(p) = p^2 q^4 / (144 ln 2)   (lower bound printed, rounded down),
  * N(p): the least multiple of 3 with N delta' >= 2 Kbar + 1 (computed from the
    upper endpoint of (2 Kbar + 1)/delta', so N delta' >= 2 K + 1 is certified),
  * a certified lower bound on log2 of the gap  ln2 / (4 N (2^N - 1)).
Every printed upper bound is the upper endpoint of an arb ball rounded UP, every
printed lower bound is a lower endpoint rounded DOWN.

Run:  python3 constants_certified.py
"""
from fractions import Fraction
import math

from flint import arb, ctx, fmpq

ctx.prec = 200
LN2 = arb.const_log2()
HALF = arb(fmpq(1, 2))


def A(fr):
    return arb(fmpq(fr.numerator, fr.denominator))


def h(u):
    """binary entropy in bits of an arb ball contained in (0,1)."""
    return -(u * u.log() + (1 - u) * (1 - u).log()) / LN2


def _frac(x):
    """exact rational value of an exact arb (an endpoint)."""
    m, e = x.man_exp()
    return Fraction(int(m)) * (Fraction(2) ** int(e))


def up(x, digits):
    """decimal rational >= upper endpoint of the ball x (rounded UP)."""
    v = _frac(x.upper())
    scale = 10 ** digits
    return Fraction(math.ceil(v * scale), scale)


def down(x, digits):
    """decimal rational <= lower endpoint of the ball x (rounded DOWN)."""
    v = _frac(x.lower())
    scale = 10 ** digits
    return Fraction(math.floor(v * scale), scale)


def fmt(fr, digits):
    neg = fr < 0
    fr = abs(fr)
    ip = fr.numerator // fr.denominator
    fp = fr - ip
    s = str(ip)
    if digits:
        s += "." + str(int(fp * 10 ** digits)).rjust(digits, "0")
    return ("-" if neg else "") + s


def Kbar(p, D):
    q = 1 - p
    pq = A(p * q)
    hp = h(A(p))
    total = arb(0)
    for d in range(0, D + 1):
        u = 2 * (-(d * pq) / 16).exp() + arb(2) ** (1 - d * pq / 4)
        uu = u.upper()  # exact endpoint, hbar is nondecreasing
        if uu >= HALF:
            t = arb(1)
        else:
            t = h(arb(uu))
        # min{h(p), t}: take the smaller certified upper endpoint
        tu = t.upper()
        hpu = hp.upper()
        term = arb(tu) if tu < hpu else arb(hpu)
        mult = 3 if d == 0 else 4      # d = floor(m/4): m in {1,2,3} or {4d,...,4d+3}
        total += mult * term
    # tail d > D: u_d <= 4 r^d, r = exp(-pq/16); requires 4 r^(D+1) <= 1/2
    r = (-pq / 16).exp()
    assert (4 * r ** (D + 1)) < HALF
    # h(4 r^d) <= 4 r^d log2(e/(4 r^d)) = 4 r^d [log2(e/4) + d (pq/16) log2 e]
    Acoef = (arb.const_e() / 4).log() / LN2
    Bcoef = (pq / 16) / LN2
    s0 = r ** (D + 1) / (1 - r)
    s1 = r ** (D + 1) * ((D + 1) - D * r) / (1 - r) ** 2
    tail = 4 * 4 * (Acoef * s0 + Bcoef * s1)
    return total + tail, tail


def least_N(K, delta):
    """least multiple of 3 for which N*delta >= 2K+1 is CERTIFIED by arb."""
    need = (2 * K + 1) / delta
    N = 3 * (int(_frac(need.lower())) // 3)
    while not (N * delta >= 2 * K + 1):
        N += 3
    return N


def main():
    print("  p      Kbar(p) <=   tail <=     delta'(p) >=        N(p)    log2(gap) >=")
    for p in (Fraction(1, 10), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(9, 10)):
        q = 1 - p
        D = int(64 * 60 / float(p * q)) + 100     # r^D <= e^{-240}
        K, tail = Kbar(p, D)
        delta = A(p * p * q ** 4) / (144 * LN2)
        N = least_N(K, delta)
        assert N % 3 == 0 and N * delta >= 2 * K + 1
        # log2 gap = log2(ln2/(4N)) - log2(2^N - 1) > log2(ln2/(4N)) - N
        lg = (LN2 / (4 * N)).log() / LN2 - N
        print(f"{str(p):>5s}  {fmt(up(K, 2), 2):>11s}  {float(tail.upper()):8.1e}  "
              f"{fmt(down(delta, 10), 10):>16s}  {N:>12d}  {fmt(down(lg, 0), 0):>14s}")
        print(f"        (midpoints: Kbar {float(K.mid()):.6f}, delta' {float(delta.mid()):.8e}, "
              f"(2Kbar+1)/delta' {float(((2*K+1)/delta).mid()):.6f}, log2 gap {float(lg.mid()):.4f})")


if __name__ == "__main__":
    main()
