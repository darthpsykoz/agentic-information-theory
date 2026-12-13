"""Conductor exponents of H(w_h)/H at the ramified places P3 and P7, for all 31 nonzero h in V,
and the genus of k via the conductor-discriminant formula.  Same model as places.py."""
from collections import Counter
from itertools import product
from gf2 import Field, LS, const
from places import (P_SER, polyval_int, polyval_ser, C_POLY, B_POLY, A1_POLY, A0_POLY,
                    basis_eval_ser)


def reduce_pole(F, f):
    """Return (pole order after AS reduction, reduced series); 0 means unramified."""
    while f.c and f.v < 0:
        e = f.v
        if e % 2:
            return -e, f
        a = f.c[0]
        al = F.sqrt(a)
        corr = LS(F, e, [a] + [0] * (len(f.c) + 2)) + \
            LS(F, e // 2, [al] + [0] * (len(f.c) + 2 - e // 2 + e))
        f = f + corr
    return 0, f


def local_basis_P3():
    """At P3 = (x^3+x+1, y+x^2): H/F_2(x) ramifies; s = y - y0 is a uniformizer
    (dF/dx = c'(x) y + b'(x) = (x^2+1) y + 1 is nonzero there); x is a power series in s."""
    F = Field(3)
    x0 = next(a for a in range(8) if polyval_int(F, C_POLY, a) == 0)
    y0 = F.sqrt(polyval_int(F, B_POLY, x0))
    assert y0 == F.mul(x0, x0)
    S = LS(F, 1, [1] + [0] * (P_SER - 1))
    Y = const(F, y0, P_SER) + S
    X = const(F, x0, P_SER)
    one = const(F, 1, P_SER)
    for _ in range(P_SER + 2):
        Fv = Y * Y + polyval_ser(F, C_POLY, X) * Y + polyval_ser(F, B_POLY, X)
        dF = (X * X + one) * Y + one
        X = X + Fv * dF.inv()
    return F, X, Y


def local_basis_P7():
    """At P7 = (x^7+x^3+1, y+x^5+x^2): H/F_2(x) unramified, uniformizer t = x - x0."""
    F = Field(7)
    x0 = next(a for a in range(128) if polyval_int(F, [1, 0, 0, 1, 0, 0, 0, 1], a) == 0)
    y0 = polyval_int(F, [0, 0, 1, 0, 0, 1], x0)
    assert F.mul(y0, y0) ^ F.mul(polyval_int(F, C_POLY, x0), y0) ^ polyval_int(F, B_POLY, x0) == 0
    X = LS(F, 0, [x0, 1] + [0] * (P_SER - 2))
    Cs, Bs = polyval_ser(F, C_POLY, X), polyval_ser(F, B_POLY, X)
    Y = const(F, y0, P_SER)
    iC = Cs.inv()
    for _ in range(P_SER):
        Y = Y + (Y * Y + Cs * Y + Bs) * iC
    return F, X, Y


def exps(F, X, Y):
    A = polyval_ser(F, A1_POLY, X) * Y + polyval_ser(F, A0_POLY, X)
    Bs = polyval_ser(F, B_POLY, X)
    iA2 = (A * A).inv()
    fb = [Bs * h * iA2 for h in basis_eval_ser(F, X, Y)]
    out = {}
    for coeffs in product((0, 1), repeat=5):
        if not any(coeffs):
            continue
        f = None
        for c, g in zip(coeffs, fb):
            if c:
                f = g if f is None else f + g
        m, _ = reduce_pole(F, f)
        out[coeffs] = m + 1 if m else 0  # AS conductor exponent = reduced pole order + 1
    return out


if __name__ == "__main__":
    e3 = exps(*local_basis_P3())
    e7 = exps(*local_basis_P7())
    print("P3 exponents:", Counter(e3.values()), " P7 exponents:", Counter(e7.values()))
    print("h (coords in basis 1,x,x^2,x^3,y) unramified at P3:", [h for h, e in e3.items() if e == 0])
    total = sum(3 * e3[h] + 7 * e7[h] for h in e3)
    twog2 = 32 * 2 + total
    print("sum deg f_chi =", total, " 2g(k)-2 =", twog2, " g(k) =", twog2 // 2 + 1)
