"""Exact low-degree place counts of an elementary abelian 2-extension k/H over F_2.

H = F_2(x,y),  y^2 + c(x) y = b(x),  c = x^3+x+1,  b = x^2+x   (genus 2).
k = compositum of H(w_h),  w_h^2 + w_h = f_h := B h / A^2  (h in a 5-dim F_2-span V),
i.e. z_h = A w_h solves z^2 + A z = B h, which is the model of Ma-Xing-Xing (arXiv:2610.33649v2,
proof of Thm 6.1):  A = (x^4+x^3+x^2+x) y + (x^2+x+1),  B = x^2+x,  V = <1, x, x^2, x^3, y>.

For each place P of H of degree d (d <= DMAX) we compute the Frobenius of P in Gal(k/H) = V^dual
as the F_2-linear functional  h -> Tr_{F_{2^d}/F_2}( "value" of f_h at P ),  where the value is the
constant term after removing the polar part in the form w^2 + w (local Artin-Schreier reduction).
An odd pole that cannot be removed means P ramifies in H(w_h); such places are reported.

Output: for each d, the number of places of H of degree d that (a) split completely in k
(-> 32 places of degree d in k), (b) have Frobenius of order 2 (-> 16 places of degree 2d in k),
(c) ramify in some H(w_h).

Usage:  python3 places.py DMAX     (DMAX=16 takes a few minutes in CPython)
"""
import sys
from fractions import Fraction
from gf2 import Field, LS, const

P_SER = 12  # series precision


def polyval_int(F, coeffs, x0):
    """coeffs: list of 0/1, lowest degree first."""
    r = 0
    for a in reversed(coeffs):
        r = F.mul(r, x0) ^ a
    return r


def polyval_ser(F, coeffs, X):
    r = LS(F, 0, [0] * P_SER)
    r = const(F, 0, P_SER)
    for a in reversed(coeffs):
        r = r * X + const(F, a, P_SER)
    return r


C_POLY = [1, 1, 0, 1]          # x^3 + x + 1
B_POLY = [0, 1, 1]             # x^2 + x   (both b(x) of H and B of k)
A1_POLY = [0, 1, 1, 1, 1]      # x^4 + x^3 + x^2 + x   (coefficient of y in A)
A0_POLY = [1, 1, 1]            # x^2 + x + 1


def basis_eval_int(F, x0, y0):
    return [1, x0, F.mul(x0, x0), F.mul(F.mul(x0, x0), x0), y0]


def basis_eval_ser(F, X, Y):
    X2 = X * X
    return [const(F, 1, P_SER), X, X2, X2 * X, Y]


def as_value(F, f):
    """Reduce Laurent series f modulo w^2+w (w polar); return constant term, or None if ramified."""
    while f.c and f.v < 0:
        e = f.v
        if e % 2:
            return None
        a = f.c[0]
        al = F.sqrt(a)
        # subtract (al t^(e/2))^2 + al t^(e/2)
        corr = LS(F, e, [a] + [0] * (len(f.c) + 2))
        corr = corr + LS(F, e // 2, [al] + [0] * (len(f.c) + 2 - e // 2 + e))
        f = f + corr
    if not f.c:
        return 0
    return f.coef(0) if f.v <= 0 else 0


def frob_vector_finite(F, x0, y0):
    """Return list of traces (bits) for the 5 basis h, or None if ramified at the point."""
    A0 = F.mul(polyval_int(F, A1_POLY, x0), y0) ^ polyval_int(F, A0_POLY, x0)
    Bv = polyval_int(F, B_POLY, x0)
    hs = basis_eval_int(F, x0, y0)
    if A0 != 0:
        iA2 = F.inv(F.mul(A0, A0))
        return [F.tr(F.mul(F.mul(Bv, h), iA2)) for h in hs]
    # exceptional point: local series with uniformizer t = x - x0 (H unramified over x here)
    X = LS(F, 0, [x0, 1] + [0] * (P_SER - 2))
    Cs = polyval_ser(F, C_POLY, X)
    Bs = polyval_ser(F, B_POLY, X)
    Y = const(F, y0, P_SER)
    iC = Cs.inv()
    for _ in range(P_SER):
        Y = Y + (Y * Y + Cs * Y + Bs) * iC
    A = polyval_ser(F, A1_POLY, X) * Y + polyval_ser(F, A0_POLY, X)
    iA2 = (A * A).inv()
    out = []
    for h in basis_eval_ser(F, X, Y):
        val = as_value(F, Bs * h * iA2)
        if val is None:
            return None
        out.append(F.tr(val))
    return out


def frob_vectors_infinity():
    """The two rational places at infinity: x = 1/u, y = v/u^3, v^2 + (1+u^2+u^3) v + u^4 + u^5 = 0."""
    F = Field(1)
    res = []
    U = LS(F, 1, [1] + [0] * (P_SER - 1))
    X = U.inv()
    for v0 in (0, 1):
        Cv = const(F, 1, P_SER) + U * U + U * U * U
        Bv = U * U * U * U + U * U * U * U * U
        V = const(F, v0, P_SER)
        iC = Cv.inv()
        for _ in range(P_SER):
            V = V + (V * V + Cv * V + Bv) * iC
        Y = V * (U * U * U).inv()
        # sanity: Y^2 + c(X) Y + b(X) = 0 to precision
        A = polyval_ser(F, A1_POLY, X) * Y + polyval_ser(F, A0_POLY, X)
        Bs = polyval_ser(F, B_POLY, X)
        iA2 = (A * A).inv()
        vec = []
        for h in basis_eval_ser(F, X, Y):
            val = as_value(F, Bs * h * iA2)
            vec.append(None if val is None else F.tr(val))
        res.append(vec)
    return res


def gcdlcm(a, b):
    from math import gcd
    return a * b // gcd(a, b)


def places_of_degree(d):
    F = Field(d)
    F.build_as()
    stats = {"split": Fraction(0), "inert": Fraction(0), "ram": Fraction(0), "P3": Fraction(0)}
    vectors = {}
    for x0 in range(F.q):
        dx = F.deg(x0) if x0 else 1
        if d % dx:
            continue
        c0 = polyval_int(F, C_POLY, x0)
        b0 = polyval_int(F, B_POLY, x0)
        if c0 == 0:
            y0 = F.sqrt(b0)
            if gcdlcm(dx, F.deg(y0) if y0 else 1) == d:
                stats["P3"] += Fraction(1, d)
            continue
        r = F.mul(b0, F.inv(F.mul(c0, c0)))
        if F.tr(r):
            continue
        w = F.astab[r]
        for y0 in (F.mul(c0, w), F.mul(c0, w ^ 1)):
            dy = F.deg(y0) if y0 else 1
            if gcdlcm(dx, dy) != d:
                continue
            vec = frob_vector_finite(F, x0, y0)
            if vec is None:
                stats["ram"] += Fraction(1, d)
            elif any(vec):
                stats["inert"] += Fraction(1, d)
            else:
                stats["split"] += Fraction(1, d)
            if vec is not None:
                key = tuple(vec)
                vectors[key] = vectors.get(key, 0) + Fraction(1, d)
    return stats, vectors


if __name__ == "__main__":
    DMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    print("infinity frobenius vectors:", frob_vectors_infinity())
    a_k = {}
    for d in range(1, DMAX + 1):
        st, vecs = places_of_degree(d)
        tot = st["split"] + st["inert"] + st["ram"] + st["P3"]
        print(f"d={d}: places of H={tot} split={st['split']} order2={st['inert']} "
              f"ramified={st['ram']} P3={st['P3']}", flush=True)
        a_k[d] = a_k.get(d, 0) + 32 * st["split"]
        a_k[2 * d] = a_k.get(2 * d, 0) + 16 * st["inert"]
    print("a_d(k) from unramified finite places, d <= DMAX (add: 2 x 32 rational at infinity if split,"
          " P3 -> 2 places of degree 6, P7 -> 1 place of degree 7):")
    print({d: int(a_k[d]) for d in sorted(a_k) if d <= DMAX})
