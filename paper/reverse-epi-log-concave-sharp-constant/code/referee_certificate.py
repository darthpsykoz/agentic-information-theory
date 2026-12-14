"""Referee's independent exact check of the scalar inequality (3).

Written from the referee's own derivation, not from reverse_epi_certificate.py.
Python 3 standard library only; all arithmetic is exact (fractions.Fraction).

Inequality to certify, for r = 1 + y in [1, 9/4] and x in [0, 27/100]:
    with L = (r+2)/3, d = 1 - x^2/9, c = (1-x) d, t = c/r,
         A0 = r^2 + d^2, B0 = 2 L^2 d^2,
    (3A0 - B0)/(A0 + B0) >= (r + (1-L^2) t/(1+t)) / L.
Both denominators are positive, so it is equivalent to Pn(y, x) >= 0 where
    Pn = (3A0-B0) * L * (r+c) - (A0+B0) * (r (r+c) + (1-L^2) c).

Power coefficients are obtained by exact bivariate interpolation (evaluating
Pn at rational nodes and solving a Vandermonde system), not by symbolic
expansion, so the check does not share code paths with the target script.

Decomposition (different from the target's):
  * triangle  y + x <= K  (K = 27/100) via (y, x) = (K u (1-v), K u v);
    Pn vanishes to second order at the origin, so Pn/u^2 is checked;
  * the rest of [0,5/4] x [0,K] via adaptive axis-parallel boxes that avoid
    the triangle, each checked by Bernstein coefficients over the box.
A box that meets the triangle is fine too, as long as it does not contain
the origin: Bernstein positivity on the whole box is checked.
"""
from fractions import Fraction as F
from math import comb
import time

K = F(27, 100)
YMAX = F(5, 4)


def Pn(y, x):
    r = 1 + y
    L = (r + 2) / 3
    d = 1 - x * x / 9
    c = (1 - x) * d
    A0 = r * r + d * d
    B0 = 2 * L * L * d * d
    return (3 * A0 - B0) * L * (r + c) - (A0 + B0) * (r * (r + c) + (1 - L * L) * c)


def solve(M, b):
    """Exact Gaussian elimination."""
    n = len(M)
    A = [row[:] + [b[i]] for i, row in enumerate(M)]
    for col in range(n):
        piv = next(i for i in range(col, n) if A[i][col] != 0)
        A[col], A[piv] = A[piv], A[col]
        inv = 1 / A[col][col]
        A[col] = [a * inv for a in A[col]]
        for i in range(n):
            if i != col and A[i][col] != 0:
                f = A[i][col]
                A[i] = [a - f * p for a, p in zip(A[i], A[col])]
    return [A[i][n] for i in range(n)]


def interp_1d(vals, nodes):
    """Power coefficients of the univariate interpolant."""
    n = len(nodes)
    M = [[F(t) ** j for j in range(n)] for t in nodes]
    return solve(M, vals)


def power_coeffs(g, degu, degv):
    """Exact power coefficients c[i][j] of a bivariate polynomial g(u, v)
    of degree <= degu in u and <= degv in v, by tensor interpolation."""
    nu = [F(i, 1) for i in range(degu + 1)]
    nv = [F(j, 1) for j in range(degv + 1)]
    vals = [[g(a, b) for b in nv] for a in nu]
    # interpolate in v for each u node, then in u for each v-power
    rows = [interp_1d(vals[i], nv) for i in range(degu + 1)]
    coef = [[None] * (degv + 1) for _ in range(degu + 1)]
    for j in range(degv + 1):
        col = interp_1d([rows[i][j] for i in range(degu + 1)], nu)
        for i in range(degu + 1):
            coef[i][j] = col[i]
    return coef


def bernstein(coef):
    n = len(coef) - 1
    m = len(coef[0]) - 1
    out = []
    for a in range(n + 1):
        for b in range(m + 1):
            s = F(0)
            for i in range(a + 1):
                for j in range(b + 1):
                    if coef[i][j]:
                        s += coef[i][j] * F(comb(a, i) * comb(b, j), comb(n, i) * comb(m, j))
            out.append(s)
    return out


# Total degree of Pn: r-degree 3+... ; use generous bounds and verify by
# checking that interpolation with one extra degree gives zero top coeffs.
DEG = 12


def check_degree(g, deg):
    c = power_coeffs(g, deg + 1, deg + 1)
    assert all(c[deg + 1][j] == 0 for j in range(deg + 2))
    assert all(c[i][deg + 1] == 0 for i in range(deg + 2))


def triangle():
    # g(u,v) = Pn(K u (1-v), K u v) / u^2 ; first verify divisibility.
    full = lambda u, v: Pn(K * u * (1 - v), K * u * v)
    c = power_coeffs(full, DEG, DEG)
    assert all(c[0][j] == 0 and c[1][j] == 0 for j in range(DEG + 1)), "not divisible by u^2"
    q = [c[i] for i in range(2, DEG + 1)]
    # trim trailing zero rows/cols
    while all(a == 0 for a in q[-1]):
        q.pop()
    mdeg = max(j for row in q for j, a in enumerate(row) if a != 0)
    q = [row[: mdeg + 1] for row in q]
    b = bernstein(q)
    return min(b), (len(q) - 1, mdeg)


def box_min(y0, y1, x0, x1, cu, cv):
    g = lambda u, v: Pn(y0 + (y1 - y0) * u, x0 + (x1 - x0) * v)
    c = power_coeffs(g, cu, cv)
    return min(bernstein(c))


def boxes():
    # degrees of Pn in y and x (determined below)
    todo = [(F(0), YMAX, F(0), K)]
    done = 0
    worst = None
    while todo:
        y0, y1, x0, x1 = todo.pop()
        # skip boxes entirely inside the triangle y + x <= K
        if y1 + x1 <= K:
            continue
        if y0 == 0 and x0 == 0:
            # contains origin: split so that the corner piece lies in triangle
            pass
        else:
            m = box_min(y0, y1, x0, x1, DY, DX)
            if m > 0:
                done += 1
                worst = m if worst is None or m < worst else worst
                continue
        ym, xm = (y0 + y1) / 2, (x0 + x1) / 2
        todo += [(y0, ym, x0, xm), (ym, y1, x0, xm), (y0, ym, xm, x1), (ym, y1, xm, x1)]
        assert y1 - y0 > F(1, 10 ** 4), "subdivision failed to converge"
    return done, worst


if __name__ == "__main__":
    t0 = time.time()
    check_degree(lambda y, x: Pn(y, x), DEG)
    cy = power_coeffs(lambda y, x: Pn(y, x), DEG, DEG)
    DY = max(i for i in range(DEG + 1) for j in range(DEG + 1) if cy[i][j] != 0)
    DX = max(j for i in range(DEG + 1) for j in range(DEG + 1) if cy[i][j] != 0)
    print("degree of Pn in (y, x):", (DY, DX))
    print("Pn(0,0) =", Pn(F(0), F(0)))
    print("quadratic part at origin (yy, yx, xx):", cy[2][0], cy[1][1], cy[0][2],
          "linear:", cy[1][0], cy[0][1])
    mt, dg = triangle()
    print("triangle y+x<=27/100: degrees", dg, "min Bernstein coeff of Pn/u^2 =", mt, float(mt))
    assert mt > 0
    nb, wb = boxes()
    print("rest of [0,5/4]x[0,27/100]:", nb, "boxes, min Bernstein coeff =", wb, float(wb))
    assert wb > 0
    print("CERTIFIED: Pn > 0 on [0,5/4]x[0,27/100] minus origin;  %.1fs" % (time.time() - t0))
