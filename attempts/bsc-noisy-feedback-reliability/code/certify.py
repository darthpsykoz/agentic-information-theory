"""High-precision certification of the separation table (Claim 3).

For each (p, q, f) the solver's per-step laws are converted to exact rationals,
repaired EXACTLY (Fractions) to satisfy the product-marginal constraint with a
rational mu, and the divergences are evaluated with Decimal at 60 digits
(Decimal.ln/exp are correctly rounded, so the total error is < 1e-50).  The
script asserts Phi_f(mu) + 1e-40 < F3(p) and prints the margin.

Usage: python3 certify.py
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Fr

from coupling_converse import U, solve

getcontext().prec = 60
S = [1, -1]
I = {1: 0, -1: 1}


def D(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def ptrue(p, q, x, y, z):
    return ((1 - p) if y == x else p) * ((1 - q) if z == y else q)


def exact_cost(p, q, mu, Qv, agree):
    x1, x2 = (1, 1) if agree else (1, -1)
    Qv = Qv.reshape(2, 2, 2)
    R = {}
    for z1 in S:
        for z2 in S:
            col = [Fr(float(Qv[I[y], I[z1], I[z2]])) + Fr(1, 10**30) for y in S]
            tot = sum(col)
            gg = Fr(1 + mu * x1 * z1, 2) * Fr(1 + mu * x2 * z2, 2)
            for y, c in zip(S, col):
                R[(y, z1, z2)] = c / tot * gg
    assert sum(R.values()) == 1 and min(R.values()) >= 0
    for z1 in S:  # exact product marginal
        for z2 in S:
            assert R[(1, z1, z2)] + R[(-1, z1, z2)] == Fr(1 + mu * x1 * z1, 2) * Fr(1 + mu * x2 * z2, 2)
    worst = Decimal(0)
    for h, x in ((1, x1), (2, x2)):
        tot = Decimal(0)
        for y in S:
            for z in S:
                m = sum(v for (yy, a, b), v in R.items() if yy == y and (a if h == 1 else b) == z)
                if m > 0:
                    tot += D(m) * (D(m) / D(ptrue(p, q, x, y, z))).ln()
        worst = max(worst, tot)
    return worst


def F3(p):
    a = D(p).ln() / 3
    b = D(1 - p).ln() / 3
    return -((a + 2 * b).exp() + (2 * a + b).exp()).ln()


if __name__ == "__main__":
    rows = [("1/100", "3/100", "7/100"), ("1/20", "1/20", "1/10"), ("1/10", "2/25", "3/25"),
            ("1/5", "3/25", "4/25"), ("3/10", "4/25", "19/100"), ("2/5", "21/100", "11/50"),
            ("9/20", "23/100", "6/25")]
    for ps, q2s, q3s in rows:
        p = Fr(ps)
        for qs, f in ((q2s, Fr(1, 2)), (q3s, Fr(2, 3))):
            q = Fr(qs)
            _, mu_f, _, _ = U(float(p), float(q), float(f))
            mu = Fr(round(mu_f * 10**6), 10**6)
            ce = exact_cost(p, q, mu, solve(float(p), float(q), float(mu), True), True)
            cn = exact_cost(p, q, mu, solve(float(p), float(q), float(mu), False), False)
            phi = max(ce, (1 - D(f)) * ce + D(f) * cn)
            target = F3(p)
            assert phi + Decimal("1e-40") < target
            print(f"p={ps:6} q={qs:7} f={str(f):4} mu={str(mu):14} Phi={float(phi):.8f} "
                  f"F3={float(target):.8f} margin={float(target - phi):.3e}  CERTIFIED")
