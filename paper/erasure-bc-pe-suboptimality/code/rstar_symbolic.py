#!/usr/bin/env python3
"""Exact symbolic verification of Lemma 3 (the critical vertex R*) and of the gap identity of
Theorem 2.  Requires python-flint (exact multivariate integer polynomials, FLINT).

Paper labels are used: receivers 1..4, erasure probabilities e1..e4 with
0 < e1 < e2 <= e3 <= e4 < 1, p(S) = 1 - prod_{i in S} e_i, and
a_pi . R = sum_j R_{pi(j)} / p({pi(1),...,pi(j)}).  Critical permutations
piA = (2,1,3,4), piB = (3,1,2,4), piC = (3,2,1,4), piD = (4,2,1,3).

Rational functions are kept as (numerator, denominator) pairs of integer polynomials in
e1..e4, reduced by gcd.  Checks:
  (i)   r = (r1, r2, r3, r4) (Appendix B) solves the three difference equations, r_k > 0;
  (ii)  (a_piA - a_pi) . r >= 0 for all 24 permutations pi;
  (iii) gamma . R* - 1 equals the closed form g(eps) of Theorem 2, and identity (decomp)
        of Theorem 1 holds for spatially independent laws.
Sign certificate: every irreducible factor f of a numerator or denominator is homogenised and
evaluated at e1 = x1, e2 = x1+x2, e3 = x1+x2+x3, e4 = x1+x2+x3+x4, 1 = s = x1+...+x5
(region: x1, x2, x5 > 0; x3, x4 >= 0 on s = 1).  If all coefficients have one sign, f has that
sign on the region (strictly, if some monomial in x1, x2, x5 alone has nonzero coefficient).
The product of the signs must be +1.
"""
import itertools
import time
import flint

E = flint.fmpz_mpoly_ctx.get(('e1', 'e2', 'e3', 'e4'), 'lex')
EH = flint.fmpz_mpoly_ctx.get(('e1', 'e2', 'e3', 'e4', 'h'), 'lex')
X = flint.fmpz_mpoly_ctx.get(('x1', 'x2', 'x3', 'x4', 'x5'), 'lex')
e = E.gens()
x = X.gens()
s = x[0] + x[1] + x[2] + x[3] + x[4]
cum = [x[0], x[0] + x[1], x[0] + x[1] + x[2], x[0] + x[1] + x[2] + x[3]]
ONE = E.from_dict({(0, 0, 0, 0): 1})
ZERO = ONE - ONE


class RF:
    """Rational function num/den with integer polynomial num, den (den != 0), gcd-reduced."""

    def __init__(self, n, d=None):
        d = ONE if d is None else d
        g = n.gcd(d)
        if not g.is_one() and not g.is_zero():
            n, d = n / g, d / g
        self.n, self.d = n, d

    def __add__(self, o): return RF(self.n * o.d + o.n * self.d, self.d * o.d)
    def __sub__(self, o): return RF(self.n * o.d - o.n * self.d, self.d * o.d)
    def __mul__(self, o): return RF(self.n * o.n, self.d * o.d)
    def __truediv__(self, o): return RF(self.n * o.d, self.d * o.n)
    def is_zero(self): return self.n.is_zero()


def P(*S):
    m = ONE
    for i in S:
        m = m * e[i - 1]
    return ONE - m


def rf(poly): return RF(poly)


def inv(poly): return RF(ONE, poly)


def eps(i): return e[i - 1]


def a(pi):
    c = {}
    acc = []
    for k in pi:
        acc.append(k)
        c[k] = inv(P(*acc))
    return [c[k] for k in (1, 2, 3, 4)]


def dot(u, v):
    t = RF(ZERO)
    for ui, vi in zip(u, v):
        t = t + ui * vi
    return t


def factor_sign(f):
    """(sign, strict, degree, #terms) of an irreducible factor f on the region."""
    d = f.total_degree()
    hd = {}
    for mon, c in f.to_dict().items():
        hd[tuple(mon) + (d - sum(mon),)] = c
    fh = EH.from_dict(hd)
    g = fh.compose(cum[0], cum[1], cum[2], cum[3], s, ctx=X)
    dd = g.to_dict()
    for sgn in (1, -1):
        if all(sgn * c >= 0 for c in dd.values()):
            strict = any(m[2] == 0 and m[3] == 0 and sgn * c > 0 for m, c in dd.items())
            return sgn, strict, d, len(dd)
    raise AssertionError(f"factor not sign-definite by the coefficient test: {f}")


def certify(q, name, need_strict):
    total, strict, big = 1, True, []
    for part in (q.n, q.d):
        c, facs = part.factor()
        total *= 1 if c > 0 else -1
        for f, mult in facs:
            sg, st, d, nt = factor_sign(f)
            total *= sg ** mult
            strict = strict and st
            if d > 1:
                big.append(f"deg {d}: {nt} terms")
    assert total == 1, f"{name}: certified sign is negative"
    if need_strict:
        assert strict, f"{name}: strict positivity not certified"
    return strict, big


def main():
    t0 = time.time()
    piA, piB, piC, piD = (2, 1, 3, 4), (3, 1, 2, 4), (3, 2, 1, 4), (4, 2, 1, 3)
    one = rf(ONE)
    # Appendix B: r1, r2 explicit; r3, r4 from the difference equations
    r1 = rf(eps(2) * (ONE - eps(1)) * P(1, 3))
    r2 = rf(eps(1) * (ONE - eps(2)) * P(2, 3))
    r3 = (r2 * (inv(P(2)) - inv(P(2, 3))) + r1 * (inv(P(1, 2)) - inv(P(1, 2, 3)))) / (inv(P(3)) - inv(P(1, 2, 3)))
    r4 = (r3 * (inv(P(1, 2, 3)) - inv(P(1, 2, 3, 4))) + r2 * (inv(P(2)) - inv(P(2, 4)))
          + r1 * (inv(P(1, 2)) - inv(P(1, 2, 4)))) / (inv(P(4)) - inv(P(1, 2, 3, 4)))
    r = [r1, r2, r3, r4]
    # closed form of r3 printed in the paper
    Q = P(1, 2) * P(1, 2, 3) + eps(2) * (ONE - eps(1)) * P(1, 3)
    r3_claim = RF(eps(1) * eps(2) * (ONE - eps(3)) ** 2 * Q, eps(3) * P(1, 2) ** 2)
    assert (r3 - r3_claim).is_zero()
    print("r3 = e1 e2 (1-e3)^2 Q / (e3 p12^2), Q = p12 p123 + e2 (1-e1) p13: EXACT")
    aA = a(piA)
    for pi in (piB, piC, piD):
        assert dot([u - v for u, v in zip(aA, a(pi))], r).is_zero()
    print("(i)   r satisfies a_piA.r = a_piB.r = a_piC.r = a_piD.r: EXACT")
    for k in range(4):
        _, big = certify(r[k], f"r_{k + 1}", need_strict=True)
        print(f"(i)   r_{k + 1} > 0 on the region  [nonlinear factors: {big}]")
    lam = dot(aA, r)
    certify(lam, "a_piA.r", need_strict=True)
    ntight = 0
    for pi in itertools.permutations((1, 2, 3, 4)):
        diff = dot([u - v for u, v in zip(aA, a(pi))], r)
        if diff.is_zero():
            ntight += 1
            assert pi in (piA, piB, piC, piD)
            print(f"(ii)  pi = {pi}: tight")
            continue
        st, big = certify(diff, f"(a_A - a_{pi}).r", need_strict=False)
        print(f"(ii)  pi = {pi}: a_pi.R* <= 1 certified{' (strictly)' if st else ''}  [{big}]")
    assert ntight == 4
    # (iii) closed-form gap
    Rs = [rk / lam for rk in r]
    PCx = lambda S: rf(ONE).__mul__(rf(_pex(S)))
    pC = P(1, 2, 3, 4)
    D = rf(P(2, 3)) + rf(P(2, 4))
    th = rf(P(2, 3)) / D
    g1 = (one + PCx({2}) * rf(P(2, 3, 4)) / (D * rf(P(1, 3, 4)))
          + PCx({3}) * (one - th) / rf(P(1, 2, 4)) + PCx({4}) * th / rf(P(1, 2, 3))) / rf(pC)
    g2 = (one + rf(P(2, 3, 4)) / rf(pC)) / D
    g3 = th / rf(P(3)) + (one - th) / rf(pC)
    g4 = (one - th) / rf(P(4)) + th / rf(pC)
    gam = [g1, g2, g3, g4]
    gap = dot(gam, Rs) - one
    claim = (rf(eps(1) * (ONE - eps(2)) * eps(3) ** 2 * eps(4) * (ONE - eps(4)) * (eps(2) - eps(1)))
             * Rs[0] / (rf(pC) * D * rf(P(1, 3)) * rf(P(1, 3, 4))))
    assert (gap - claim).is_zero()
    assert (P(2, 3, 4) * P(1, 3) - P(2, 3) * P(1, 3, 4)
            - eps(3) * (ONE - eps(4)) * (eps(2) - eps(1))).is_zero()
    print("(iii) gamma.R* - 1 = e1(1-e2)e3^2 e4(1-e4)(e2-e1) R*_1 / (p1234 D p13 p134): EXACT")
    # identity (decomp) of Theorem 1, coefficient by coefficient
    aC, aD = a(piC), a(piD)
    corr = [PCx({2}) * rf(P(2, 3, 4)) / (rf(P(1, 3, 4)) * rf(pC) * D),
            RF(ZERO) - PCx({1}) / (rf(pC) * D), RF(ZERO), RF(ZERO)]
    for k in range(4):
        assert (gam[k] - th * aC[k] - (one - th) * aD[k] - corr[k]).is_zero()
    print("(iii') gamma = theta a_(3,2,1,4) + (1-theta) a_(4,2,1,3) + correction: EXACT")
    print(f"ALL SYMBOLIC CHECKS PASSED  ({time.time() - t0:.1f} s)")


def _pex(S):
    """Pr[E cap C = S] for the independent law, as a polynomial."""
    m = ONE
    for i in (1, 2, 3, 4):
        m = m * ((ONE - eps(i)) if i in S else eps(i))
    return m


if __name__ == "__main__":
    main()
