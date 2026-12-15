"""Rigorous evaluation (Arb) of the discretisation gap of the rounding theorem.

Theorem (bounded support).  Let Q have bounded support and mmse(Q) <= mbar <= 3.  Rounding the outputs to the grid h*Z
with the three-point dither (mean 0, variance h^2/4, |e| <= 3h/2) gives a law Q_h on h*Z with
    mmse(Q_h) <= mmse(Q) + (h^2/4) c2(mbar) + (h^3/24) K(mbar, h),
    c2(m)   = 1 - 2 m + 105^(1/3) m^(2/3),
    K(m, h) = 6 (sqrt(m) + s) A2(s) + (2*3^(1/4) + s)^2 B2(s),          s = 3h/2,
    A2(s)^2 = E[ e^{2 s |N|} ((|N|+s)^2 + 1)^2 ],     B2(s)^2 = E[ e^{2 s |N|} ((|N|+s)^3 + 3(|N|+s))^2 ],   N ~ N(0,1),
and the transport cost rises by exactly h^2/4.  Hence for a finite prior P with J*(P) <= mbar:
    J*(P) >= min over gaps in (h Z_{>=0})^{m-1} of F  -  eps(h),     eps(h) = (h^2/4)(k^2 + c2(mbar)) + (h^3/24) K(mbar, h).
"""
from flint import arb, acb, fmpq, ctx


def _ball(q):
    q = fmpq(q) if not isinstance(q, fmpq) else q
    return arb(q.p)/arb(q.q)


def _gauss_moment(poly_sq, s):
    """upper bound of  2 * int_0^inf e^{2 s n} P(n)^2 phi(n) dn   (entire integrand; tail beyond 40 is < 1e-100)"""
    sc = acb(s)
    f = lambda n, _: (2*sc*n - n*n/2).exp()*poly_sq(n, sc)
    I = acb.integral(f, 0, 40, abs_tol=1e-30, rel_tol=1e-30).real
    val = 2*I/(2*arb.pi()).sqrt() + arb("1e-100")
    assert val.is_finite() and val > 0
    return val


def A2(s):
    def P2(n, sc):
        t = (n + sc)*(n + sc) + 1
        return t*t
    return _gauss_moment(P2, s).sqrt()


def B2(s):
    def P2(n, sc):
        u = n + sc; t = u*u*u + 3*u
        return t*t
    return _gauss_moment(P2, s).sqrt()


def c2(m):
    return 1 - 2*m + arb(105).root(3)*(m.root(3)*m.root(3))


def K_const(mbar, h):
    s = 3*h/2
    return 6*(mbar.sqrt() + s)*A2(s) + (2*arb(3).root(4) + s)*(2*arb(3).root(4) + s)*B2(s)


def eps_upper(h_q, k_q, mbar):
    """rigorous upper bound (arb with exact midpoint) of eps(h); mbar: arb, an upper bound of J*(P), must be <= 3"""
    assert mbar < 3 and mbar > 0
    h, k = _ball(h_q), _ball(k_q)
    e = h*h/4*(k*k + c2(mbar)) + h*h*h/24*K_const(mbar, h)
    assert e.is_finite()
    return arb(e.upper())


if __name__ == "__main__":
    ctx.prec = 100
    for hs in ["1/8", "1/16", "1/32", "1/64", "1/100"]:
        p, _, q = hs.partition("/"); hq = fmpq(int(p), int(q))
        for mb in ["0.13", "0.167"]:
            m = arb(mb)
            print("h=%-6s mbar=%s:  c2=%s  K=%s  eps=%s" % (hs, mb, c2(m).str(6), K_const(m, _ball(hq)).str(6), eps_upper(hq, fmpq(1, 5), m).str(6, radius=False)))
