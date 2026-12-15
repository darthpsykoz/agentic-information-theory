"""Independent verifier for the three-point pattern bound.  Needs only python-flint (Arb); imports nothing from the builders.

Usage:  python3 verify_pattern3.py CERT.json PACKING.json [processes]

Claim proved when it prints ALL VERIFIED (mathematics in the paper):
   J*(N(0, sigma^2))  >=  c * ( L - eps ),
where, for the pattern nu = q delta_0 + (1-2q) delta_Delta + q delta_{2 Delta} and the grid step h:

 (1) L <= min of F over ALL grid gaps (i h, j h), i, j >= 0.
     F = T + M with T = k^2 [q(1-q)(u^2+w^2) + 2 q^2 u w], u = d1 - Delta, w = d2 - Delta (exact rational arithmetic) and
     M = mmse of the output law {0, d1, d1+d2}.  Here M is integrated in the form  sum_i p_i E[(D_i - g(D_i + N))^2],
     g = conditional mean (the builder uses the pairwise form); the integrand is positive, so truncation lowers it.
     Every point with i <= j <= nmax and T < U is evaluated; F is symmetric in (d1, d2); the other points have
     F >= T >= U, and beyond nmax  T >= k^2 q(1-q)(d - 2 Delta)^2 >= U  (checked exactly).  U >= F(reference point) >= L.
 (2) eps = (h^2/4)(k^2 + c2(U)) + (h^3/24) K(U, h)  is the discretisation gap, so J*(nu) >= L - eps   (U >= J*(nu)).
 (3) c = mass of the Gaussian covered by translates of nu: for every cell of the residue s and every chain point r,
     sum_i q_i mu_{r-i} <= min over the cell of phi_sigma(s + r Delta)   (checked in ball arithmetic), mu >= 0.
"""
import json, sys, time
from multiprocessing import Pool
from flint import arb, acb, fmpq, ctx

ctx.prec = 100
TC = 12


def Q(s):
    p, _, q = s.partition("/")
    return fmpq(int(p), int(q or 1))


def B(q):
    return arb(q.p)/arb(q.q)


def mmse_ball(p, D):
    """ball for the truncated integral  sum_i p_i int phi(y - D_i) (D_i - g(y))^2 dy   (p, D: lists of fmpq)"""
    pc = [acb(B(x)) for x in p]; Dc = [acb(B(x)) for x in D]
    def f(y, _):
        e = [pc[i]*(-(y - Dc[i])*(y - Dc[i])/2).exp() for i in range(len(p))]
        den = e[0]; num = e[0]*Dc[0]
        for i in range(1, len(p)):
            den = den + e[i]; num = num + e[i]*Dc[i]
        g = num/den; tot = acb(0)
        for i in range(len(p)):
            tot = tot + e[i]*(Dc[i] - g)*(Dc[i] - g)
        return tot
    I = acb.integral(f, -TC, acb(B(D[-1]) + TC), abs_tol=1e-14, rel_tol=1e-14).real/(2*arb.pi()).sqrt()
    assert I.is_finite()
    return I


def T_exact(k, q, Delta, d1, d2):
    u, w = d1 - Delta, d2 - Delta
    return k*k*(q*(1 - q)*(u*u + w*w) + 2*q*q*u*w)


def check_row(args):
    i, C = args
    k, q, Delta = Q(C["k"]), Q(C["q"]), Q(C["Delta"]); h = fmpq(1, C["hinv"]); U = fmpq(C["U_num"], C["scale"])
    p = [q, 1 - 2*q, q]; d1 = i*h; best = None; cnt = 0
    for j in range(i, C["nmax"] + 1):
        d2 = j*h; T = T_exact(k, q, Delta, d1, d2)
        if T >= U:
            continue
        lb = arb((B(T) + arb(mmse_ball(p, [fmpq(0), d1, d1 + d2]).lower())).lower()); cnt += 1
        assert lb.is_finite()
        if best is None or lb < best[0]:
            best = (lb, i, j)
    return (None if best is None else (best[0].str(30, radius=False), best[1], best[2])), cnt


def eps_upper(h, k, mbar):
    """own implementation of the gap constant (see the paper); returns an upper bound"""
    s = 3*h/2; sc = acb(s)
    def mom(poly):
        f = lambda n, _: (2*sc*n - n*n/2).exp()*poly(n + sc)*poly(n + sc)
        return (2*acb.integral(f, 0, 40, abs_tol=1e-30, rel_tol=1e-30).real/(2*arb.pi()).sqrt() + arb("1e-100")).sqrt()
    A2 = mom(lambda u: u*u + 1); B2 = mom(lambda u: u*u*u + 3*u)
    c2 = 1 - 2*mbar + arb(105).root(3)*mbar.root(3)*mbar.root(3)
    r4 = 2*arb(3).root(4) + s
    K = 6*(mbar.sqrt() + s)*A2 + r4*r4*B2
    e = h*h/4*(k*k + c2) + h*h*h/24*K
    assert e.is_finite() and mbar < 3
    return arb(e.upper())


def check_packing(P, q_expected, Delta_expected):
    sig, Delta = Q(P["sigma"]), Q(P["Delta"]); q = [Q(x) for x in P["q"]]; m = len(q); nc, N, unit = P["ncells"], P["N"], P["unit"]
    assert q == q_expected and Delta == Delta_expected and sum(q, fmpq(0)) == 1 and len(P["mu"]) == nc
    sb = B(sig)
    phi = lambda x: (-(x*x)/(2*sb*sb)).exp()/(sb*(2*arb.pi()).sqrt())
    total = 0
    for c, mu in enumerate(P["mu"]):
        assert len(mu) == 2*N + 1 and all(isinstance(v, int) and v >= 0 for v in mu)
        sa, sbb = fmpq(c, nc)*Delta, fmpq(c + 1, nc)*Delta
        for a in range(2*N + m):                       # chain point r = a - N receives mass from starts r - i
            load = fmpq(0)
            for i in range(m):
                if 0 <= a - i <= 2*N:
                    load += q[i]*mu[a - i]
            if load == 0:
                continue
            r = a - N
            lo = arb(phi(B(sa + r*Delta)).lower()); hi = arb(phi(B(sbb + r*Delta)).lower())
            rhs = lo if lo < hi else hi                # phi_sigma is unimodal: its minimum over the cell is at an endpoint
            if not (B(load)/unit <= rhs):
                return None, "cell %d point %d: load exceeds the Gaussian density" % (c, r)
        total += sum(mu)
    return Delta*fmpq(total, unit*nc), ""


if __name__ == "__main__":
    C = json.load(open(sys.argv[1])); P = json.load(open(sys.argv[2])); nproc = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    k, q, Delta = Q(C["k"]), Q(C["q"]), Q(C["Delta"]); h = fmpq(1, C["hinv"]); S = C["scale"]; U = fmpq(C["U_num"], S); nmax = C["nmax"]
    print("pattern: weights (%s, %s, %s), spacing %s;  k = %s;  grid step 1/%d" % (q, 1 - 2*q, q, Delta, k, C["hinv"]))
    ok = True
    # (1a) U is an upper bound of F at the reference point (mmse tail beyond the range: < 1e-25)
    i0, j0 = C["ref"]; p = [q, 1 - 2*q, q]
    Fref = B(T_exact(k, q, Delta, i0*h, j0*h)) + mmse_ball(p, [fmpq(0), i0*h, (i0 + j0)*h]) + arb("1e-25")
    ok &= bool(Fref <= B(U)); print("U = %.12f is an upper bound of F at the reference point: %s" % (C["U_num"]/S, bool(Fref <= B(U))))
    # (1b) beyond nmax the transport term alone is >= U
    t = nmax*h - 2*Delta
    far = (t >= 0) and (k*k*q*(1 - q)*t*t >= U) and (q > 0) and (2*q < 1)
    ok &= bool(far); print("gaps beyond %s are excluded by the transport term: %s" % (nmax*h, bool(far)))
    # (1c) exhaustive evaluation
    t0 = time.time(); best = None; total = 0
    with Pool(nproc) as pool:
        for b, cnt in pool.imap_unordered(check_row, [(i, C) for i in range(nmax + 1)], chunksize=2):
            total += cnt
            if b is not None and (best is None or arb(b[0]) < best[0]):
                best = (arb(b[0]), b[1], b[2])
    L = arb(best[0].lower())
    print("grid points evaluated: %d (builder: %d);  minimum of F over the grid >= %s at (%d, %d)   [%.0fs]"
          % (total, C["points_evaluated"], L.str(12, radius=False), best[1], best[2], time.time() - t0))
    agree = abs(float(L.mid()) - C["L_num"]/S) < 1e-9 and total == C["points_evaluated"]
    ok &= agree; print("agrees with the builder (%.12f) to 1e-9: %s" % (C["L_num"]/S, agree))
    ok &= bool(L <= B(U))
    # (2) discretisation gap
    eps = eps_upper(B(h), B(k), B(U)); Jnu = arb((L - eps).lower())
    print("discretisation gap eps(h) <= %s;   J*(nu) >= %s" % (eps.str(8, radius=False), Jnu.str(10, radius=False)))
    # (3) packing
    cov, msg = check_packing(P, p, Delta)
    if cov is None:
        ok = False; print("PACKING FAILED:", msg)
    else:
        print("packing: %d cells verified, covered mass >= %.9f" % (P["ncells"], float(cov.p)/float(cov.q)))
    if not ok:
        print("VERIFICATION FAILED"); sys.exit(1)
    print("ALL VERIFIED")
    print("three-point pattern   J* >= %s" % (B(cov)*Jnu).lower().str(10, radius=False))
