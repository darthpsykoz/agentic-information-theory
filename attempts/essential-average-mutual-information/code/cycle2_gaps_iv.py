"""Rigorous mpmath-iv enclosures closing assembly Gaps A (k<3, m<m_max).

Constants b=5907/10000, delta=9/20000.  P=p_bad in [31/1000,47/100],
q2=q_bad in [0,9P/100], e=negative mass, m=positive p-mass,
mp=m_max=1-P-e, S=P-q2+e=1-q2-mp, n=m+S, n'=1-q2=mp+S.
R_k = f(P,q2)+k*gE(P,q2,m/k,(m+S)/k)-0.000681 e^2.
Gap A: Dk' := R_k(P,q2,e,m)-R_3(P,q2,e,mp) > 0, k=1,2, m<=mp.

Exact expansion (homogeneity, cf. ksplit pass):
  Dk' = A(m,S)/k - A(mp,S)/3 + delta[B(n,m)-B(n',mp)]
        + (k/3)G(P+m/k,q2+n/k) - G(P+mp/3,(1+2q2)/3),
  A(x,S)=S^2/3-(2b/3)xB(x+S,x).
Reductions [proved in cycle2_gaps_close.md]:
  h(x)=xB(x+S,x) increasing in x (S>0 fixed); B(x+S,x) decreasing;
  G>=0 (scalar Claim 1).  Hence with m<=mp,
  Dk' >= LB_k(P,q2,mp) := alpha_k S^2 - beta_k h(mp)
         - G(P+mp/3,(1+2q2)/3),
  (alpha_1,beta_1)=(2/9,4b/9), (alpha_2,beta_2)=(1/18,b/9).
Enclosures proved here (centered form, adaptive subdivision,
iv.dps=30, exact-rational box endpoints):
  LB1 > 0 on mp in [1/1000,969/1000]        (k=1 all mp; tail mp<1/1000 naive)
  LB2 > 0 on mp in [1/2,969/1000]           (k=2, mp>=1/2)
  D2' > 0 on mp in [1/1000,1/2], m in [1/1000,1/2]   (exact, 4-var)
  H4 := LB2+(2/3)G(P+m/2,q2+(m+S)/2) > 0 on mp in [1/1000,1/2],
        m in [0,1/1000]                     (k=2 tail m<1/1000;
                                             D2'>=H4 since delta-diff>=0)
  naive tails mp<1/1000 for LB1 and H4.
Boxes are clipped to supersets of feasible points and discarded
only when provably infeasible (q2lo>9Phi/100, mplo>1-Plo,
Smax<91Plo/100, mlo>mphi).
"""
from mpmath import iv
from fractions import Fraction as Fr
import math, sys, time

iv.dps = 30
b = iv.mpf(5907) / 10000
delta = iv.mpf(9) / 20000


def IV(fr):
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def IVbox(lo, hi):
    return iv.mpf([IV(lo).a, IV(hi).b])


def Biv(x, r):
    return x * iv.log(x / r) - x + r


def Giv(s, r):
    a = (1 - b) / 2 + b * s
    return a * Biv(r, s) + (1 - a) * Biv(1 - r, 1 - s) - (r - s) ** 2


def Gsiv(s, r):
    a = (1 - b) / 2 + b * s
    return (b * Biv(r, s) - b * Biv(1 - r, 1 - s) + a * (1 - r / s)
            + (1 - a) * ((1 - r) / (1 - s) - 1) + 2 * (r - s))


def Griv(s, r):
    a = (1 - b) / 2 + b * s
    return a * iv.log(r / s) - (1 - a) * iv.log((1 - r) / (1 - s)) - 2 * (r - s)


# ---- LB_k(P,q2,mp) and gradient ----
def LB_and_grad(k, P, q2, mp):
    alpha = iv.mpf(2) / 9 if k == 1 else iv.mpf(1) / 18
    beta = 4 * b / 9 if k == 1 else b / 9
    S = 1 - q2 - mp
    npr = 1 - q2
    h = mp * Biv(npr, mp)
    s3 = P + mp / 3
    r3 = (1 + 2 * q2) / 3
    val = alpha * S * S - beta * h - Giv(s3, r3)
    Lp = iv.log(npr / mp)
    gP = -Gsiv(s3, r3)
    gq = -2 * alpha * S + beta * mp * Lp - 2 * Griv(s3, r3) / 3
    gmp = -2 * alpha * S - beta * (npr * Lp - 2 * S) - Gsiv(s3, r3) / 3
    return val, (gP, gq, gmp)


# ---- exact D2'(P,q2,m,mp) and gradient ----
def A_partials(x, S):
    Lx = iv.log((x + S) / x)
    Ax = -(2 * b / 3) * ((2 * x + S) * Lx - 2 * S)   # d/dx at fixed S
    AS = 2 * S / 3 - (2 * b / 3) * x * Lx            # d/dS at fixed x
    return Ax, AS, Lx


def D2_and_grad(P, q2, m, mp):
    S = 1 - q2 - mp
    n = m + S
    npr = 1 - q2
    Am = S * S / 3 - (2 * b / 3) * m * Biv(n, m)
    Amp = S * S / 3 - (2 * b / 3) * mp * Biv(npr, mp)
    s2 = P + m / 2
    r2 = q2 + n / 2
    s3 = P + mp / 3
    r3 = (1 + 2 * q2) / 3
    val = (Am / 2 - Amp / 3 + delta * (Biv(n, m) - Biv(npr, mp))
           + 2 * Giv(s2, r2) / 3 - Giv(s3, r3))
    Am_x, Am_S, Lm = A_partials(m, S)
    Amp_x, Amp_S, Lmp = A_partials(mp, S)
    # T=A(m)/2+delta B(n,m); U=-A(mp)/3-delta B(n',mp);
    # W=(2/3)G(s2,r2); V=-G(s3,r3).  S=1-q2-mp.
    gP = 2 * Gsiv(s2, r2) / 3 - Gsiv(s3, r3)
    gq = (-(Am_S / 2 + delta * Lm) + (Amp_S / 3 + delta * Lmp)
          + Griv(s2, r2) / 3 - 2 * Griv(s3, r3) / 3)
    gm = Am_x / 2 + delta * (Lm - S / m) + (Gsiv(s2, r2) + Griv(s2, r2)) / 3
    gmp = (-(Am_S / 2 + delta * Lm)
           + (-(Amp_x - Amp_S) / 3 + delta * S / mp)
           - Griv(s2, r2) / 3 - Gsiv(s3, r3) / 3)
    return val, (gP, gq, gm, gmp)


# ---- H4(P,q2,m,mp)=LB2+(2/3)G(P+m/2,q2+(m+S)/2) ----
def H4_and_grad(P, q2, m, mp):
    val, (gP, gq, gmp) = LB_and_grad(2, P, q2, mp)
    S = 1 - q2 - mp
    s2 = P + m / 2
    r2 = q2 + (m + S) / 2
    val = val + 2 * Giv(s2, r2) / 3
    gP = gP + 2 * Gsiv(s2, r2) / 3
    gq = gq + Griv(s2, r2) / 3
    gm = (Gsiv(s2, r2) + Griv(s2, r2)) / 3
    gmp = gmp - Griv(s2, r2) / 3
    return val, (gP, gq, gm, gmp)


FUNCS = {
    'LB1': (lambda P, q2, mp: LB_and_grad(1, P, q2, mp), 3),
    'LB2': (lambda P, q2, mp: LB_and_grad(2, P, q2, mp), 3),
    'D2': (D2_and_grad, 4),
    'H4': (H4_and_grad, 4),
}


def clip_discard(name, box):
    """box tuple of (lo,hi) Fractions. Return clipped box or None."""
    if len(box) == 3:
        (plo, phi), (qlo, qhi), (mplo, mphi) = box
        qhi = min(qhi, Fr(9, 100) * phi)
        mphi = min(mphi, 1 - plo)
        if qlo > qhi or mplo > mphi:
            return None
        # feasible S=1-q2-mp >= P-q2 >= 91P/100 >= 91plo/100
        if 1 - qlo - mplo < Fr(91, 100) * plo:
            return None
        return ((plo, phi), (qlo, qhi), (mplo, mphi))
    else:
        (plo, phi), (qlo, qhi), (mlo, mhi), (mplo, mphi) = box
        qhi = min(qhi, Fr(9, 100) * phi)
        mphi = min(mphi, 1 - plo)
        if qlo > qhi or mplo > mphi or mlo > mphi:
            return None
        if 1 - qlo - mplo < Fr(91, 100) * plo:
            return None
        return ((plo, phi), (qlo, qhi), (mlo, mhi), (mplo, mphi))


def centered_lower(name, box):
    func, _ = FUNCS[name]
    mids = [(lo + hi) / 2 for lo, hi in box]
    val_mid, _ = func(*[IV(x) for x in mids])
    _, grad = func(*[IVbox(lo, hi) for lo, hi in box])
    tot = val_mid
    contribs = []
    for (lo, hi), mid, g in zip(box, mids, grad):
        tot = tot + g * IVbox(lo - mid, hi - mid)
        contribs.append(max(abs(float(g.a)), abs(float(g.b))) * float(hi - lo))
    return tot, contribs


def run(name, init, budget=400000, timelimit=600):
    stack = [(init, 0)]
    certified = 0
    discarded = 0
    min_lower = None
    maxdepth = 0
    t0 = time.time()
    while stack:
        if certified + len(stack) > budget or time.time() - t0 > timelimit:
            print(f"{name}: BUDGET/TIME exceeded certified={certified} "
                  f"stack={len(stack)} elapsed={time.time()-t0:.1f}s", flush=True)
            return False
        box, depth = stack.pop()
        box = clip_discard(name, box)
        if box is None:
            discarded += 1
            continue
        tot, contribs = centered_lower(name, box)
        if tot.a > 0:
            certified += 1
            maxdepth = max(maxdepth, depth)
            lo = float(tot.a)
            if min_lower is None or lo < min_lower:
                min_lower = lo
            continue
        # split largest contribution dimension
        dim = max(range(len(box)), key=lambda i: contribs[i])
        lo, hi = box[dim]
        mid = (lo + hi) / 2
        if mid == lo or mid == hi:
            print(f"{name}: cannot split box {box} lower={float(tot.a)}")
            return False
        b1 = box[:dim] + ((lo, mid),) + box[dim + 1:]
        b2 = box[:dim] + ((mid, hi),) + box[dim + 1:]
        stack.append((b1, depth + 1))
        stack.append((b2, depth + 1))
    print(f"{name}: certified boxes={certified} discarded(infeasible)={discarded} "
          f"maxdepth={maxdepth} min_lower={min_lower:.6e} "
          f"elapsed={time.time()-t0:.1f}s", flush=True)
    return True


def tail_lower(name, Pbox, qbox):
    """Naive iv lower bound, mp in [0,1/1000] (and m in [0,1/1000]
    for H4). h(mp)=mp*B(1-q2,mp) in [0,u(1/1000)],
    u(x)=x*(-log x+x) increasing on (0,1/1000] (u'=-log x-1+2x>0),
    using B(1-q2,mp)<=-log mp+mp (ksplit tail bound) and B>=0."""
    P = IVbox(*Pbox)
    q2 = IVbox(*qbox)
    mp = iv.mpf([0, IV(Fr(1, 1000)).b])
    S = 1 - q2 - mp
    u_hi = iv.mpf(1) / 1000 * (iv.log(iv.mpf(1000)) + iv.mpf(1) / 1000)
    h_iv = iv.mpf([0, u_hi.b])
    G3 = Giv(P + mp / 3, (1 + 2 * q2) / 3)
    if name == 'LB1tail':
        return 2 * S * S / 9 - (4 * b / 9) * h_iv - G3
    m = iv.mpf([0, IV(Fr(1, 1000)).b])
    G2 = Giv(P + m / 2, q2 + (m + S) / 2)
    return S * S / 18 - (b / 9) * h_iv - G3 + 2 * G2 / 3


def run_tail(name, budget=200000, timelimit=300):
    init = ((Fr(31, 1000), Fr(47, 100)), (Fr(0), Fr(423, 10000)))
    stack = [(init, 0)]
    certified = discarded = 0
    min_lower = None
    maxdepth = 0
    t0 = time.time()
    while stack:
        if certified + len(stack) > budget or time.time() - t0 > timelimit:
            print(f"{name}: BUDGET/TIME certified={certified} stack={len(stack)}")
            return False
        (Pbox, qbox), depth = stack.pop()
        qhi = min(qbox[1], Fr(9, 100) * Pbox[1])
        if qbox[0] > qhi:
            discarded += 1
            continue
        qbox = (qbox[0], qhi)
        tot = tail_lower(name, Pbox, qbox)
        if tot.a > 0:
            certified += 1
            maxdepth = max(maxdepth, depth)
            lo = float(tot.a)
            min_lower = lo if min_lower is None else min(min_lower, lo)
            continue
        # split wider (scaled) dimension
        if float(Pbox[1] - Pbox[0]) >= 4 * float(qbox[1] - qbox[0]):
            mid = (Pbox[0] + Pbox[1]) / 2
            stack.append((((Pbox[0], mid), qbox), depth + 1))
            stack.append((((mid, Pbox[1]), qbox), depth + 1))
        else:
            mid = (qbox[0] + qbox[1]) / 2
            stack.append(((Pbox, (qbox[0], mid)), depth + 1))
            stack.append(((Pbox, (mid, qbox[1])), depth + 1))
    print(f"{name}: certified boxes={certified} discarded={discarded} "
          f"maxdepth={maxdepth} min_lower={min_lower:.6e} "
          f"elapsed={time.time()-t0:.1f}s", flush=True)
    return True


def fd_check():
    """Finite-difference gradient checks (float) at sample points."""
    bf, df = 5907 / 10000, 9 / 20000

    def B(x, r):
        return x * math.log(x / r) - x + r if x > 0 else r

    def G(s, r):
        a = (1 - bf) / 2 + bf * s
        return a * B(r, s) + (1 - a) * B(1 - r, 1 - s) - (r - s) ** 2

    def LB(k, P, q2, mp):
        alpha, beta = (2 / 9, 4 * bf / 9) if k == 1 else (1 / 18, bf / 9)
        S = 1 - q2 - mp
        return alpha * S * S - beta * mp * B(1 - q2, mp) - G(P + mp / 3, (1 + 2 * q2) / 3)

    def D2(P, q2, m, mp):
        S = 1 - q2 - mp
        A = lambda x: S * S / 3 - (2 * bf / 3) * x * B(x + S, x)
        return (A(m) / 2 - A(mp) / 3 + df * (B(m + S, m) - B(1 - q2, mp))
                + 2 * G(P + m / 2, q2 + (m + S) / 2) / 3
                - G(P + mp / 3, (1 + 2 * q2) / 3))

    def H4(P, q2, m, mp):
        S = 1 - q2 - mp
        return LB(2, P, q2, mp) + 2 * G(P + m / 2, q2 + (m + S) / 2) / 3

    pts3 = [(0.031, 0.00279, 0.969), (0.25, 0.01, 0.6), (0.47, 0.04, 0.5),
            (0.1, 0.0, 0.05)]
    pts4 = [(0.031, 0.00279, 0.4, 0.49), (0.25, 0.01, 0.1, 0.45),
            (0.47, 0.04, 0.001, 0.5), (0.1, 0.005, 0.0005, 0.3)]
    eps = 1e-6
    worst = 0.0
    for k in (1, 2):
        for pt in pts3:
            _, g = LB_and_grad(k, *[iv.mpf(str(x)) for x in pt])
            for i in range(3):
                pp, pm = list(pt), list(pt)
                pp[i] += eps; pm[i] -= eps
                fd = (LB(k, *pp) - LB(k, *pm)) / (2 * eps)
                worst = max(worst, abs(fd - float(g[i].a)))
    for func_iv, func_f in ((D2_and_grad, D2), (H4_and_grad, H4)):
        for pt in pts4:
            _, g = func_iv(*[iv.mpf(str(x)) for x in pt])
            for i in range(4):
                pp, pm = list(pt), list(pt)
                pp[i] += eps; pm[i] -= eps
                fd = (func_f(*pp) - func_f(*pm)) / (2 * eps)
                worst = max(worst, abs(fd - float(g[i].a)))
    print(f"FD gradient check worst abs err = {worst:.3e}")
    # corner point values
    for k in (1, 2):
        v, _ = LB_and_grad(k, IV(Fr(31, 1000)), IV(Fr(279, 100000)),
                           IV(Fr(969, 1000)))
        print(f"LB{k} corner (P=31/1000,q2=9P/100,mp=969/1000) "
              f"in [{float(v.a):.12e},{float(v.b):.12e}]")


if __name__ == '__main__':
    fd_check()
    ok = run_tail('LB1tail') and run_tail('H4tail')
    Pbox = (Fr(31, 1000), Fr(47, 100))
    qbox = (Fr(0), Fr(423, 10000))
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', 'LB1'):
        ok &= run('LB1', (Pbox, qbox, (Fr(1, 1000), Fr(969, 1000))))
    if which in ('all', 'LB2'):
        ok &= run('LB2', (Pbox, qbox, (Fr(1, 2), Fr(969, 1000))))
    if which in ('all', 'D2'):
        ok &= run('D2', (Pbox, qbox, (Fr(1, 1000), Fr(1, 2)),
                          (Fr(1, 1000), Fr(1, 2))))
    if which in ('all', 'H4'):
        ok &= run('H4', (Pbox, qbox, (Fr(0), Fr(1, 1000)),
                          (Fr(1, 1000), Fr(1, 2))))
    print('ALL OK' if ok else 'FAILED')
