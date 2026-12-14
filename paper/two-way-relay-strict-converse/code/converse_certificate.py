"""Certificate for Theorem 2 of "The Cut-Set Bound Is Not Tight for the Symmetric
Gaussian Two-Way Relay Channel" (outward-rounded interval arithmetic).

For each S in Table II of the paper the design (gamma, beta, t, mu) was chosen by a
floating-point search (floats are used ONLY to choose it).  Every quantity of the master
inequality of Proposition 1,
    G(x) / (2K)  <=  r(x),
is enclosed here with ivdec.I (stdlib decimal, 80 digits, directed rounding for + - * /;
exp/ln/sqrt widened by 1e-75 relative).  The Donsker-Varadhan parameter is the fixed real
number lambda = sqrt(2x) (enclosed as an interval).  The script asserts the side conditions
    2 beta gamma <= 1,  0 < a <= 1,  0 < lambda < 1/2,
and that LHS = G/(2K) is certainly larger than RHS = r at the stated x.  By monotonicity
(LHS nonincreasing, RHS nondecreasing in x) the inequality then fails on all of [0, x], hence
min(R_A, R_B) <= (1/2) log2(1+S) - x/ln 2 bits for every achievable rate pair.

It also runs two exact sanity checks (not part of the proof) of the finite-dimensional facts
used in Lemma 4 on random discrete posteriors: the symmetrized-KL identity and the
covariance inequality.
Usage (from this directory): python3 converse_certificate.py      (stdlib only, < 1 s)
"""
from decimal import Decimal as D
import random
import math
from ivdec import I, exp, ln, sqrt
from decimal import ROUND_FLOOR, ROUND_CEILING


def floor_sig(d, k=5):
    """Round the Decimal d DOWN to k significant digits (for printed lower bounds)."""
    q = D(1).scaleb(d.adjusted() - k + 1)
    return d.quantize(q, rounding=ROUND_FLOOR)


def ceil_sig(d, k=10):
    """Round the Decimal d UP to k significant digits (for printed upper bounds)."""
    q = D(1).scaleb(d.adjusted() - k + 1)
    return d.quantize(q, rounding=ROUND_CEILING)

# S, x (nats, certified), gamma, beta, t, mu  -- the designs of Table II
TABLE = [
    ("0.1", "7.93e-11", "0.0346518792", "0.0213589921", "1.07742122", "0.944979566"),
    ("0.5", "4.64e-8", "0.0585038105", "0.06816555", "1.40844706", "0.872400373"),
    ("1", "1.58e-7", "0.0440952404", "0.090345525", "1.8450257", "0.858588594"),
    ("3", "8.49e-8", "0.0112592644", "0.0889343773", "3.71185311", "0.889550148"),
    ("10", "2.21e-9", "0.000864191606", "0.0508413368", "10.5266931", "0.945502278"),
    ("100", "5.91e-14", "2.00207794e-06", "0.010116577", "100.017596", "0.989885417"),
]


def iabs_hi(z):
    return max(abs(z.lo), abs(z.hi))


def certify(S, x, gam, beta, t, mu):
    S, x, gam, beta, t, mu = (I(D(s)) for s in (S, x, gam, beta, t, mu))
    one = I(1)
    b = one + S
    c = ln(b) / 2
    p = b * (one - exp(-2 * x))
    kap = sqrt(S * p)
    G = 2 * (c - x) - ln(one + 2 * S + 2 * kap) / 2
    sg = sqrt(gam)
    lam = t * sg
    e = t * gam
    v = one + lam * lam
    al = mu * sg
    cA = sg - al * (one + e)
    cB = -(beta * sg) - al * (one - beta * e)
    cAcB = cA * cB
    u = (one - al * lam) * (one - al * lam) + al * al + (cA * cA + cB * cB) * S \
        + 2 * I(D(0), iabs_hi(cAcB)) * kap
    u = I(u.lo, u.hi)
    Lf = ((one - beta * e) * (one - beta * e) * S + v) / b
    a = (one + e * (one - beta) / 2) / sqrt(v)
    mid = e * e * (one + beta) * (one + beta) * (S + kap) / (4 * v)
    eta = 2 * x
    ls = sqrt(eta)  # 0 < ls < 1/2 asserted below
    sig2 = (eta - ln(one - 2 * ls) / 2) / ls
    R = sqrt(2 * eta) + eta + sqrt(2 * eta * sig2) + 2 * eta
    r = x + ln(u * Lf) / 2 + mid + R
    K = one + (one - 2 * beta * gam) / (gam * (one + beta) * (one + beta))
    lhs = G / (2 * K)
    assert (2 * beta * gam).hi <= 1, "2 beta gam <= 1 fails"
    assert a.hi <= 1 and a.lo > 0, "0 < a <= 1 fails"
    assert ls.lo > 0 and ls.hi < D("0.5")
    assert beta.lo >= 0 and gam.lo > 0
    ok = lhs.lo > r.hi
    bits = x / ln(I(2))
    return ok, lhs, r, bits, c / ln(I(2))


def sanity(trials=2000, seed=1):
    """Exact finite checks: (i) D(q||r)+D(r||q) = -c trCov_q(XA,XB) for
    q ~ exp(f(mA)+g(mB)-c<xA,xB>); (ii) -trCov <= [Var(XA-bXB)+Var(XB-bXA)]/(2(1+b)^2)."""
    rnd = random.Random(seed)
    worst1, worst2 = 0.0, -1e9
    for _ in range(trials):
        nA, nB, n = rnd.randint(2, 4), rnd.randint(2, 4), rnd.randint(1, 3)
        xA = [[rnd.gauss(0, 1) for _ in range(n)] for _ in range(nA)]
        xB = [[rnd.gauss(0, 1) for _ in range(n)] for _ in range(nB)]
        f = [rnd.gauss(0, 1) for _ in range(nA)]
        g = [rnd.gauss(0, 1) for _ in range(nB)]
        cc = rnd.uniform(0, 1.5)
        dot = lambda a, b: sum(p * q for p, q in zip(a, b))
        w = [[math.exp(f[i] + g[j] - cc * dot(xA[i], xB[j])) for j in range(nB)] for i in range(nA)]
        Z = sum(map(sum, w))
        q = [[w[i][j] / Z for j in range(nB)] for i in range(nA)]
        qA = [sum(q[i]) for i in range(nA)]
        qB = [sum(q[i][j] for i in range(nA)) for j in range(nB)]
        kl = sum(q[i][j] * math.log(q[i][j] / (qA[i] * qB[j])) for i in range(nA) for j in range(nB))
        klr = sum(qA[i] * qB[j] * math.log(qA[i] * qB[j] / q[i][j]) for i in range(nA) for j in range(nB))
        mA = [sum(qA[i] * xA[i][k] for i in range(nA)) for k in range(n)]
        mB = [sum(qB[j] * xB[j][k] for j in range(nB)) for k in range(n)]
        tc = sum(q[i][j] * dot([a - m for a, m in zip(xA[i], mA)], [b_ - m for b_, m in zip(xB[j], mB)])
                 for i in range(nA) for j in range(nB))
        worst1 = max(worst1, abs(kl + klr + cc * tc))
        be = rnd.uniform(0, 3)
        def var(cA, cB):
            mm = [cA * mA[k] + cB * mB[k] for k in range(n)]
            return sum(q[i][j] * sum((cA * xA[i][k] + cB * xB[j][k] - mm[k]) ** 2 for k in range(n))
                       for i in range(nA) for j in range(nB))
        s = var(1, -be) + var(-be, 1)
        worst2 = max(worst2, -tc - s / (2 * (1 + be) ** 2))
    return worst1, worst2


if __name__ == "__main__":
    w1, w2 = sanity()
    print("sanity: max |D(q||r)+D(r||q)+c trCov| = %.2e (should be ~1e-15);"
          " max of -trCov - s/(2(1+beta)^2) = %.2e (should be <= 0)" % (w1, w2))
    for row in TABLE:
        ok, lhs, r, bits, cut = certify(*row)
        print("S=%-5s x=%s nats: LHS>=%s  RHS<=%s  violated=%s  =>  min(R_A,R_B) <= (1/2)log2(1+S) - %s bits"
              "  [(1/2)log2(1+S) <= %s]"
              % (row[0], row[1], floor_sig(lhs.lo, 7), ceil_sig(r.hi, 7), ok, floor_sig(bits.lo), ceil_sig(cut.hi)))
        assert ok
