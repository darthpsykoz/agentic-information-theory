"""Referee (2026-12-13): exact evaluation of the Sharov-Roth quantity (their eq. (4)),
    rho_SR = H(Y_{zeta+1} | Y_2^zeta, X_1) - H(p) Prob(X_2 != X_1),  p = 1/2,
for explicit stationary Markov inputs with dyadic transition probabilities in (0,1), at
(mu, zeta) = (4,3), (3,3), (4,4).  Theorem 2.1 of Sharov-Roth asserts cap(1/2) >= rho_SR for every
stationary order-mu chain.  This script shows rho_SR > 0.5654 at (4,3) and (3,3) and rho_SR > 0.5458 at (4,4), while the
certified dual bound gives C_Ising <= 0.5448162; so Theorem 2.1 is false as stated
(for every mu >= 3 at zeta = 3, since Mar_mu is contained in Mar_{mu+1}).

Exactness: stationary law by exact Fraction elimination (verified pi P = pi exactly); joint law of
(X_1, Y_2..Y_{zeta+1}) enumerated exactly as Fractions; entropies with Python Decimal
(correctly rounded ln, 50 digits) and a final margin of 1e-30 that dominates all rounding.
Kernel convention: K[c] = P(X_t = 1 | X_{t-mu}^{t-1} = c), c big-endian (most recent bit LSB).
Usage: python3 referee_sr_counterexample.py
"""
import itertools
from fractions import Fraction
from decimal import Decimal, getcontext
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from referee_markov import exact_stationary

getcontext().prec = 50
LN2 = Decimal(2).ln()
UPPER = Decimal('0.544816109234')   # certified m = 10 dual bound (referee_verify_exact.py)

INSTANCES = {
    (4, 3): [103796, 1048471, 4126, 114219, 971937, 1048471, 105, 1041869,
             105, 1048471, 43714, 1046993, 934258, 1048471, 105, 945495],
    (3, 3): [94470, 1048471, 2526, 114166, 934251, 1048471, 105, 954214],
    (4, 4): [396748, 1048471, 105, 510123, 1048471, 1047798, 235733, 1048471,
             105, 813408, 105, 105, 538386, 1048471, 105, 651887],
}


def H(d):
    tot = Decimal(0)
    for q in d.values():
        if q > 0:
            lnq = Decimal(q.numerator).ln() - Decimal(q.denominator).ln()
            tot -= Decimal(q.numerator) / Decimal(q.denominator) * lnq
    return tot / LN2


def sr_quantity(MU, ZETA, NUM):
    K = [Fraction(a, 2 ** 20) for a in NUM]
    assert all(0 < k < 1 for k in K)
    n = 2 ** MU
    pi = exact_stationary(K, MU)
    joint = {}
    for s1 in range(n):
        for xs in itertools.product((0, 1), repeat=ZETA):
            p, s, seq = pi[s1], s1, [s1 & 1]
            for b in xs:
                p *= K[s] if b else 1 - K[s]
                s = ((s << 1) | b) & (n - 1)
                seq.append(b)
            outs = [((), p)]
            for t in range(1, ZETA + 1):
                new = []
                for y, q in outs:
                    if seq[t] == seq[t - 1]:
                        new.append((y + (seq[t],), q))
                    else:
                        new += [(y + (0,), q / 2), (y + (1,), q / 2)]
                outs = new
            for y, q in outs:
                key = (seq[0],) + y
                joint[key] = joint.get(key, Fraction(0)) + q
    marg = {}
    for key, q in joint.items():
        marg[key[:-1]] = marg.get(key[:-1], Fraction(0)) + q
    assert sum(joint.values()) == 1
    pf = sum(pi[s] * (K[s] if (s & 1) == 0 else 1 - K[s]) for s in range(n))
    return H(joint) - H(marg) - Decimal(pf.numerator) / Decimal(pf.denominator), pf


for (MU, ZETA), NUM in INSTANCES.items():
    val, pf = sr_quantity(MU, ZETA, NUM)
    lo = val - Decimal('1e-30')
    print(f'(mu,zeta)=({MU},{ZETA}): P(flip) = {float(pf):.12f};  rho_SR >= {lo:.12f};'
          f'  exceeds certified C <= {UPPER}: {lo > UPPER}')
