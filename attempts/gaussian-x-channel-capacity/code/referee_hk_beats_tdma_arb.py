"""Referee: rigorous (Arb) check that Gaussian superposition HK with coded time-sharing and power
control STRICTLY beats TDMA at (alpha, P) = (0.9, 10), contradicting Claim 4 (last bullet) of
2026-12-12-claude-opus-5-5-hk-tdma-certificate.md, and (same method) at (0.5, 4), (0.5, 33), (0.5, 35).
Scheme: 4 phases, all rational powers (x,u,y,w) = (private1, common1, private2, common2), rational
probabilities; rates (a1,c1,a2,c2) are rationals; each of the 8 HK (non-unique decoding) constraints
  a1<=I1, a1+c2<=I2, a1+c1<=I3, a1+c1+c2<=I4 (rx1) and symmetric (rx2), I = E_Q[...]
is checked with Arb lower bounds, as is the average power. Usage: python referee_hk_beats_tdma_arb.py"""
from flint import arb, fmpq, ctx
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
ctx.prec = 200
A8 = [[1,0,0,0],[1,0,0,1],[1,1,0,0],[1,1,0,1],[0,0,1,0],[0,1,1,0],[0,0,1,1],[0,1,1,1]]
LN2 = arb(2).log()
def Cb(num, den):  # 0.5*log2(1+num/den), arb, num/den fmpq
    return (1 + arb(num) / arb(den)).log() / (2 * LN2)
def hk_rates(a, x, u, y, w):
    N1 = 1 + a * y; N2 = 1 + a * x
    return [Cb(x, N1), Cb(x + a * w, N1), Cb(x + u, N1), Cb(x + u + a * w, N1),
            Cb(y, N2), Cb(y + a * u, N2), Cb(y + w, N2), Cb(y + w + a * u, N2)]
def check(al, P, phases, probs):
    a = fmpq(al.numerator ** 2, al.denominator ** 2)
    phases = [tuple(fmpq(t.numerator, t.denominator) for t in ph) for ph in phases]
    probs = [fmpq(p.numerator, p.denominator) for p in probs]
    assert sum(probs) == 1 and all(p >= 0 for p in probs)
    pw1 = sum(p * (ph[0] + ph[1]) for p, ph in zip(probs, phases))
    pw2 = sum(p * (ph[2] + ph[3]) for p, ph in zip(probs, phases))
    k1 = min(fmpq(1), P / pw1); k2 = min(fmpq(1), P / pw2)   # rescale (rounded LP probabilities)
    phases = [(k1 * ph[0], k1 * ph[1], k2 * ph[2], k2 * ph[3]) for ph in phases]
    pw1 = sum(p * (ph[0] + ph[1]) for p, ph in zip(probs, phases))
    pw2 = sum(p * (ph[2] + ph[3]) for p, ph in zip(probs, phases))
    assert pw1 <= P and pw2 <= P, (pw1, pw2)
    b = [arb(0)] * 8
    for p, ph in zip(probs, phases):
        r = hk_rates(a, *ph); b = [bi + arb(p) * ri for bi, ri in zip(b, r)]
    bf = np.array([float(bi.mid()) for bi in b])
    lp = linprog(-np.ones(4), A_ub=np.array(A8, float), b_ub=bf - 1e-9, bounds=[(0, None)] * 4, method='highs')
    R = [fmpq(F(v).limit_denominator(10**12).numerator, F(v).limit_denominator(10**12).denominator) if v > 0 else fmpq(0) for v in lp.x]
    R = [max(fmpq(0), r - fmpq(1, 10**8)) for r in R]   # back off
    for row, bi in zip(A8, b):
        lhs = sum(c * r for c, r in zip(row, R))
        assert arb(lhs) < bi, ("constraint fails", row)
    tot = sum(R); tdma = Cb(2 * fmpq(P), fmpq(1))
    diff = arb(tot) - tdma
    print("alpha=%s P=%s: certified HK-TS sum >= %.7f, TDMA = %.7f, excess >= %.3e (all 8 constraints and power verified)"
          % (al, P, float(tot), float(tdma.mid()), float(diff.mid() - diff.rad())))
    assert diff > 0
    return tot
if __name__ == "__main__":
    q = F(4469, 10000); r = F(1, 2) - q
    check(F(9, 10), 10, [(0, 3, 17, 0), (0, F(15, 2), 5, F(15, 2)), (5, F(15, 2), 0, F(15, 2)), (17, 0, 0, 3)], [q, r, r, q])
    check(F(1, 2), 4, [(0, 0, F(46, 5), 0), (F(17, 5), 0, F(18, 5), 0), (F(46, 5), 0, 0, 0)], [F(2213, 10000), F(5455, 10000), F(2332, 10000)])
    check(F(1, 2), 33, [(0, F(33, 20), F(1221, 20), 0), (0, F(198, 5), F(891, 400), F(16929, 400)),
                        (F(891, 400), F(16929, 400), 0, F(198, 5)), (F(297, 5), 0, 0, F(33, 10)), (F(1221, 20), 0, 0, F(33, 20))],
          [F(4188, 10000), F(858, 10000), F(681, 10000), F(1275, 10000), F(2998, 10000)])
    check(F(1, 2), 35, [(0, F(7, 2), F(245, 4), 0), (0, F(161, 4), F(91, 40), F(1729, 40)),
                        (F(91, 40), F(1729, 40), 0, F(161, 4)), (F(119, 2), 0, 0, F(21, 4)), (F(245, 4), 0, 0, F(7, 2))],
          [F(3710, 10000), F(1329, 10000), F(1171, 10000), F(1077, 10000), F(2713, 10000)])
    # (alpha,P)=(1/2,30): attempt's Claim 4 says HK-TS equals TDMA here; it does not.
    pr = [F(0.4249045761765205).limit_denominator(10**6), F(0.04448032297629035).limit_denominator(10**6),
          F(0.04347826086956311).limit_denominator(10**6), F(0.4812060555693294).limit_denominator(10**6)]
    pr.append(1 - sum(pr))
    check(F(1, 2), 30, [(0, 0, 59, 0), (0, 1, 58, 0), (0, 39, F(43, 25), F(1032, 25)), (58, 0, 0, 1), (59, 0, 0, 0)], pr)
