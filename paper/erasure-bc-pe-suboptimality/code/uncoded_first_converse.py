#!/usr/bin/env python3
"""
LABELS: receiver i in this script (0-based) is receiver i+1 in the paper.
Exact evaluation of the uncoded-first converse functional Psi(R) = T1(R) + T2(R) of Theorem 3
at the critical vertex R* (standard library only).

Psi(R) = sum_i R_i / p(U)
       + p12/(D p2) * c2 + p13/(D p3) * c3 + (b10 + b12 + b13 + max(Phi1, Phi2)) / D,
with q_{i|S} = Pr[R = S] R_i / p(U) the Phase-1 queue rates and
  c2 = (1 - p2/p(U)) R2,  c3 = (1 - p3/p(U)) R3,
  b10 = q_{1|{0}},  b12 = q_{1|{2}} + q_{1|{0,2}},  b13 = q_{1|{3}} + q_{1|{0,3}},
  a01 = q_{0|{1}},  a02 = q_{0|{2}},  a03 = q_{0|{3}},
  Phi1 = p123/p0123 a01 + p1/p013 a02 + p1 p123/(p13 p0123) a03,
  Phi2 = p123/p0123 a01 + p1 p123/(p12 p0123) a02 + p1/p012 a03.
Theorem 3: every rate vector achievable by uncoded-first codes satisfies Psi(R) <= 1.  Since Psi is
positively homogeneous, t R* is not achievable by such codes when t > 1/Psi(R*).
"""
from fractions import Fraction as F
from decimal import ROUND_FLOOR, ROUND_CEILING
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import pe_dual_certificate as m


def psi(L, R):
    p = lambda *S: L.p(S)
    P = p(0, 1, 2, 3)
    q = lambda i, S: L.exact(S) * R[i] / P
    D = p(1, 2) + p(1, 3)
    c2 = (1 - p(2) / P) * R[2]
    c3 = (1 - p(3) / P) * R[3]
    b10 = q(1, {0}); b12 = q(1, {2}) + q(1, {0, 2}); b13 = q(1, {3}) + q(1, {0, 3})
    a01, a02, a03 = q(0, {1}), q(0, {2}), q(0, {3})
    Phi1 = p(1, 2, 3) / P * a01 + p(1) / p(0, 1, 3) * a02 + p(1) * p(1, 2, 3) / (p(1, 3) * P) * a03
    Phi2 = p(1, 2, 3) / P * a01 + p(1) * p(1, 2, 3) / (p(1, 2) * P) * a02 + p(1) / p(0, 1, 2) * a03
    T1 = sum(R) / P
    T2 = p(1, 2) / (D * p(2)) * c2 + p(1, 3) / (D * p(3)) * c3 + (b10 + b12 + b13 + max(Phi1, Phi2)) / D
    return T1 + T2


def main():
    for eps in ([F(1, 4), F(9, 10), F(97, 100), F(98, 100)], [F(1, 2), F(19, 20), F(98, 100), F(99, 100)],
                [F(4, 5), F(99, 100), F(499, 500), F(499, 500)], [F(1, 5), F(2, 5), F(3, 5), F(4, 5)]):
        L = m.Law(m.law_indep(eps))
        R = m.rstar(L)
        v = psi(L, R)
        print(f"eps = {[str(x) for x in eps]}: Psi(R*) = {m.dec(v, 10, ROUND_FLOOR)} (rounded down);"
              f"  uncoded-first threshold 1/Psi <= {m.dec(1 / v, 6, ROUND_CEILING)};"
              f"  deficiency >= {m.dec((1 - 1 / v) * 100, 4, ROUND_FLOOR)} %")
    L = m.Law(m.law_indep([F(1, 4), F(9, 10), F(97, 100), F(98, 100)]))
    assert psi(L, m.rstar(L)) > 1
    L2 = m.Law(m.law_indep([F(4, 5), F(99, 100), F(499, 500), F(499, 500)]))
    assert psi(L2, m.rstar(L2)) > 1
    print("Psi(R*) > 1 at eps = (1/4, 9/10, 97/100, 98/100) and (4/5, 99/100, 499/500, 499/500): EXACT")


if __name__ == "__main__":
    main()
