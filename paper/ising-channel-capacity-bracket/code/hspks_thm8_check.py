"""Exact evaluation of Theorem 8 of Huleihel, Sabag, Permuter, Kashyap, Shamai,
"Computable upper bounds on the capacity of finite-state channels", IEEE Trans. Inf. Theory
67(9), 2021 (identical in arXiv:1911.02113v3):

    C_Ising <= min (1/4) log2( 1 / (2 a c d (1-a)) )   over (a,b,c,d) in (0,1)^4 with
        0 <= 2 d (1-c) - a^2
        0 <= a^3 - 2 (1-a) c d
        0 <= 4 b (1-c)^2 (1-d) - a^2 (1-a) c
        0 <= 32 b^2 (1-b) (1-c)^2 (1-d)^2 - a c^2 d^2 (1-a)^2          (their eq. (20)).

At the rational point below all four constraints hold strictly (checked in exact rational
arithmetic), so the minimum in Theorem 8 is at most the objective value there, which is
enclosed rigorously with the series logarithm enclosures of referee_verify_exact.py.

Usage: python3 hspks_thm8_check.py
"""
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import referee_verify_exact as rv

rv.LN2_LO, rv.LN2_HI = rv.ln2_enclosure()

a, b, c, d = F('0.68398'), F('0.874071'), F('0.64071'), F('0.79011')
cons = [
    2 * d * (1 - c) - a ** 2,
    a ** 3 - 2 * (1 - a) * c * d,
    4 * b * (1 - c) ** 2 * (1 - d) - a ** 2 * (1 - a) * c,
    32 * b ** 2 * (1 - b) * (1 - c) ** 2 * (1 - d) ** 2 - a * c ** 2 * d ** 2 * (1 - a) ** 2,
]
for i, v in enumerate(cons, 1):
    print(f'constraint {i}: value = {float(v):.6e}  strictly positive: {v > 0}')
assert all(v > 0 for v in cons) and all(0 < t < 1 for t in (a, b, c, d))

u = 2 * a * c * d * (1 - a)          # objective = -(1/4) log2 u, with 0 < u < 1
lo, hi = rv.ln_enclosure(u)          # lo <= ln u <= hi
obj_hi = (-lo) / rv.LN2_LO / 4       # >= -(1/4) log2 u
obj_lo = (-hi) / rv.LN2_HI / 4
print(f'objective (1/4)log2(1/(2acd(1-a))) in [{float(obj_lo):.12f}, {float(obj_hi):.12f}]')
up = (obj_hi.numerator * 10 ** 10 + obj_hi.denominator - 1) // obj_hi.denominator
print(f'Hence (given Theorem 8) C_Ising <= {up}e-10')
