"""Exact checks of every scalar constant used in the proofs (Python 3 stdlib only).

All arithmetic is exact (fractions.Fraction).  Upper bounds for e and lower bounds
for log-type quantities are derived from truncated series with explicit remainders.
Each check is an assertion; the script prints the checked quantities.

Notation as in the paper: r = 1 + y in [1, 9/4], L = (r + 2)/3, d = 1 - x^2/9,
c = (1 - x) d, A0 = r^2 + d^2, B0 = 2 L^2 d^2, k = 27/100.
"""
from fractions import Fraction as F
from math import factorial

# ---- e < 68/25 and 1 - 2/e < 27/100 -------------------------------------------
# e = sum_{j>=0} 1/j!; the tail after 1/5! is at most (1/6!)/(1 - 1/7).
e_upper = sum(F(1, factorial(j)) for j in range(6)) + F(1, factorial(6)) / (1 - F(1, 7))
assert e_upper < F(68, 25)
E_UP = F(68, 25)
e_lower = sum(F(1, factorial(j)) for j in range(10))  # partial sums are lower bounds
assert 1 - 2 / E_UP < F(27, 100)  # x <= 1 - 2/e < 27/100
print("e in [", float(e_lower), ",", float(e_upper), "],  1-2/e <", float(1 - 2 / E_UP))

# ---- Large-ratio regime (Lemma on r >= 9/4) -------------------------------------
r = F(9, 4)
phi = r**2 / ((1 + r)**2 * (1 + r**2))
assert phi == F(1296, 16393)
bracket = 1 + phi
assert bracket == F(17689, 16393)
large_ratio_bound = E_UP**2 / 4 * bracket
assert large_ratio_bound < F(1996, 1000)
print("large-ratio bound at r = 9/4: e^2/4 * 17689/16393 <", float(large_ratio_bound))


# polynomial identities, checked as polynomials via enough sample points
def poly_identity(f, g, degree):
    return all(f(F(t)) == g(F(t)) for t in range(degree + 2))


assert poly_identity(lambda r: (r * r + r + 1)**2,
                     lambda r: (r + 1)**2 * (r * r + 1) + r * r, 4)
assert poly_identity(lambda r: 9 * (r * r - 2 * ((r + 2) / 3)**2 + 1),
                     lambda r: (7 * r - 1) * (r - 1), 2)
# derivative sign of log(r^2/((1+r)^2(1+r^2))):  2/r - 2/(1+r) - 2r/(1+r^2)
assert poly_identity(lambda r: (r + 1) * (r * r + 1) - r * (r * r + 1) - r * r * (r + 1),
                     lambda r: 1 - r**3, 3)
print("identities (r^2+r+1)^2 = (r+1)^2(r^2+1)+r^2 and 9(r^2-2L^2+1) = (7r-1)(r-1): ok")

# ---- Gini-entropy theorem constants -------------------------------------------
assert F(1, 2) - F(1, 4) - F(1, 8) == F(1, 8)      # case q < 1/4
assert 4 * F(9, 32)**2 / 9 == F(9, 32) / 8         # A/8 > 4A^2/9 iff A < 9/32
assert F(1, 4) < F(9, 32)
assert F(3, 2) * F(2, 9)**2 == F(2, 27)
assert F(2, 27) > F(27, 100)**2                     # A >= 2/9 subcase
assert F(11, 9)**2 < F(3, 2)                        # (1 + A)^2 < 3/2 for A < 2/9
print("Gini-entropy constants: ok")

# ---- monotonicity in s: (L^2 - 1)/(4L) <= 145/816 at L = 17/12 --------------------
Lmax = (F(9, 4) + 2) / 3
assert Lmax == F(17, 12)
slope = (Lmax**2 - 1) / (4 * Lmax)
assert slope == F(145, 816)
print("max (L^2-1)/(4L) =", slope, "; 1 - slope =", 1 - slope, "=", float(1 - slope))

# ---- Proposition (quantitative near-equality) -----------------------------------
k = F(27, 100)
# Box bound for (A0 + B0) L (r + c) on y in [0, 5/4], x in [0, k]:
# A0 <= r^2 + 1, B0 <= 2 L^2, c <= 1, all increasing in r.
def box(rmax):
    L = (rmax + 2) / 3
    return (rmax**2 + 1 + 2 * L**2) * L * (rmax + 1)

assert box(F(9, 4)) < 47
assert box(1 + k) < 13
print("box bounds: full region", float(box(F(9, 4))), "< 47;  [0,k]^2", float(box(1 + k)), "< 13")
eps = F(1, 10**4)
assert 47 * 2 * eps < F(1, 100)  # forces y < k by the third certificate row
# Rows 1-2 of the certificate: P >= (1/100) (max(y,x)/k)^2 = (100/729) max^2
assert F(1, 100) / k**2 == F(100, 729)
# max^2 <= (729/100) * 13 * 2 eps  -> max <= 13.77 sqrt(eps) < 14 sqrt(eps)
assert F(729, 100) * 26 < F(1377, 100)**2 < 14**2
# Branch 2 constants
assert 2 * Lmax**2 / (1 - eps) < F(41, 10)
assert F(41, 10) * F(3, 2) == F(615, 100)  # (2/3)(r-1) < 4.1 eps  =>  r-1 < 6.15 eps
assert F(615, 100) * eps <= 14 * F(1, 100) * F(1, 100)  # 6.15 eps <= 14 sqrt(eps) at sqrt(eps) <= 1/100
assert F(41, 10) / 2 < 3  # s - r < 2.05 eps and b - 1 < 2.05 eps, both < 3 eps
# eta_X <= x^2/9 + log(s d / r) <= (196/9 + 2*816/671) eps < 25 eps
assert F(196, 9) + 2 * F(816, 671) < 25
# s <= (1 + 14 sqrt(eps)) / (1 - 25 eps) with sqrt(eps) = 1/100
s_up = (1 + F(14, 100)) / (1 - 25 * eps)
assert s_up**2 + 1 < F(231, 100)
# e^{2 eps} - 1 <= 2 eps e^{2 eps} <= 2 eps * (1 + 4 eps) for eps <= 1e-4
assert F(231, 100) * 2 * (1 + 4 * eps) < 5
print("near-equality constants: ok (max <= 13.77 sqrt(eps), eta_X < 25 eps, b^2 - 1 < 5 eps)")
print("ALL SCALAR CHECKS PASSED")
