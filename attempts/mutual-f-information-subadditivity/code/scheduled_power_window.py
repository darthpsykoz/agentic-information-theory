"""Exact bounds for the power-information proof. Python 3, no packages."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def log_unit(x):
    # 1 <= x <= 2. Bound the positive tail by a geometric series.
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    s = sum(2 * t**k / k for k in range(1, 25, 2))
    return s, s + 2 * t**25 / (25 * (1 - t*t))


LOG2 = log_unit(Q(2))
SCALE = 10**13


def rounded(x, upper):
    a = x * SCALE
    return Q(-(-a // 1) if upper else a // 1, SCALE)


def power(x, exponent, upper):
    """One-sided x^exponent, x >= 1, exponent positive."""
    assert x >= 1 and exponent > 0
    shift = 0
    while x >= 2:
        x /= 2
        shift += 1
    z = rounded((log_unit(x)[upper] + shift * LOG2[upper]) * exponent / 32, upper)
    assert 0 <= z <= 1
    s = sum(z**j / factorial(j) for j in range(15))
    if upper:
        s += z**15 / factorial(15) / (1 - z/16)
    return rounded(rounded(s, upper)**32, upper)


lo, hi = Q("0.381966"), Q("0.381967")
assert lo < (1-lo)**2 and hi > (1-hi)**2
assert power(Q(7) / Q(".382"), Q(".382"), True) < 1 / Q(".329")
assert 2 * LOG2[0] > Q("1.386")
assert (1 - (power(Q(4), lo, False)-1)/(3*hi))/lo < Q("1.025")
assert power(Q(1024), lo, False) > 14
assert power(Q(1024), hi, True) < 15

# B(4)/q using the first four positive terms of the exponential.
# Coefficients of degrees 1,3,4 are negative. Check the derivative
# with only its constant and positive linear terms retained.
b = Q("1.386")
terms = [b**i / factorial(i) for i in range(1, 5)]
poly = [4*x - 3*y for x, y in zip(terms+[0], [0]+terms)]
poly[0] -= 3
poly[1] -= 9
poly[2] += 9
assert poly[3] < 0 and poly[4] < 0 and poly[2] > 0
assert poly[1] + 2*poly[2]*hi < 0
assert sum(a*hi**j for j, a in enumerate(poly)) > Q(".08")

# At the golden endpoint, enclose J/V on [4,1024]. V and r
# increase in c. Grid points are rounded up to millionths.
left = Q(4)
cells = 0
while left < 1024:
    right = Q(-(-(left * 1010000) // 1), 1000000)
    v_lower = left - 1 - (power(left, hi, True)-1)/lo
    r_upper = 1 - (power(right, lo, False)-1)/(hi*(right-1))
    assert v_lower > 0 and 0 < r_upper < 1
    for divisor, delta in ((Q(4, 3), Q(0)), (Q(2), Q(1, 8))):
        h = (1-r_upper)/divisor
        length = r_upper - delta*h
        assert length > 0
        j_upper = h*(power(1+length/h, 1/lo, True)-1) - length/hi
        assert j_upper < Q(".94") * v_lower
    cells += 1
    left = right
print(f"Scalar bounds passed, {cells} cells, {2*cells} ratios below 0.94.")

# Independent regression checks on the univariate coefficients and
# stationary cases. Choose perfect powers so every expression is rational.
grid = [Q(1, 8), Q(1, 2), Q(9, 10), Q(10, 9), Q(2), Q(8)]
count = 0
for i, n in [(5, 8), (2, 3), (3, 4), (9, 10)]:
    p = Q(i, n)
    q = 1-p
    for base in grid:
        c, cq = base**n, base**(n-i)
        d, u = c-1, cq-1
        v, U = q*d-u, 1+p*d
        k = p*p*u-p*q*v
        for root_a in grid:
            a, ap, aq = root_a**n, root_a**i, root_a**(n-i)
            x, da = a-1, p*a+q-ap
            for root_b in grid:
                b, bp = root_b**n, root_b**i
                y, db = b-1, p*b+q-bp
                H = da*db + v*(da+db) + u*(ap-1)*(bp-1)-k*x*y
                assert H > 0
                z, w = x/da, y/db
                assert H/(da*db) == cq-p*u*(z+w)+v*(1/da+1/db+p*q*z*w)
                linear = p*(q*U+(p+v-p*q*d)*b-bp)
                constant = q*(q*c+v+p*q*d+p*U*b-c*bp)
                assert H == a*linear + constant - ap*(p*b+q*c-cq*bp)
                if a == b:
                    L = 2*da+p*q*x*x
                    assert H == da*da+v*L+u*(da*da-2*p*x*da)
                if a*b == 1:
                    L = da+db+p*q*x*y
                    assert H == da*db+q*d*L
                    assert da*db-q*L == p*(q*q*(a+b-2)-(aq+1/aq-2))
                count += 1
print(f"Pointwise rational regression checks passed on {count} triples.")
