"""Exact bounds for R(n,k) - k*C(n/k). See the finite check in the attempt."""
from fractions import Fraction as F
from math import comb


def h_bounds(n, a):
    # h_n(a) = (1 - (1-a/n)^n)/a, with n=None for the Poisson limit.
    # Enclose h and -h' by consecutive alternating partial sums.
    term, h, slope = F(1), F(1), F(0)
    for i in range(1, 9):
        term *= -a / (i + 1) * (1 if n is None else 1 - F(i, n))
        old_h, old_slope = h, slope
        h += term
        slope -= i * term / a
    return old_h, h, slope, old_slope


def check(n, d, j, lower, upper):
    # k=d*2**j. W=log(k/d). Atanh series with geometric tail.
    log2 = sum(F(2, (2*i + 1) * 3**(2*i + 1)) for i in range(22))
    w_low = j * log2
    w_high = w_low + j * F(2, 45 * 3**45) * F(9, 8)
    a = F(n, d)
    tiny = F(1, 10**30)
    assert 100 <= n <= 10000 and F(1, 10**6) < a < F(1, 100)
    assert j >= 1000 and d <= 10**9 and 2*n*n * tiny < 1
    # 1/k, m, b=-log(1-m*h), 1/(k-1) are all < tiny.
    t_low, t_high = w_low + a - tiny, w_high + a
    h0, h1, _, _ = h_bounds(None, a)
    # For 1/10 <= x <= n, log(x/a) <= log(d) < 30.
    assert d < 2**30
    assert t_low * (h0 - h_bounds(n, F(1, 10))[1]) > 30
    # Geometric floor k^-2 * 2^(-y-1) covers scalar x >= n.
    assert 2 * (w_high + 30) + 1 + n < n * (h0 * t_low - 1)

    def penalty(size):
        lo, hi, slope_lo, slope_hi = h_bounds(size, a)
        t1, t2 = a * t_low * slope_lo, a * t_high * slope_hi
        assert 0 < t1 <= t2
        err = max(abs(t1 - 1), abs(t2 - 1))
        assert err < F(1, 20) and t_high*a/60 < F(1, 20)
        # Outside u<=2 the log penalty absorbs the linear error.
        # For u<=2 the quadratic penalty is at least (u-1)^2/5.
        tangent = F(5, 4) * err**2
        return n * (t_high * (hi - h0) + tangent)

    # Expected number of occupied cells, using Bonferroni through order four.
    occupied = sum((-1)**(i+1) * F(comb(n, i), d**(i-1)) for i in range(1, 5))
    assert occupied > 1
    r_lower = occupied * w_low + occupied * (occupied - 1) / (2*d) - n*n*tiny
    binary_upper = n * (h1 + tiny - 1 + h1 * t_high)
    gap_low = r_lower - binary_upper - penalty(None) - tiny
    gap_high = penalty(n)
    assert lower <= gap_low <= gap_high <= upper
    print(f"n={n}, k={d} * 2^{j}: {lower} <= R - k*C <= {upper} nats")


if __name__ == "__main__":
    check(100, 50000, 1445, F(99, 100), F(102, 100))
    check(1000, 5000000, 14429, F(999, 1000), F(1002, 1000))
    check(10000, 500000000, 144271, F(9999, 10000), F(10002, 10000))
