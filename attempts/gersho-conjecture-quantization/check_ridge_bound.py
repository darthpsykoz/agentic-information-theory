"""Exact checks for 2026-12-14-codex-scheduled.md. Run with plain python3."""

from fractions import Fraction as Q
from math import comb, factorial, isqrt

# Each interval ends just before the next start. The last one is unbounded.
STARTS = (3, 4, 5, 6, 8, 10, 13, 17, 22, 28, 43, 65, 131, 263)
K = 16
M = Q(71, 100)
S = Q(9, 10)


def h_series(d, z):
    """Partial sum P_d(z) and its derivative, z = 1-a^2."""
    p, dp = Q(1), Q(0)
    for k in range(1, K + 1):
        coeff = Q(comb(2*k, k), 4**k) * Q(d-1, d-1+2*k)
        p += coeff * z**k
        dp += k * coeff * z**(k-1)
    return p, dp


def sqrt_down(x):
    scale = 10**10
    return Q(isqrt(x.numerator * scale**2 // x.denominator), scale)


def check_block(lo, hi):
    """Prove both cutoff tests throughout the indicated dimension range."""
    c = Q(3, 5) if lo <= 4 else Q(19, 25)
    numerator_sq = Q(3, 4) * (1 + Q(1, 2*lo+1))**lo
    if hi is None:
        # H_d(b) <= 1/b. Bound exp(c/2) from above by a geometric tail.
        x = c/2
        exp_upper = sum(x**k / factorial(k) for k in range(10))
        exp_upper += x**10 / factorial(10) / (1 - x/11)
        ratio = sqrt_down(numerator_sq * Q(3, 4)) / exp_upper
        q = Q(1)
    else:
        z = Q(1, 4)
        h_upper = h_series(hi, z)[0] + z**(K+1)/(1-z)
        ratio = sqrt_down(numerator_sq / (1+c/hi)**hi) / h_upper
        q = (hi+c)/(hi+1)
    # ratio <= tau_d / R^d, q >= (d+c)/(d+1).
    assert ratio > 0
    gap = (1-M)*(1-c/2) - M*q*(1-M*M)
    gap += ratio * (h_series(lo, 1-M*M)[0] - 1)
    assert gap > Q(1, 250), (lo, hi, "obtuse triangle")

    # Lower quadratic about S for the scaled flux on a >= b > .86.
    p, dp = h_series(lo, 1-S*S)
    const = S*(c/2 - 1 - q*(1-S*S)) + ratio*p
    linear = c/2 - 1 - q*(1-3*S*S) - 2*S*ratio*dp
    quadratic = q*(2*S + Q(86, 100)) - ratio*dp
    assert quadratic > 0
    assert const - linear**2/(4*quadratic) > Q(7, 10000), (lo, hi, "cutoff")


def atan_bounds(x):
    # Even term count ends in a subtraction.
    low = sum((-1)**k * x**(2*k+1)/(2*k+1) for k in range(16))
    return low, low + x**33/33


def check_numbers():
    a, b = atan_bounds(Q(1, 5))
    c, d = atan_bounds(Q(1, 239))
    pi_lo, pi_hi = 16*a-4*d, 16*b-4*c  # Machin's identity
    root = sqrt_down(Q(3, 4))
    # Hand-check inequalities for d=3, using b > .866.
    b0 = Q(866, 1000)
    assert b0**2 < Q(3, 4)
    assert (b0*(1+b0)/2)**2 * Q(20, 21)**3 > Q(9, 16)

    def flux(a):
        return a*(9*a*a - 16)/10 + Q(3, 2)/(1+a)

    s = Q(87, 100)
    slope = (27*s*s-16)/10 - Q(3, 2)/(1+s)**2
    assert flux(M) > Q(6, 100) > flux(Q(1))
    assert flux(s) > Q(2, 1000) and 0 < slope < Q(2, 100)

    # Enclose the three-dimensional constant and the fraction of the gap.
    root_hi = root + Q(1, 10**10)
    g = Q(7763070267, 10**11)
    assert g**3 < Q(7, 40)**3 * (Q(3, 2)/(pi_hi*root_hi*(1+root_hi)))**2
    assert Q(7, 40)**3 * (Q(3, 2)/(pi_lo*root*(1+root)))**2 < (g+Q(2, 10**11))**3
    sphere_hi, bcc_hi = Q(76966947, 10**9), Q(78543282, 10**9)
    assert Q(1, 125)*(Q(3, 4)/pi_lo)**2 < sphere_hi**3
    assert Q(19, 192)**3/2 < bcc_hi**3
    assert g > Q(421, 1000)*bcc_hi + Q(579, 1000)*sphere_hi
    # log(4/3) = 2 atanh(1/7).
    assert 4*sum(Q(1, (2*k+1)*7**(2*k+1)) for k in range(5))-Q(1, 2) > Q(75364, 10**6)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    for i, lo in enumerate(STARTS):
        check_block(lo, STARTS[i+1]-1 if i+1 < len(STARTS) else None)
    print(f"Both cutoff tests passed in {len(STARTS)} blocks covering d >= 3.")
    check_numbers()
    print("0.07763070267 < lower bound < 0.07763070269. Gap closed > 42.1%.")
    print("Asymptotic relative gain coefficient > 0.075364.")
