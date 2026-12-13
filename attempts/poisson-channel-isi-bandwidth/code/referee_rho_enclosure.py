"""Referee re-certification (independent implementation) of the Perron root
    rho(p0,p1) = spectral radius of (Kf)(x) = int_0^1 (p0 y + p1 x)^(-1/2) f(y) dy  on [0,1].

Written from scratch by the referee; shares no code with rho_cert.py.

Rigour argument (Collatz-Wielandt for the infinite-dimensional operator):
  * phi > 0 a.e., integrable, with K^T phi = rho phi (Jentzsch/Krein-Rutman, both taps > 0).
  * For ANY step function f > 0 on a partition 0 = x_0 < ... < x_N = 1:
        Kf <= s f  everywhere  =>  rho <phi,f> = <phi,Kf> <= s <phi,f>  =>  rho <= s,
    and symmetrically for >=.  The partition and f are arbitrary floats, so they need
    not be accurate; only the evaluation of Kf must be enclosed.
  * (Kf)(x) is nonincreasing in x (kernel decreasing in x, f >= 0), hence on cell i
        Kf(x_{i+1})/f_i <= Kf(x)/f_i <= Kf(x_i)/f_i.
  * Scaling: rho(p0,p1) = p0^(-1/2) rho(1, p1/p0); we take p0 = 1.

Floating-point enclosure: IEEE-754 +,-,*,/,sqrt are correctly rounded, so after each
operation the exact result lies within [nextafter(r,-inf), nextafter(r,+inf)]; we widen
after every operation.  The cell integral is evaluated in the cancellation-free form
    int_a^b (y+c)^(-1/2) dy = 2 (b-a) / (sqrt(b+c) + sqrt(a+c)),
which is decreasing in c, so an upper (lower) bound uses a lower (upper) enclosure of
c = p1 x.  Sums of positive terms use the recursive-summation bound
    |fl(sum) - sum| <= gamma_N sum|a_i|,  gamma_N = N u / (1 - N u), u = 2^-53,
which also covers numpy's pairwise summation.  p1 given as a decimal string is enclosed
by the two neighbouring doubles.  Final logs are done in mpmath interval arithmetic.

Usage:  python referee_rho_enclosure.py N GRADE  [p1 ...]
"""
import sys
from fractions import Fraction
import numpy as np
from mpmath import iv, mpf, floor as mfloor, ceil as mceil

UP = np.inf
DN = -np.inf
U = 2.0 ** -53


def up(v):
    return np.nextafter(v, UP)


def dn(v):
    return np.nextafter(v, DN)


def enclose_decimal(s):
    """Two doubles lo <= s <= hi for a decimal string s."""
    q = Fraction(s)
    d = float(q)
    lo = d if Fraction(d) <= q else float(np.nextafter(d, DN))
    hi = d if Fraction(d) >= q else float(np.nextafter(d, UP))
    assert Fraction(lo) <= q <= Fraction(hi)
    return lo, hi


def float_perron(x, p1):
    """Heuristic Perron vector of the cell-averaged operator (accuracy irrelevant for rigour)."""
    mid = 0.5 * (x[:-1] + x[1:])
    c = p1 * mid[:, None]
    M = 2.0 * (x[None, 1:] - x[None, :-1]) / (np.sqrt(x[None, 1:] + c) + np.sqrt(x[None, :-1] + c))
    f = np.ones(len(mid))
    for _ in range(3000):
        g = M @ f
        g /= g.max()
        if np.max(np.abs(g - f)) < 1e-15:
            return g
        f = g
    return f


def Kf_bounds(x, f, p1lo, p1hi, chunk=256):
    """Rigorous [lo, hi] for (Kf)(x_i), i = 0..N, f a step function on the partition x."""
    N = len(f)
    a = x[:-1][None, :]
    b = x[1:][None, :]
    width_hi = up(b - a)
    width_lo = dn(b - a)
    lo_all = np.empty(N + 1)
    hi_all = np.empty(N + 1)
    gam = 1.01 * N * U / (1 - N * U)
    for s in range(0, N + 1, chunk):
        xe = x[s:s + chunk][:, None]
        c_lo = dn(p1lo * xe)            # c = p1 x >= c_lo
        c_lo = np.maximum(c_lo, 0.0)
        c_hi = up(p1hi * xe)            # c <= c_hi
        # upper bound of the cell integral: use c_lo (integral decreasing in c)
        r1 = dn(np.sqrt(np.maximum(dn(b + c_lo), 0.0)))
        r0 = dn(np.sqrt(np.maximum(dn(a + c_lo), 0.0)))
        den_lo = np.maximum(r1, 0.0) + np.maximum(r0, 0.0)
        den_lo = dn(den_lo)
        assert np.all(den_lo > 0)
        t_hi = up(2.0 * up(width_hi / den_lo))
        den_hi = up(up(np.sqrt(up(b + c_hi))) + up(np.sqrt(up(a + c_hi))))
        t_lo = np.maximum(dn(2.0 * dn(width_lo / den_hi)), 0.0)
        prod_hi = up(f[None, :] * t_hi)
        prod_lo = dn(f[None, :] * t_lo)
        s_hi = prod_hi.sum(axis=1)
        s_lo = prod_lo.sum(axis=1)
        hi_all[s:s + chunk] = up(up(s_hi + up(gam * s_hi)) * (1 + 4 * U))
        lo_all[s:s + chunk] = dn(dn(s_lo - up(gam * s_lo)) * (1 - 4 * U))
    return lo_all, hi_all


def enclose_rho(p1s, N, grade):
    p1lo, p1hi = enclose_decimal(p1s)
    x = (np.arange(N + 1, dtype=float) / N) ** grade
    x[0], x[-1] = 0.0, 1.0
    assert np.all(np.diff(x) > 0)
    f = float_perron(x, 0.5 * (p1lo + p1hi))
    assert np.all(f > 0)
    lo, hi = Kf_bounds(x, f, p1lo, p1hi)
    rho_hi = np.max(up(hi[:-1] / f))      # Kf(x_i)/f_i on cell i
    rho_lo = np.min(dn(lo[1:] / f))       # Kf(x_{i+1})/f_i on cell i
    return float(rho_lo), float(rho_hi)


def _lo(v):
    return mpf(v.a) if hasattr(v, "a") else mpf(v)


def _hi(v):
    return mpf(v.b) if hasattr(v, "b") else mpf(v)


def fmt_dn(v, d=6):
    q = mfloor(_lo(v) * 10**d)
    return f"{int(q) / 10**d:.{d}f}"


def fmt_up(v, d=6):
    q = mceil(_hi(v) * 10**d)
    return f"{int(q) / 10**d:.{d}f}"


if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    grade = float(sys.argv[2]) if len(sys.argv) > 2 else 3.0
    p1list = sys.argv[3:] or ["0.1", "0.25", "0.5", "0.75", "1"]
    iv.prec = 100
    half_log_2pie = iv.log(2 * iv.pi * iv.e) / 2
    print(f"p0 = 1, N = {N}, mesh x_i = (i/N)^{grade}; outward-rounded to 6 decimals")
    print("p1 | rho | kappa = log(rho) - 0.5 log(2 pi e) | D1 = log(2/rho)")
    for p1s in p1list:
        lo, hi = enclose_rho(p1s, N, grade)
        R = iv.mpf([mpf(lo), mpf(hi)])
        kap = iv.log(R) - half_log_2pie
        D1 = iv.log(2 / R)
        print(f"{p1s} | [{fmt_dn(lo)}, {fmt_up(hi)}] | [{fmt_dn(kap)}, {fmt_up(kap)}] | "
              f"[{fmt_dn(D1)}, {fmt_up(D1)}]")
