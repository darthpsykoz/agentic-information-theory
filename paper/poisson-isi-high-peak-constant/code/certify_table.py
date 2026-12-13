"""Certified table of the high-peak constants for taps (p0, p1) = (1, p1), 0 < p1 <= 1.

Uses the directed-rounding Collatz-Wielandt enclosure of rho(1, p1) implemented in
referee_rho_enclosure.py (function enclose_rho) and prints, rounded outward to 6 decimals,
  rho(1,p1),
  kappa = log(max(p0,p1) rho) - (1/2) log(2 pi e)            = log rho - (1/2) log(2 pi e),
  D1    = (1/2) log max(p0,p1) - (1/2) log(pi e / 2) - kappa = log(2 / rho),
  D2    = (1/2) log(p0 + p1)   - (1/2) log(pi e / 2) - kappa = log(2 / rho) + (1/2) log(1 + p1).
All post-processing is done in mpmath interval arithmetic; p1 is taken from its decimal string.

Usage (from this directory):  python3 -I certify_table.py N GRADE [p1 ...]
Paper table: python3 -I certify_table.py 8000 3   (about 30 s; needs numpy and mpmath)
"""
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpmath import iv, mpf  # noqa: E402
from referee_rho_enclosure import enclose_rho, fmt_dn, fmt_up  # noqa: E402

if __name__ == "__main__":
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    grade = float(sys.argv[2]) if len(sys.argv) > 2 else 3.0
    p1list = sys.argv[3:] or ["0.1", "0.25", "0.5", "0.75", "1"]
    iv.prec = 100
    half_log_2pie = iv.log(2 * iv.pi * iv.e) / 2
    print(f"p0 = 1, N = {N}, mesh x_i = (i/N)^{grade}; all bounds rounded outward to 6 decimals")
    print("p1 | rho | kappa | D1 | D2")
    for p1s in p1list:
        lo, hi = enclose_rho(p1s, N, grade)
        R = iv.mpf([mpf(lo), mpf(hi)])
        P1 = iv.mpf(p1s)
        kap = iv.log(R) - half_log_2pie
        D1 = iv.log(2 / R)
        D2 = D1 + iv.log(1 + P1) / 2
        print(f"{p1s} | [{fmt_dn(lo)}, {fmt_up(hi)}] | [{fmt_dn(kap)}, {fmt_up(kap)}] | "
              f"[{fmt_dn(D1)}, {fmt_up(D1)}] | [{fmt_dn(D2)}, {fmt_up(D2)}]")
