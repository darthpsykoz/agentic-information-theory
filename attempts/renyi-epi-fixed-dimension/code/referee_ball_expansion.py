"""Referee check (2026-12-13): two-term expansion of the equal-ball ratio.

For f = g = uniform density on the centred unit-volume ball in R^d, compute
  C_p = N_p(f*f) / (2 N_p(f)) = (1/2) (int J_1^p)^(-2/(d(p-1)))
by high-precision quadrature (mpmath, 40 digits), and compare
  p^d int J_1^p              with  K_d = d! (v_d/v_{d-1})^d,
  p (C_p - 1/2) - log p      with  -(1/d) log K_d.
Profiles in the variable t = r/(2R) in [0,1] (R = ball radius):
  d=1: J = 1 - t,                        int J^p = 2   int_0^1 J^p dt
  d=2: J = (2/pi)(acos t - t sqrt(1-t^2)), int J^p = 8   int_0^1 t J^p dt
  d=3: J = 1 - 3t/2 + t^3/2,             int J^p = 24  int_0^1 t^2 J^p dt
The d=2 and d=3 profiles and prefactors are re-derived independently of the
target attempt: (2R)^d v_d * d = d 2^d, and the lens formulas are standard.
Run: .venv/bin/python attempts/renyi-epi-fixed-dimension/code/referee_ball_expansion.py
"""
import mpmath as mp

mp.mp.dps = 40

PROF = {
    1: (lambda t: 1 - t, 2, 0),
    2: (lambda t: (2 / mp.pi) * (mp.acos(t) - t * mp.sqrt(1 - t * t)), 8, 1),
    3: (lambda t: 1 - mp.mpf(3) / 2 * t + t ** 3 / 2, 24, 2),
}


def vball(d):
    return mp.pi ** (mp.mpf(d) / 2) / mp.gamma(mp.mpf(d) / 2 + 1)


def K(d):
    return mp.factorial(d) * (vball(d) / vball(d - 1)) ** d


def int_Jp(d, p):
    J, c, k = PROF[d]
    # split near 0 where the integrand concentrates on scale 1/p
    pts = [0] + [mp.mpf(j) / p for j in (1, 4, 16, 64) if mp.mpf(j) / p < 1] + [1]
    return c * mp.quad(lambda t: t ** k * J(t) ** p, pts)


def main():
    # sanity: profiles integrate to 1 (unit-mass convolution) -> int J dx = 1
    for d in (1, 2, 3):
        print(f"d={d}: int J_1 dx = {mp.nstr(int_Jp(d, 1), 15)} (should be 1);"
              f" K_d = {mp.nstr(K(d), 15)}")
    print("K_2 = pi^2/2 =", mp.nstr(mp.pi ** 2 / 2, 15), "; K_3 = 128/9 =", mp.nstr(mp.mpf(128) / 9, 15))
    for d in (1, 2, 3):
        print(f"\n d={d}")
        print("        p   p^d int J^p / K_d    p(C_p-1/2)-log p+log(K_d)/d    p*[...]")
        for p in (10, 100, 1000, 10000, 100000):
            p = mp.mpf(p)
            I = int_Jp(d, p)
            Cp = mp.mpf(1) / 2 * I ** (-mp.mpf(2) / (d * (p - 1)))
            resid = p * (Cp - mp.mpf(1) / 2) - mp.log(p) + mp.log(K(d)) / d
            print(f"{int(p):9d}   {mp.nstr(p**d*I/K(d), 12):>16}   {mp.nstr(resid, 12):>22}   {mp.nstr(p*resid/mp.log(p)**2, 8):>12}")


if __name__ == "__main__":
    main()
