"""Referee check (2026-12-13): unequal-ball pairs and the limit functional I(b).

Inputs: uniform densities on centred balls of volumes 1 and s = exp(-b/p) in R^d,
d = 2, 3 (d = 1 is exact: p int J_s^p -> b + 2).
Checks:
 (a) p^d int J_s^p  ->  I(b) = int exp(-phi_b(x)) dx,
     phi_b(x) = E[((d/R)|x| theta_1 - b)_+], theta uniform on S^{d-1};
 (b) I(b) <= exp(b/2) K_d, i.e. Psi(b) = b/d - (2/d) log I(b) >= Psi(0);
 (c) at finite p, the best s for the ball family (minimising the ratio
     N_p(J_s)/(1 + s^{2/d}) after normalising N_p(f)=1) has p log(1/s) -> 0.
Lens volumes: standard closed forms for the intersection of two discs/balls.
Run: .venv/bin/python attempts/renyi-epi-fixed-dimension/code/referee_unequal_balls.py
"""
import mpmath as mp

mp.mp.dps = 30


def vball(d):
    return mp.pi ** (mp.mpf(d) / 2) / mp.gamma(mp.mpf(d) / 2 + 1)


def K(d):
    return mp.factorial(d) * (vball(d) / vball(d - 1)) ** d


def lens(d, r1, r2, r):
    """Volume of B(0,r1) cap B(re1,r2), r1 >= r2."""
    if r >= r1 + r2:
        return mp.mpf(0)
    if r <= r1 - r2:
        return vball(d) * r2 ** d
    if d == 2:
        a1 = r1 ** 2 * mp.acos((r * r + r1 * r1 - r2 * r2) / (2 * r * r1))
        a2 = r2 ** 2 * mp.acos((r * r + r2 * r2 - r1 * r1) / (2 * r * r2))
        a3 = mp.sqrt((-r + r1 + r2) * (r + r1 - r2) * (r - r1 + r2) * (r + r1 + r2)) / 2
        return a1 + a2 - a3
    if d == 3:
        return (mp.pi * (r1 + r2 - r) ** 2 * (r * r + 2 * r * (r1 + r2) - 3 * (r1 - r2) ** 2)) / (12 * r)
    raise ValueError


def int_Jsp(d, p, s):
    R = vball(d) ** (-mp.mpf(1) / d)
    r2 = R * s ** (mp.mpf(1) / d)
    f = lambda r: d * vball(d) * r ** (d - 1) * (lens(d, R, r2, r) / s) ** p
    brk = [0, R - r2] + [R - r2 + mp.mpf(j) / p for j in (1, 4, 16, 64)] + [R + r2]
    brk = sorted(set(x for x in brk if 0 <= x <= R + r2))
    return mp.quad(f, brk)


def phi(d, b, rho):
    R = vball(d) ** (-mp.mpf(1) / d)
    c = d / R * rho
    if d == 3:  # theta_1 uniform on [-1,1]
        return mp.quad(lambda u: max(c * u - b, 0), [-1, min(1, max(-1, b / c)) if c > 0 else 1, 1]) / 2
    if d == 2:  # theta_1 = cos(phi)
        if c <= b:
            return mp.mpf(0)
        t0 = mp.acos(b / c)
        return mp.quad(lambda t: c * mp.cos(t) - b, [0, t0]) / mp.pi


def I(d, b):
    return mp.quad(lambda r: d * vball(d) * r ** (d - 1) * mp.exp(-phi(d, b, r)), [0, 1, 5, 20, mp.inf])


def main():
    for d in (2, 3):
        print(f"\n d={d}, K_d={mp.nstr(K(d), 10)}")
        print("   b     I(b)        e^{b/2}K_d    Psi(b)-Psi(0)   p^d int J_s^p (p=1e3)  (p=1e4)")
        for b in (0, 0.5, 1, 2, 4):
            b = mp.mpf(b)
            Ib = I(d, b)
            psi = b / d - 2 / mp.mpf(d) * mp.log(Ib) + 2 / mp.mpf(d) * mp.log(K(d))
            vals = []
            for p in (1000, 10000):
                p = mp.mpf(p)
                vals.append(p ** d * int_Jsp(d, p, mp.exp(-b / p)))
            print(f"{float(b):5.2f}  {mp.nstr(Ib,10):>11} {mp.nstr(mp.exp(b/2)*K(d),10):>12}  {mp.nstr(psi,8):>12}"
                  f"   {mp.nstr(vals[0],10):>14}  {mp.nstr(vals[1],10):>12}")
        # (c) best s at finite p within the two-ball family
        print("   p    argmin_b of ratio over b in [0,3] (grid 0.05)   p*(ratio(best)-ratio(b=0))")
        for p in (100, 1000):
            p = mp.mpf(p)
            def ratio(b):
                s = mp.exp(-b / p)
                return int_Jsp(d, p, s) ** (-mp.mpf(2) / (d * (p - 1))) / (1 + s ** (mp.mpf(2) / d))
            grid = [mp.mpf(k) / 20 for k in range(0, 61)]
            vals = [ratio(b) for b in grid]
            k = min(range(len(vals)), key=lambda i: vals[i])
            print(f"{int(p):5d}   b*={float(grid[k]):.2f}   {mp.nstr(p*(vals[k]-vals[0]),6)}")


if __name__ == "__main__":
    main()
