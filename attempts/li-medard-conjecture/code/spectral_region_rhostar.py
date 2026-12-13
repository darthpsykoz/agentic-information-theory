"""Boundary of the Lean-verified Li-Medard region (LiMedardSpectralRegion.statement_on_region).

The region is  rho*(q-1)*alpha^(q-2) <= q*((1-alpha)^(q-1) - alpha^(q-1)),  rho = 1-2*alpha,
equivalently  q*(x^(q-1)-1) >= (q-1)*(x-1)  with  x = (1-alpha)/alpha = (1+rho)/(1-rho).
For each q in (1,2) the admissible rho form an interval (0, rho*(q)].  We print rho*(q) by
bisection (double precision; floating point, for orientation only -- the Lean theorem takes the
inequality itself as hypothesis, and the q = 3/2 corollary rho <= 3/5 is proved exactly in Lean).

Second part: a floating-point sanity check of the pointwise AM-GM coupling bound
  t^q <= s^q + q s^(q-1)(t-s) + (q-1) s^(q-2) (t-s)^2   (s>0, t>=0, 1<q<=2)
on a grid, and of the region theorem for Maj3 and all balanced f on n=3 at sampled points.

Run:  python3 spectral_region_rhostar.py     (about 1 s)
"""
from itertools import combinations, product



def F(rho, q):
    x = (1 + rho) / (1 - rho)
    return q * (x ** (q - 1) - 1) - (q - 1) * (x - 1)


def rhostar(q):
    lo, hi = 1e-12, 1 - 1e-15
    for _ in range(100):
        mid = (lo + hi) / 2
        if F(mid, q) >= 0:
            lo = mid
        else:
            hi = mid
    return lo


print("q        rho*(q)        alpha*(q)=(1-rho*)/2")
for q in ["1.01", "1.05", "1.1", "1.2", "1.3", "1.36", "1.4", "1.5", "1.6", "1.7", "1.75",
          "1.8", "1.9", "1.95"]:
    r = rhostar(float(q))
    print(f"{q:6s}  {r:.10f}   {(1 - r) / 2:.10f}")

# pointwise bound
worst = 1.0
for qi in range(1, 101):
    q = 1 + qi / 100
    for si in range(1, 100):
        s = si / 100
        for ti in range(0, 201):
            t = ti / 200
            rhs = s ** q + q * s ** (q - 1) * (t - s) + (q - 1) * s ** (q - 2) * (t - s) ** 2
            worst = min(worst, rhs - t ** q)
print("min over grid of RHS - t^q (pointwise AM-GM bound):", worst)


# n = 3 exhaustive check inside the region
def moment(f, n, a, q):
    pts = list(product([0, 1], repeat=n))
    tot = 0.0
    for y in pts:
        t = 0.0
        for x in pts:
            if f[x]:
                w = 1.0
                for i in range(n):
                    w *= (1 - a) if x[i] == y[i] else a
                t += w
        tot += t ** q
    return tot / 2 ** n


n = 3
pts = list(product([0, 1], repeat=n))
worst = -1.0
for q in [1.1, 1.3, 1.5, 1.75, 1.9]:
    r = rhostar(q)
    for rho in [r * k / 4 for k in range(1, 5)]:
        a = (1 - rho) / 2
        rhs = (a ** q + (1 - a) ** q) / 2
        for ones in combinations(pts, 4):
            f = {x: (x in ones) for x in pts}
            worst = max(worst, moment(f, n, a, q) - rhs)
print("n=3, all 70 balanced f, 20 (q,rho) points inside the region: max(LHS-RHS) =", worst)
