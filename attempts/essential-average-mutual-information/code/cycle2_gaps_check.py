"""Verification for cycle2_gaps_close.md: Gap A expansion identity,
LB<=Dk', Gap B two-bad bracket scan, Dec 7 scalar Claim 1 F''
identity, rational atanh log enclosures (psi(0.09) + iprime_bc
tail logs). Seed 42."""
import math, random
from fractions import Fraction as Fr

b = 5907 / 10000
delta = 9 / 20000


def B(x, r):
    if x == 0:
        return r
    return x * math.log(x / r) - x + r


def G(s, r):
    a = (1 - b) / 2 + b * s
    return a * B(r, s) + (1 - a) * B(1 - r, 1 - s) - (r - s) ** 2


def f(p, q):
    return (q - p) ** 2 / 3 - (2 * b / 3) * p * B(q, p) + delta * B(q, p)


def gE(P, q2, p, q):
    return f(p, q) + G(P + p, q2 + q) / 3


def Rk(k, P, q2, e, m):
    S = P - q2 + e
    return f(P, q2) + k * gE(P, q2, m / k, (m + S) / k) - 0.000681 * e * e


def Dprime_direct(k, P, q2, e, m):
    return Rk(k, P, q2, e, m) - Rk(3, P, q2, e, 1 - P - e)


def Dprime_expansion(k, P, q2, e, m):
    mp = 1 - P - e
    S = 1 - q2 - mp
    A = lambda x: S * S / 3 - (2 * b / 3) * x * B(x + S, x)
    return (A(m) / k - A(mp) / 3
            + delta * (B(m + S, m) - B(1 - q2, mp))
            + (k / 3) * G(P + m / k, q2 + (m + S) / k)
            - G(P + mp / 3, (1 + 2 * q2) / 3))


def LB(k, P, q2, mp):
    alpha, beta = (2 / 9, 4 * b / 9) if k == 1 else (1 / 18, b / 9)
    S = 1 - q2 - mp
    return alpha * S * S - beta * mp * B(1 - q2, mp) - G(P + mp / 3, (1 + 2 * q2) / 3)


random.seed(42)
maxerr = 0.0
min_gap = {1: 9e9, 2: 9e9}
min_D = {1: 9e9, 2: 9e9}
for i in range(200000):
    P = random.uniform(0.031, 0.47)
    q2 = random.uniform(0, 0.09 * P)
    mp = random.uniform(0.001, 1 - P)
    m = random.uniform(0.001, mp)
    e = 1 - P - mp
    for k in (1, 2):
        d = Dprime_direct(k, P, q2, e, m)
        x = Dprime_expansion(k, P, q2, e, m)
        maxerr = max(maxerr, abs(d - x))
        min_gap[k] = min(min_gap[k], d - LB(k, P, q2, mp))
        min_D[k] = min(min_D[k], d)
print(f"Gap A expansion identity max err (200k, seed42): {maxerr:.3e}")
print(f"min Dk'-LBk: k=1 {min_gap[1]:.6e}  k=2 {min_gap[2]:.6e}")
print(f"min Dk' sampled: k=1 {min_D[1]:.6e}  k=2 {min_D[2]:.6e}")

# Gap B: two-bad bracket scan
best = 9e9
cnt = 0
for i in range(300000):
    p = [random.expovariate(1) for _ in range(4)]
    q = [random.expovariate(1) for _ in range(4)]
    sp, sq = sum(p), sum(q)
    p = [x / sp for x in p]
    q = [x / sq for x in q]
    bad = [j for j in range(4) if q[j] < 0.09 * p[j] and p[j] > 0.0063]
    if len(bad) >= 2:
        cnt += 1
        alloc = sum(f(p[j], q[j]) for j in range(4))
        S = sum(max(q[j] - p[j], 0) for j in range(4))
        if S > 0:
            best = min(best, alloc / S ** 2)
bf = Fr(5907, 10000)
bracket = (1 - bf) / 6 + (Fr(1, 3) - 2 * bf / 3) - Fr(681, 1000000)
print(f"Gap B two-bad samples={cnt} min alloc/S^2={best:.6f} "
      f"bracket const exact={bracket}={float(bracket):.9f}")

# Dec 7 scalar Claim 1: F'' identity + G>=0 scan at b=5907/10000
try:
    import sympy as sp
    s, r, bb = sp.symbols('s r bb')
    a = (1 - bb) / 2 + bb * s
    Fpp = a / r + (1 - a) / (1 - r) - 2
    x, y = s - sp.Rational(1, 2), r - sp.Rational(1, 2)
    claimed = 2 + 8 * (y ** 2 - bb * x * y) / (1 - 4 * y ** 2)
    print("Dec7 F'' identity sympy simplify diff:",
          sp.simplify(Fpp - claimed))
except Exception as ex:
    print("sympy unavailable:", ex)
print(f"b<sqrt3-1 check (1+b)^2={float((1+bf)**2):.6f}<3")
ming = 9e9
for i in range(200000):
    s = random.uniform(0.001, 0.999)
    r = random.uniform(0, 1)
    ming = min(ming, G(s, r))
print(f"G(s,r) scan min at b=5907/10000 (200k): {ming:.3e}")


# Rational atanh log enclosures: log(x)=2*sum y^(2n+1)/(2n+1),
# y=(x-1)/(x+1); tail <= |y|^(2N+3)/((2N+3)(1-y^2)) in abs value.
def log_enclosure(x, N=90):
    y = (x - 1) / (x + 1)
    total = sum(y ** (2 * n + 1) / (2 * n + 1) for n in range(N + 1))
    tail = abs(y) ** (2 * N + 3) / ((2 * N + 3) * (1 - y * y))
    lo = 2 * (total - tail)
    hi = 2 * (total + tail)
    return lo, hi


for name, x in [('log(9/100)', Fr(9, 100)), ('log(25/12)', Fr(25, 12)),
                ('log(4)', Fr(4)), ('log(53/40)', Fr(53, 40)),
                ('log(10)', Fr(10))]:
    lo, hi = log_enclosure(x)
    print(f"{name} in [{float(lo):.12f}, {float(hi):.12f}] width={float(hi-lo):.2e}")

lo, hi = log_enclosure(Fr(9, 100))
# psi(0.09) = (0.09*log(0.09)-0.09+1)/0.91^2, increasing in log
psi_lo = (Fr(9, 100) * lo + Fr(91, 100)) / Fr(91, 100) ** 2
psi_hi = (Fr(9, 100) * hi + Fr(91, 100)) / Fr(91, 100) ** 2
print(f"psi(0.09) in [{float(psi_lo):.9f}, {float(psi_hi):.9f}]; "
      f">=837/1000: {psi_lo >= Fr(837,1000)}; "
      f"<=8372/10000: {psi_hi <= Fr(8372,10000)}; "
      f"<1/(2b)=5000/5907: {psi_hi < Fr(5000,5907)}")
print(f"beta nonbad t>=0.09: 1/3-(2b/3)psi_hi = "
      f"{float(Fr(1,3)-2*bf/3*psi_hi):.6f} >= 0.00364: "
      f"{Fr(1,3)-2*bf/3*psi_hi >= Fr(364,100000)}")
print(f"beta nonbad t<0.09,p<=0.0063: -0.060467+delta*0.837/0.0063 = "
      f"{float(Fr(1,3)-2*bf/3 + Fr(9,20000)*Fr(837,1000)/Fr(63,10000)):.9f} "
      f">= -681/1000000: "
      f"{Fr(1,3)-2*bf/3 + Fr(9,20000)*Fr(837,1000)/Fr(63,10000) >= Fr(-681,1000000)}")

# iprime_bc tail log decimals
checks = [
    ('log(25/12)<=0.7340', log_enclosure(Fr(25, 12))[1] <= Fr(7340, 10000)),
    ('log(4)>=1.3862', log_enclosure(Fr(4))[0] >= Fr(13862, 10000)),
    ('log(53/40)<=0.2820', log_enclosure(Fr(53, 40))[1] <= Fr(2820, 10000)),
    ('(2b/3)log(10)<=0.9068',
     2 * bf / 3 * log_enclosure(Fr(10))[1] <= Fr(9068, 10000)),
]
e_lo = sum(Fr(1, math.factorial(n)) for n in range(11))
checks.append((f'e>={float(e_lo):.9f} (series), (2b/3)/e<=0.1449',
               2 * bf / 3 / e_lo <= Fr(1449, 10000)))
for name, ok in checks:
    print(f"{name}: {ok}")
# H(53/40,90/43) >= -1.2453 using log(53/40)<=0.2820
H = 2 * bf / 3 * (Fr(53, 40) - 2 * Fr(90, 43) * Fr(2820, 10000)
                  - Fr(90, 43) ** 2 * Fr(40, 53))
print(f"H(53/40,90/43) lower bound {float(H):.6f} >= -1.2453: {H >= Fr(-12453,10000)}")
