"""Cycle 2 (iii) large-p_L closure: verification scans + exact checks.
Seed 42, light. Definitions identical to tools/cycle2_signs.py.
Proof route: feasible (s,r) rectangles -> G >= (r-s)^2/25 -> E bound
-> alloc >= A(P) (two_family S1) -> F > 1.41e-5.
"""
import math, random
from fractions import Fraction as Fr
random.seed(42)
b = 5907/10000; delta = 9/20000
def B(x, r): return (x*math.log(x/r) if x > 0 else 0.0) - x + r
def f(p, q): return (q-p)**2/3 - (2*b/3)*p*B(q, p) + delta*B(q, p)
def G(s, r):
    a = (1-b)/2 + b*s; return a*B(r, s) + (1-a)*B(1-r, 1-s) - (r-s)**2
def gE(P, q2, p, q): return f(p, q) + G(P+p, q2+q)/3
def A(P): return f(P, 0) + 3*f((1-P)/3, 1/3)
def F4(P, q2, pL, qL):
    return f(P, q2) + gE(P, q2, pL, qL) + 2*gE(P, q2, (1-P-pL)/2, (1-q2-qL)/2)

# 1. Structured F4 grid (both small positive, Jensen-averaged): true margin
best = (9, None)
for iP in range(55):
    P = 0.031 + (0.299-0.031)*iP/54
    for ip in range(41):
        pL = 0.7 + (1-P-0.7)*ip/40
        if 1-P-pL < 1e-9: continue
        for iq in range(11):
            q2 = 0.09*P*iq/10
            for idd in range(21):
                qL = pL + (P-q2)*idd/20
                if (1-q2-qL)/2 <= 0: continue
                v = F4(P, q2, pL, qL)
                if v < best[0]: best = (v, (P, q2, pL, qL))
print("F4 structured grid min", best)

# 2. Full exact F random, L positive, small arbitrary sign, seed 42
best = (9, None)
for n in range(200000):
    P = 0.031 + random.random()**2*0.15
    pL = 0.7 + random.random()**2*0.2
    if P + pL >= 1: continue
    ps = 1-P-pL; p1 = random.random()*ps; p2 = ps-p1
    q2 = random.random()*0.09*P
    qL = pL + random.random()**2*(1-q2-pL)
    qs = 1-q2-qL; q1 = random.random()*qs; q2s = qs-q1
    if min(p1, p2) <= 0: continue
    v = f(P, q2) + gE(P, q2, pL, qL) + gE(P, q2, p1, q1) + gE(P, q2, p2, q2s)
    if v < best[0]: best = (v, (P, q2, pL, qL, p1, q1, p2, q2s))
print("full F random min (seed42, near-corner biased)", best)

# 3. G ratio grids on feasible rectangles
for name, slo, shi, rlo, rhi in [("small s,r in [0,.3]", 0.001, 0.3, 0.0, 0.3),
                                  ("large s in [.731,.999], r in [.7,1]", 0.731, 0.999, 0.7, 1.0)]:
    best = (9, None)
    for i in range(601):
        s = slo + (shi-slo)*i/600
        for j in range(401):
            r = rlo + (rhi-rlo)*j/400
            if abs(r-s) < 1e-4: continue
            v = G(s, r)/(r-s)**2
            if v < best[0]: best = (v, (s, r))
    print(name, "G/(r-s)^2 grid min", best)

# 4. B-bound numeric sanity (proof in md): x>=y, x<=y, x<=3y/4
worst = [9, 9, 9]
for n in range(200000):
    x = random.random(); y = random.random()
    if min(x, y) <= 1e-9 or x == y: continue
    if x >= y: worst[0] = min(worst[0], B(x, y)*(x+y)/(x-y)**2)
    if x <= y: worst[1] = min(worst[1], B(x, y)*2*y/(x-y)**2)
    if x <= 0.75*y: worst[2] = min(worst[2], B(x, y)*y/(x-y)**2)
print("B bound ratios min (>=1,>=1,>=0.54):", worst)

# 5. Exact rational checks for S_i(s) >= 26/25 (numerators, see md S3)
print("S1 num disc", 13152**2 - 4*61580*4781, "(<0 => num>0)")
print("S5 num disc", 110008**2 - 4*61580*53209, "(<0 => num>0)")
print("S2 num(3/10)", Fr(130322)*Fr(9,100) - Fr(757205)*Fr(3,10) + 221022)
print("S3 num(3/10)", Fr(113990)*Fr(9,100) - Fr(139683)*Fr(3,10) + 32744)
s = Fr(731, 1000)
print("S4 num(731/1000)", 6158*s*s + 19535*s - 17507)
# log(4/3) upper bound via artanh(1/7) series + geometric tail
tail = 2*(Fr(1,7) + Fr(1, 3*7**3) + Fr(1, 5*7**5)/(1-Fr(1,49)))
print("log(4/3) <=", tail, float(tail), "< 173/600 =", float(Fr(173,600)))
print("psi(3/4) = 4-12log(4/3) >=", float(4-12*tail), "> 27/50")

# 6. H(P) = A(P) + cP^2, c = 8281/562500: H' quadratic discriminant, endpoint
bb = Fr(5907, 10000); c = Fr(8281, 562500)
lin = 2*c + (8-14*bb)/9
disc = lin*lin - 4*(bb/9)*Fr(9, 20000)
print("H' lower-bound quad: delta +", lin, "P +", bb/9, "P^2 ; disc", disc, float(disc))
print("c*(31/1000)^2 =", float(c*Fr(31,1000)**2))
print("A(0.031) float", A(0.031), "H(0.031) float", A(0.031) + float(c)*0.031**2)
mn = min((A(0.031+(0.3-0.031)*i/10000) + float(c)*(0.031+(0.3-0.031)*i/10000)**2,
          0.031+(0.3-0.031)*i/10000) for i in range(10001))
print("H scan min on [0.031,0.3]", mn)
# mpmath iv point enclosure A(0.031)
from mpmath import iv
iv.dps = 40
biv = iv.mpf(5907)/10000; div_ = iv.mpf(9)/20000; P = iv.mpf(31)/1000
L1 = -iv.log(1-P)
Aval = (4-6*biv)/9*P**2 + div_*L1 - (2*biv/9)*(1-P)*(L1-P)
print("A(0.031) iv enclosure", Aval)
