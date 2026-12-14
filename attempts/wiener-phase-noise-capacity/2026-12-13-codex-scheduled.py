"""Certificate for the uniform Wiener phase noise gap. Standard library only."""
from decimal import Decimal as D, getcontext, ROUND_CEILING
from fractions import Fraction as Q
from itertools import permutations
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")
getcontext().prec = 32
getcontext().rounding = ROUND_CEILING


# Polynomials, constant coefficient first.
def add(p, q, scale=1):
    a = list(p) + [0] * max(0, len(q) - len(p))
    for i, x in enumerate(q):
        a[i] += scale * x
    return a


def mul(p, q):
    a = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            a[i + j] += x * y
    return a


def det(m):
    d = [0]
    for perm in permutations(range(len(m))):
        term = [1]
        for i, j in enumerate(perm):
            term = mul(term, m[i][j])
        inversions = sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        d = add(d, term, (-1)**inversions)
    return d


def positive(p, a, b=None, depth=12):
    # Nonnegative coefficients after translating a ray or mapping [0,infinity)
    # to [a,b) via (a+bx)/(1+x). Split if the test is inconclusive.
    n = len(p) - 1
    shifted = [sum(c * comb(i, j) * a**(i-j) for i, c in enumerate(p) if i >= j)
               for j in range(n+1)]
    if b is None:
        assert min(shifted) >= 0
        return
    if all(sum(shifted[j] * (b-a)**j * comb(n-j, k-j)
               for j in range(k+1)) >= 0 for k in range(n+1)):
        return
    assert depth > 0
    mid = (a+b) / Q(2)
    positive(p, a, mid, depth-1)
    positive(p, mid, b, depth-1)


def moment(k, r):
    return [comb(k+r, j)*comb(k, j)*factorial(j) for j in reversed(range(k+1))]


M = [[moment(i+j+1, 0) for i in range(4)] for j in range(4)]
v = [moment(i, 1) for i in range(4)]
# det(M)*(0.565-s+s^2 v^T M^{-1} v)
poly = det([row + [mul([0, 1], z)] for row, z in zip(M, v)]
           + [[mul([0, -1], z) for z in v] + [[Q(113, 200), -1]]])
positive(poly, 0, 10)
positive(poly, 10)

# Lower bound w(z) = (1-z)^2 / [2(1-z)^2 + z(1-z^2) - (10/17)z^2].
num = [1, -2, 1]
den = add([2, -4, 2], [0, 1, -Q(10, 17), -1])
end = Q(17, 27)
positive(add(num, den, -Q(8, 25)), 0, end)
total = 0
for i in range(16):
    a, b = end*i/16, end*(i+1)/16
    lower = min(sum(c*x**j for j, c in enumerate(num)) /
                sum(c*x**j for j, c in enumerate(den)) for x in (a, b))
    lower = (lower*10000 // 1 - 12) / Q(10000)
    positive(add(num, den, -lower), a, b)
    total += lower*(b-a)
assert total > Q(241, 1000)
print("MMSE certificates passed, integral >", Q(241, 1000))

# Decimal operations round up. ln, sqrt and exp are correctly rounded to
# nearest, so step to a neighbor in the requested direction.
def log_hi(x):
    return x.ln().next_plus()


def sqrt_lo(x):
    return x.sqrt().next_minus() if x else D(0)


def down(x):
    return x.next_minus()


def gamma_bins():
    # Tail probability and tail first moment of a Gamma(2,1).
    prob = [(D(1), D(1))]
    moment = [(D(2), D(2))]
    for i in range(1, 25):
        x = D(i)/4
        e = (-x).exp()
        for seq, poly in [(prob, 1+x), (moment, 2+2*x+x*x)]:
            seq.append((down(e.next_minus()*poly), e.next_plus()*poly))
    prob.append((D(0), D(0)))
    moment.append((D(0), D(0)))
    for i in range(len(prob)-1):
        mass = prob[i][1]-prob[i+1][0]
        mass_lo = down(prob[i][0]-prob[i+1][1])
        mean = (moment[i][1]-moment[i+1][0])/mass_lo
        assert mass_lo > 0
        yield mass, mean


# U uniform, reflected to [0,1/2]. Mean of 2U(1-U) in each bin.
cells = []
for mass, mean in gamma_bins():
    for i in range(16):
        a, b = D(i)/32, D(i+1)/32
        weight = a+b-down(2*(a*a+a*b+b*b)/3)
        cells.append((mass/16, mean*weight))


def heat(r):
    return sum(p*log_hi(1+r*x) for p, x in cells)/2


def gap(lo, hi):
    h = heat(hi)
    bounds = []
    for q in [Q(0), Q(25, 52), Q(17, 10)]:
        t = D(q.numerator)/q.denominator
        a = D(".5")+D(".38")*t
        b = max(D(".5")-D(".62")*t, D(".25")-D(".10")*t)
        den = down(sqrt_lo(down(lo+down(t))) + down(D("1.12")*sqrt_lo(down(b/2))))
        bounds.append(D(".565")+h+D(".419")+log_hi(a)/2-den.ln().next_minus())
    return max(bounds)


r = D(".36")
checks = []
while r < 100:
    nxt = r*D("1.02")
    checks.append(gap(r, nxt))
    r = nxt
tail = D(".565")+heat(r)+D(".419")+log_hi(D("1.146")/r)/2
print(len(checks), "intervals, max", max(checks), "tail", tail)
assert max(*checks, tail) < D(".664")

# Enclose m(x) = exp(x) E1(x) by the alternating series. For n=100000,
# H_n - log(n) - 1/n < Euler's constant < H_n - log(n).
n = 100000
harmonic = sum(D(1)/j for j in range(1, n+1))
# Each reciprocal and each partial sum incurs <1e-25 absolute rounding error.
assert harmonic-D("1e-18")-log_hi(D(n))-D(1)/n > D(".57721")
assert harmonic-D(n).ln().next_minus() < D(".57723")


def scaled_e1(x):
    lo, hi = down(x), x
    assert 0 < lo <= hi <= D(".2")
    # m is decreasing. Evaluate the lower series at hi and the upper at lo.
    def terms(t, k):
        return sum(-(-Q(t))**j / (j*factorial(j)) for j in range(1, k+1))

    a, b = terms(hi, 10), terms(lo, 11)
    lower = down(down(down(D(a.numerator)/a.denominator - D(".57723"))
                      - log_hi(hi))*hi.exp().next_minus())
    upper = (D(b.numerator)/b.denominator-D(".57721")-lo.ln().next_minus())*lo.exp().next_plus()
    return lower, upper


mlo, mhi = scaled_e1(D(".05"))
assert D("2.5944") < mlo < mhi < D("2.5945")
assert D(".05")*mhi.exp().next_plus() < D(".67")
assert D(".05")*mhi.exp().next_plus()*mhi < 2

for y, cap, low, high in [
        (D(".065"), ".9295", ".299", ".300"),
        (D(".25"), ".9568", ".055", ".056")]:
    h = 2*(1-y)
    mlo, mhi = scaled_e1(y/h)
    assert D(".838")+(log_hi(y)+mhi)/2 < D(cap)
    assert down(down(down(mlo/h)-1)/h) > D(low)
    assert (mhi/h-1)/h < D(high)
print("Three exponential-integral enclosures passed.")
