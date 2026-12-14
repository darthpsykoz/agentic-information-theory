"""Exact certificate for the one-dimensional collision entropy problem.

Run with Python 3, standard library only. All polynomials in ascending order.
"""
from fractions import Fraction as Q
from itertools import zip_longest
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Run without -O")


def add(*args):
    return [sum(row) for row in zip_longest(*args, fillvalue=0)]


def scale(p, c):
    return [c*x for x in p]


def mul(p, q):
    out = [Q(0)] * (len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i+j] += a*b
    return out


def shift(p, x):
    return [sum(p[i]*comb(i, j)*x**(i-j) for i in range(j, len(p)))
            for j in range(len(p))]


def integral(p, a, b):
    return sum(x*Q(b**(i+1)-a**(i+1), i+1) for i, x in enumerate(p))


def bernstein(p, a, b):
    n = len(p)-1
    r = [x*(b-a)**i for i, x in enumerate(shift(p, a))]
    return [sum(r[i]*Q(comb(j, i), comb(n, i)) for i in range(j+1))
            for j in range(n+1)]


def piece(p, k, j):
    """k-fold convolution of p on [-1,1] after knots -k,...,-k+2j."""
    def jets(x):
        return [a*factorial(i) for i, a in enumerate(shift(p, x))]
    left, right = jets(-1), jets(1)
    parts = []
    for h in range(j+1):
        t = [Q(1)]
        for i in range(k):
            t = mul(t, left if i < k-h else right)
        t = [Q(0)]*(k-1) + t
        t = [a/factorial(i) for i, a in enumerate(t)]
        parts.append(scale(shift(t, k-2*h), (-1)**h*comb(k, h)))
    return add(*parts)


# The trial v(x) = p(x/r)/(m*r) on [-r,r].
coeff = [
    10**24, -1413466268442299147016398, 504474341208190397271366,
    -102272195835815280977123, 12200581704897906495865,
    -991583432664012847078, 57561167336429452617, -2520012789509456088,
    85941079556764057, -2349586388864954, 52617692712870,
    -982982736028, 15550185589, -210984695,
]
p = [Q(a, 10**24) for c in coeff for a in (c, 0)][:-1]
assert sum(p) == 0
assert max(bernstein([i*a for i, a in enumerate(p[::2])][1:], 0, 1)) < 0
m = integral(p, -1, 1)
r = integral(mul(p, p), -1, 1)/m**2
assert Q(".629") < r < Q(".630")
der = [(i+1)*x for i, x in enumerate(p)]
assert integral(mul(der, der), -1, 1)/(m*m*r) < Q("1.11")**2

A = scale(piece(p, 2, 1), 1/(m*m*r))
T = scale(piece(p, 3, 1), 1/(m**3*r))
J = integral(mul(p, T), -1, 1)/m
assert J == 2*r*integral(mul(A, A), 0, 2)
res = add(T, [-J/2], scale(p, -J/(2*m*r)))
print("residual bound", float(sum(map(abs, res))))
assert sum(map(abs, res)) < Q("2e-18")
assert Q(".72388") < J < Q(".72389")


# Convolution trace on the even subspace perpendicular to 1 and v.
L = Q("1.5")
B = 2*r*integral(mul(A, [L, -r]), 0, 2)
T2 = scale(piece(p, 3, 2), 1/(m**3*r))
C = 2*r*(integral(T, 0, 1)+integral(T2, 1, L/(2*r)))
trace = L/2+Q(1, 4)-B/L-(J-2*C/L+B/L**2)/(1-1/L)
print("trace", float(trace))
assert 0 < trace < Q(".01")


# D(y) = sum d[i] y^i on [-1.55,1.55]. w = reciprocal scale.
d = [Q(y, 10**6) for x in
     (975883, -7732474, 13615983, -10062217, 3407775, -437435)
     for y in (x, 0)][:-1]
R = Q("1.55")
assert integral(mul(d, d), -R, R) < Q(".591")
lo, hi = Q(40, 41), Q(40, 39)
mom = [integral([0]*i+p, -1, 1)*r**i/m for i in range(len(d))]
# K_i(x) is d_i times the ith moment of x-Y, Y of density v.
K = [[a*comb(i, j)*mom[i-j] for j in range(i+1)] for i, a in enumerate(d)]
Dmean = [sum(a*mom[j] for j, a in enumerate(k)) for k in K]
slope = [0]+[-i*a for i, a in enumerate(Dmean)]
print("slope", float(min(bernstein(slope, lo, hi))))
assert min(bernstein(add(slope, [Q("-.289"), Q("-.3")]), lo, hi)) > 0

# Squared norm of sum w^i K_i - alpha v - beta on I.
alpha = [Q(".984"), Q("-.400")]
beta = [Q("-.062"), Q("-.160")]
err = add(mul(alpha, alpha), scale(mul(alpha, beta), 2), scale(mul(beta, beta), L),
          scale(mul(alpha, Dmean), -2),
          scale(mul(beta, [integral(k, -L/2, L/2) for k in K]), -2),
          [Q(0)]*(2*len(d)-1))
for i, k in enumerate(K):
    for j, l in enumerate(K):
        err[i+j] += integral(mul(k, l), -L/2, L/2)
print("projection", float(max(bernstein(err, lo, hi)))**.5)
assert max(bernstein(err, lo, hi)) < Q(".026")**2

# Rational trigonometric enclosures. Both series through order 26,
# with absolute remainder < 1e-17 for |x| <= 2.3.
def trig(x, j):
    assert abs(x) <= Q("2.3")
    return sum((-1)**(i//2)*x**i/factorial(i) for i in range(j, 27, 2))


eps = Q("1e-17")
assert Q("2.3")**27/factorial(27) < eps
pi0 = Q("3.141592653589793")


def atan16(x):
    return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(16))


pi_m = 16*atan16(Q(1,5))-4*atan16(Q(1,239))
assert abs(pi0-pi_m) + 20*Q(1,5)**33 < Q("1e-15")
pi_l, pi_h = pi0-Q("1e-15"), pi0+Q("1e-15")
P, z = Q("2.06"), Q("1.914")
assert trig(2*pi_l*Q(".73")/P, 0)+eps < Q("-.60")
s, c = trig(z, 1), trig(z, 0)
assert c+eps < 0 < s-eps
bl = (s-eps-z*(c+eps))/pi_h
bh = (s+eps-z*(c-eps))/pi_l
qh = (z/2-3*(s+eps)*(c-eps)/2+z*(c-eps)**2)/pi_l
assert bl > Q(".504")
assert c+eps+(bh*P+qh/bl)/2 < Q(".703358")
assert Q(".519903") < bl*P/2 < bh*P/2 < Q(".519904")
# Lower bound on the cosine moment of v by monotonicity in pi.
arg = 2*pi_h*r/P
assert arg < Q("2.3")
moment = sum((-1)**(i//2)*arg**i*integral([0]*i+p, -1, 1)/m/factorial(i)
             for i in range(0, 27, 2))-eps
assert moment > c+eps
assert 1+qh/(P*bl**2)-2*(moment-c-eps)/(P*bh) < Q(".004")**2

# Dot product majorant in the scale parameter e.
X = [Q(".703358"), Q(".519904")]
Y = [Q(".703358"), Q("-.519903")]
S = [(P-1)/2, P/2]
R0 = [(P-1)/2, -P/2]
xx, yy = mul(X, X), mul(Y, Y)
px, py = add(S, scale(xx, -1)), add(R0, scale(yy, -1))
gap = add(mul(xx, yy), mul(px, py),
          [(1-P*Q(".72388"))/2, 0, 3*P*Q(".72388")/4])
for t in (px, py):
    assert min(bernstein(t, 0, Q(".025"))) > 0
assert max(bernstein(gap, 0, Q(".025"))) < Q(".00086")
print("Fourier bounds passed")


# Scalar margins used in the proof.
a = Q(".688")
assert (2*a)*(2*a*a-Q(".556")) > Q(".53")
assert Q(".00086") < Q(".53")*Q(".00163")
assert 2*Q(".00163") < Q(".0565")**2*P*bl
assert Q(".556")-a*a < Q(".084") < Q(".29")**2
assert (1-2*a**3*Q(".60")+2*Q(".29")**3)/P < Q(".33")
assert Q(".72388")*(1-Q("1.5")/40**2)*Q(".475") > Q(".34")
assert Q(".987")**2 < Q(".975")
assert (Q(".0565") + Q(".004") + Q("1.11")/40/Q(".987")) < Q(".09")*Q(".987")
assert Q(".1")+Q(".867")*Q(".095")+Q("1e-12") < Q(".183")
assert L*Q(".095")**2 < Q(".117")**2
assert J-6*Q(".183")**2-4*Q(".183")*Q(".117")-Q(".117")**2 > Q(".42")
assert 4*L*Q("2e-18")**2/Q(".42") < Q("6e-35")
assert Q(".42")*Q(".975")/2-2*Q("1.6")/40 > Q(".12")
assert 4*Q(".588")-2*Q(".591")-Q("1.5")*Q(".724") > Q(".08")
assert 2*Q(".108")**2 < 4*Q(".12")*Q(".08")
assert Q(".6") + Q(".98") < Q("1.6")
assert Q("1.025")*Q(".591")*L < Q(".98")**2
assert sum(i*abs(x)*R**i*hi for i, x in enumerate(d)) < 10**5

# Two successive bounds on the ratio of output to input error.
nonlinear = 3*Q("1.225")/1000 + L/10**6
assert Q("1.225")**2 > L
assert 3*Q(".101")+nonlinear < 2*J/4
assert 3*Q(".101")*Q(".102")+nonlinear < J/16

digits = 95417446932176931336638884615398
assert digits < 10**32/(2*(J+Q("6e-35"))**2) < 10**32/(2*J**2) < digits+1
print("Certified first 32 digits after the decimal point:", digits)
