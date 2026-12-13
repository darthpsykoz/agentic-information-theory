# Independent referee recheck of Table II (written from scratch; does not import the paper's code).
from fractions import Fraction as Q
from math import isqrt
from decimal import Decimal, getcontext
getcontext().prec = 110

def model(eps, a, b):
    """Return list of (weight w=P(x)P(o), ratio r=P(o|x)/P(o)) for I(X;Y), and joint for I(X;YZ)."""
    px = [1-eps, eps]
    chY = [[1-a, a], [1-b, b]]           # P(y|x), y in {0,1}
    single = []
    py = [sum(px[x]*chY[x][y] for x in range(2)) for y in range(2)]
    for x in range(2):
        for y in range(2):
            single.append((px[x]*py[y], chY[x][y]/py[y]))
    joint = []
    for y in range(2):
        for z in range(2):
            pyz = sum(px[x]*chY[x][y]*chY[x][z] for x in range(2))
            for x in range(2):
                joint.append((px[x]*pyz, chY[x][y]*chY[x][z]/pyz))
    return single, joint

def gap_exact(f, eps, a, b):
    s, j = model(eps, a, b)
    return sum(w*f(r) for w, r in j) - 2*sum(w*f(r) for w, r in s)

def gap_bounds(flo, fhi, eps, a, b):
    """Rigorous: lower bound uses flo on joint terms (+) and fhi on single terms (-)."""
    s, j = model(eps, a, b)
    lo = sum(w*flo(r) for w, r in j) - 2*sum(w*fhi(r) for w, r in s)
    hi = sum(w*fhi(r) for w, r in j) - 2*sum(w*flo(r) for w, r in s)
    return lo, hi

K = 10**60
def root_bounds(x, n):   # x rational>0, bounds on x^(1/n)
    N = x * K**n
    lo_int = N.numerator // N.denominator

    # integer nth root by Newton
    def iroot(m, n):
        if m < 2: return m
        y = 1 << ((m.bit_length()+n-1)//n)
        while True:
            z = ((n-1)*y + m//y**(n-1))//n
            if z >= y: break
            y = z
        while y**n > m: y -= 1
        while (y+1)**n <= m: y += 1
        return y
    rlo = iroot(lo_int, n)
    lo = Q(rlo, K)
    hi = Q(rlo+1, K)
    assert lo**n <= x <= hi**n
    return lo, hi

def triangular(x): return (x-1)**2/(x+1)
def chi2half(x): return (x*x-1)/2   # f_2 = (x^2-1)/2
print("triangular exact gap:", gap_exact(triangular, Q(1,100), Q(2,495), Q(1,10)))
print("  float:", float(gap_exact(triangular, Q(1,100), Q(2,495), Q(1,10))))
print("f_2 exact gap:", gap_exact(chi2half, Q(1,1000), Q(11,222), Q(1,2)), float(gap_exact(chi2half, Q(1,1000), Q(11,222), Q(1,2))))

# Hellinger (sqrt x -1)^2 = x+1-2 sqrt x  : decreasing in sqrt -> lo uses sqrt hi
hel_lo = lambda x: x+1-2*root_bounds(x,2)[1]
hel_hi = lambda x: x+1-2*root_bounds(x,2)[0]
print("Hellinger bounds:", [float(t) for t in gap_bounds(hel_lo, hel_hi, Q(1,100), Q(7,2970), Q(1,10))])
# f_{1/4} = (x^{1/4}-1)/(alpha(alpha-1)), alpha(alpha-1) = -3/16 <0 -> decreasing in x^{1/4}
c14 = Q(1,4)*(Q(1,4)-1)
p14_lo = lambda x: (root_bounds(x,4)[1]-1)/c14
p14_hi = lambda x: (root_bounds(x,4)[0]-1)/c14
print("f_1/4 bounds:", [float(t) for t in gap_bounds(p14_lo, p14_hi, Q(1,100), Q(7,2970), Q(1,10))])
# f_{3/2} = (x^{3/2}-1)/(3/4), increasing in x^{3/2}=x*sqrt x
p32_lo = lambda x: (x*root_bounds(x,2)[0]-1)/Q(3,4)
p32_hi = lambda x: (x*root_bounds(x,2)[1]-1)/Q(3,4)
print("f_3/2 bounds:", [float(t) for t in gap_bounds(p32_lo, p32_hi, Q(1,1000), Q(11,222), Q(1,2))])
# f_{3/5}: alpha(alpha-1) = -6/25<0, x^{3/5} = (x^3)^{1/5}
c35 = Q(3,5)*(Q(3,5)-1)
p35_lo = lambda x: (root_bounds(x**3,5)[1]-1)/c35
p35_hi = lambda x: (root_bounds(x**3,5)[0]-1)/c35
print("f_3/5 bounds:", [float(t) for t in gap_bounds(p35_lo, p35_hi, Q(1,10**6), Q(3,10**6), Q(3,100))])
# f_{11/10}: alpha(alpha-1)=11/100>0, x^{11/10} = (x^11)^{1/10}
c1110 = Q(11,10)*Q(1,10)
p_lo = lambda x: (root_bounds(x**11,10)[0]-1)/c1110
p_hi = lambda x: (root_bounds(x**11,10)[1]-1)/c1110
print("f_11/10 bounds:", [float(t) for t in gap_bounds(p_lo, p_hi, Q(1,1000), Q(11,222), Q(1,2))])
c5150 = Q(51,50)*Q(1,50)
p_lo = lambda x: (root_bounds(x**51,50)[0]-1)/c5150
p_hi = lambda x: (root_bounds(x**51,50)[1]-1)/c5150
print("f_51/50 bounds:", [float(t) for t in gap_bounds(p_lo, p_hi, Q(1,1000), Q(11,222), Q(1,2))])

# JS: non-rigorous Decimal crosscheck (110 digits)
def js_dec(x):
    x = Decimal(x.numerator)/Decimal(x.denominator)
    return (x*x.ln() - (1+x)*((1+x)/2).ln())/2
s, j = model(Q(1,100), Q(1,330), Q(1,10))
D = lambda q: Decimal(q.numerator)/Decimal(q.denominator)
g = sum(D(w)*js_dec(r) for w, r in j) - 2*sum(D(w)*js_dec(r) for w, r in s)
print("JS (Decimal 110 digits):", g)
