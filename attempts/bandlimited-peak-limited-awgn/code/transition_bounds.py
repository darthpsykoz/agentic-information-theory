"""Exact arithmetic certificates for the peak-limited AWGN transition cost."""
from fractions import Fraction as Q
from math import comb, factorial
from pathlib import Path


def target(x):
    """Integrate t^(x-1) times the first 40 terms of (1-t)/(1+t)."""
    term = 1 / x
    total = 0
    for j in range(1, 41):
        term *= j / (2 * (x + j))
        total += term
    return total


def lower():
    rows = []
    for line in Path(__file__).with_name("transition_weights.txt").read_text().splitlines():
        z, *weights = map(int, line.split())
        x = Q(z, 1000)
        assert 0 < x < 48 and int(x) % 2 and min(weights) >= 0
        # A small downward rescaling gives slack after rounding.
        rows.append((x, target(x), [Q(w, 1000100) for w in weights]))
    for i, bound in enumerate([Q("0.3095"), Q("0.242"), Q("0.242")]):
        def weights(w):
            return (w[0]/2, w[0]/2) if i == 0 else (w[2*i-1], w[2*i])
        tests = [(x, t, *weights(w)) for x, t, w in rows]
        assert sum((a+b)*t for x, t, a, b in tests) > bound
        assert sum(a+b for x, t, a, b in tests) < 32
        for k in range(1, 80):
            for side in (1, -1):
                lhs = sum((-1)**k * (a/(k-side*x) + b/(k+side*x))
                          for x, t, a, b in tests)
                assert lhs <= (Q(1, 2) if side*k == i else 1)
        print("Dual", i, "verified above", bound)
    x = Q("1.414")
    assert target(x) > Q("0.2127")
    assert max(1/(x*x-1), 2/(4-x*x)) < Q("1.001")
    assert 4/(16-x*x) < Q("0.286")
    for e in (Q("0.3095"), Q("0.35")):
        for largest in (2*(e-Q("0.242")), (1001*e-Q("212.7"))/715):
            assert e*(2-largest) > Q("0.576")
    assert Q("0.35")*(2-Q("0.35")) > Q("0.576")


# Six rational perturbations of the odd Beurling interpolant.
A = [Q(a, 10**6) for a in (201000, 163300, 119900, 90650, 71700, 58550)]
B = [Q(b, 10**6) for b in (44710, 11770, 4420, 2060, 1105, 625)]


def numerator():
    """Clear the positive denominator of the lower estimate on (0,6)."""
    poles = {i: 2 for i in range(-6, 9)}
    poles[8] = 5
    out = [0] * (1 + sum(poles.values()))

    def add(c, factors):
        p = [c]
        for r, d in poles.items():
            assert factors.count(r) <= d
            for _ in range(d - factors.count(r)):
                p = [a*r+b for a, b in zip(p+[0], [0]+p)]
        for j, v in enumerate(p):
            out[j] += v

    for j in range(8):
        add(1, [j, j, j+1, j+1])
    add(Q(1, 3), [8]*3)
    add(-Q(1, 15), [8]*5)
    for k, (a, b) in enumerate(zip(A, B), 1):
        add(a, [0, -k, k])
        add(b/2, [-k, -k, k])
        add(b/2, [-k, k, k])
    assert all((30*10**6*v).denominator == 1 for v in out)
    return [int(30*10**6*v) for v in out]


def certify(p, left, right, scale=1):
    """Nonnegative coefficients after x=(left+right*t)/(scale*(1+t))."""
    n = len(p)-1
    shifted = [sum(p[j]*scale**(n-j)*comb(j, i)*left**(j-i)
                   for j in range(i, n+1)) * (right-left)**i for i in range(n+1)]
    if all(sum(shifted[i]*comb(n-i, j-i) for i in range(j+1)) >= 0
           for j in range(n+1)):
        return 1
    assert scale < 2**16, (left, right, scale)
    return (certify(p, 2*left, left+right, 2*scale)
            + certify(p, left+right, 2*right, 2*scale))


def upper():
    assert sum(A)+sum(B) < 1
    print("Polynomial subintervals", certify(numerator(), 0, 6))
    d = 1 + 2*sum(1-(1-b/4)**2 for b in B)
    n = 80
    for i in range(n):
        x = Q(2*i+1, 2)
        s = sum(1/((x+j)*(x+j+1))**2 for j in range(8)) + 1/(3*(x+8)**3)
        for k, (a, b) in enumerate(zip(A, B), 1):
            s += a/(x*(x*x-k*k)) + b*x/(x*x-k*k)**2
        h = 1-s/Q("3.14159")**2
        assert 0 < h < 1
        d += 2*(1-h*h)
    # At x >= 80, 1/(1-(k/x)^2) <= 2.
    c = Q(1, 3)+2*sum(A)+4*sum(B)
    d += 4*c/9/(2*(n-Q(1, 2))**2)
    print("Upper cost in millionths, rounded up", -(-d*10**6//1))
    assert d < Q("1.648665")


def constants():
    # Machin identity, alternating atan, Catalan series, atanh(1/3).
    def atan(n, m):
        return sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(m))

    assert 16*atan(5, 10)-4*atan(239, 5) > Q("3.14159")
    assert 16*atan(5, 11)-4*atan(239, 4) < Q("3.14160")
    catalan_lo = sum(Q((-1)**j, (2*j+1)**2) for j in range(200))
    half_log2_hi = sum(Q(1, (2*j+1)*3**(2*j+1)) for j in range(10)) + Q(2, 3**21)
    L = 2*catalan_lo/Q("3.14160") - half_log2_hi
    exp_lo = lambda x: sum(x**j / factorial(j) for j in range(12))
    assert L > 0
    beta_hi = 1/exp_lo(L)
    assert beta_hi < 1
    gamma_hi = 2*(1-(1-beta_hi)**2)/Q("3.14159")/exp_lo(Q(1))
    assert gamma_hi < Q("0.22381")
    assert Q("1.576")*2/3 > Q("1.025")**2
    assert Q("1.648665")*2/3 < Q("1.0484")**2
    print("High-SNR power factor below 0.22381 and low-SNR coefficient in (1.025, 1.0484)")


if __name__ == "__main__":
    lower()
    upper()
    constants()
