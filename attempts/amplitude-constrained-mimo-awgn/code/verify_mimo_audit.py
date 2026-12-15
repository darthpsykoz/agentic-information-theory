"""Independent finite regressions for the planar MIMO audit. Python 3, stdlib.

No solver or sampling of stationary sets is used. The grid exercises exact
polynomial identities. The two contour tests use binary64, not intervals.
"""
from cmath import cosh, exp, sinh
from fractions import Fraction as F
from itertools import product
from math import cos, fsum, log, pi, sqrt
import math


def ray_checks():
    # P=x+iy, T=a+ib, outgoing competitor has p'=fP-dT and t'=dP+fT.
    # Integer triples (d, f, q) describe the direction (d/q, f/q).
    frames = {(1, 0, 1), (-1, 0, 1)}
    for m, n, q in ((3, 4, 5), (5, 12, 13), (8, 15, 17)):
        for s, h in product([-1, 1], repeat=2):
            frames.update(((s*m, h*n, q), (s*n, h*m, q)))
    total = crossing = starts_active = perturbed = null_tangent = 0
    for x, y, a, b in product(range(1, 6), range(-4, 5), range(-6, 7), range(7)):
        if b < abs(a) or x*x-y*y+a*a-b*b <= 0:
            continue
        beta = F(a, b) if b else F(0)
        if abs(beta) == 1:
            beta *= F(999, 1000)
            perturbed += 1
        null_tangent += b == 0
        assert abs(beta) < 1 and x-beta*y > 0
        for d, f, q in frames:
            u0 = f*x-d*a
            c0 = (d*x+f*a)**2 - (d*y+f*b)**2 - q*q*(a*a-b*b)
            c1 = 2*d*(d*(x-beta*y) + f*(a-beta*b))
            c2 = d*d*(1-beta**2)
            assert c1 > 0 and c2 > 0
            if u0 > 0:
                if c0 <= 0:  # not a unique win over this active competitor
                    continue
                starts_active += 1
            elif f > 0:
                u = F(-u0, f)
                assert u >= 0 and f*(x+u) == d*a
                gap = c0 + u*(c1+u*c2)
                assert gap == q*q*((x+u)**2-(y+beta*u)**2) + (f*(y+beta*u)-d*b)**2
                assert gap > 0
                crossing += 1
            else:
                assert u0 <= 0 and f <= 0
            total += 1
    assert crossing and starts_active and perturbed and null_tangent
    print(f"Exact rays: {total}, initially active: {starts_active}, "
          f"crossings incl. u=0: {crossing}, perturbed base points: {perturbed}, "
          f"T=0 base points: {null_tangent}")


def edge_checks():
    # M(z,w) proportional to exp(z)*cosh(w)^2 + 1. Triangle hull.
    # Direct Cauchy integrals on circles, without locating any split zeros.
    w0 = 0.5j*pi
    for r in (12, 24, 36):
        z, t = r*(1+0.4j), r*(0.2+0.65j)
        count = 256
        normal = tangent = 0j
        for k in range(count):
            v = exp(2j*pi*k/count)/abs(t)
            w = w0+v
            c = cosh(w)**2
            weight = v*exp((t-w0)*v-v*v/2)/(count*(c+exp(-z)))
            normal += c*weight
            tangent += sinh(2*w)*weight
        error = max(abs(normal), abs(tangent-2))
        assert error < 2*abs(t)**2*math.exp(-r) + 2e-13
        print(f"Triangle r={r}: scaled residue discrepancy {error:.6g}")


def continuation_check():
    # Checks the analytic lower bound against the upper bound in (42)
    # using 3 < pi < 22/7, sqrt(2*pi) > 2 and sqrt(1+x*x) <= 1+x.
    lower = 2*3*(1+F(9, 6))-F(1, 8)
    upper = F(1, 8) + F(1, 32) + (1+4*F(22, 7))/16 + 2*F(22, 7)
    assert lower > 14 and upper < 8
    # Direct convolution on real y, evenness, and the residue prediction.
    u = 2*pi
    for n in (1024, 2048):
        dy = 14/n
        weights = [dy*math.exp(-0.5*(k*dy)**2)*log(math.cosh(0.5*k*dy))
                   for k in range(-n, n+1)]
        base = fsum(weights)/sqrt(2*pi)
        direct = math.exp(u*u/2)*fsum(val*cos(u*(k-n)*dy)
                                       for k, val in enumerate(weights))/sqrt(2*pi)
        # Composite Simpson rule on [0, pi] for exp(x*x/2).
        integral = (pi/n)/3 * fsum(
            (1 if j in (0, n) else 4 if j % 2 else 2)*math.exp((j*pi/n)**2/2)
            for j in range(n+1))
        predicted = base - sqrt(2*pi)*integral
        assert direct < -14 and abs(direct-predicted) < 1e-6
        print(f"Ellipse n={n}: direct {direct:.8f}, residue {predicted:.8f}")


if __name__ == "__main__":
    ray_checks()
    edge_checks()
    continuation_check()
