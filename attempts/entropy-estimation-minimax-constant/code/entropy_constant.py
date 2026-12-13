"""Run with Python 3 and NumPy. Floating point only proposes witnesses."""
from fractions import Fraction

N = 1024
Q = 10**36
RADIUS = Q // 10**10


def propose():
    """Approximate alternation by solving at trial nodes and moving to extrema."""
    import numpy as np
    from numpy.polynomial import chebyshev as cheb

    t = np.linspace(0, np.pi, N + 2)
    signs = (-1.0)**np.arange(N + 2)
    for _ in range(8):
        x = np.sin(t / 2)**2
        matrix = np.cos(np.outer(t, np.arange(N + 2)))
        matrix[:, -1] = signs
        coeff = np.linalg.solve(matrix, x * np.log(np.where(x > 0, x, 1)))[:-1]
        deriv = cheb.chebder(coeff)
        lo = (t[1:-1] + t[:-2]) / 2
        hi = (t[2:] + t[1:-1]) / 2
        lo[0], hi[-1] = 1e-12, np.pi
        for _ in range(42):
            mid = (lo + hi) / 2
            slope = np.log(np.sin(mid / 2)**2) + 1 + 2 * cheb.chebval(np.cos(mid), deriv)
            left = slope * signs[:N] < 0
            lo, hi = np.where(left, mid, lo), np.where(left, hi, mid)
        t[1:-1] = (lo + hi) / 2
    return ([round(float(v) * Q) for v in coeff],
            [0] + [round(float(v) * Q) for v in np.sin(t[1:-1] / 2)**2] + [Q])


def check(condition):
    if not condition:
        raise ArithmeticError("witness rejected")


def scaled_log(a, b):
    """Return floor(Q times a truncated series for log(a/b)), 1 <= a/b <= 2."""
    check(b <= a <= 2*b)
    # The tail is <= 2*(1/3)^81/(1-1/9) < 1/Q.
    v = Fraction(a-b, a+b)
    s = Fraction()
    for j in range(79, 0, -2):
        s = Fraction(1, j) + v*v*s
    return (2*Q*v*s) // 1


LOG2 = scaled_log(2, 1)


def evaluate(a, coeff):
    """At x=a/Q return residual and derivative scaled by Q, within 10^16 units."""
    check(0 <= a <= Q)
    logx = 0
    if a:
        shift = 0
        while (a << shift) < Q:
            shift += 1
        check(shift <= 120)
        logx = scaled_log(a << shift, Q) - shift*LOG2
    z = Q - 2*a
    # Compute Q*T_k(z/Q) and Q*U_{k-1}(z/Q) by the same recurrence.
    # Each local error <1 propagates by U_j, |U_j| <= j+1, giving <(N+1)^2.
    t0, t1, u0, u1 = Q, z, 0, Q
    p, d = coeff[0]*Q, 0
    for k, c in enumerate(coeff[1:], 1):
        p += c*t1
        d += 2*k*c*u1
        t0, t1 = t1, 2*z*t1//Q - t0
        u0, u1 = u1, 2*z*u1//Q - u0
    # At zero only the residual is used.
    return (a*logx - p)//Q, logx + Q + d//Q


def verify(coeff, nodes):
    check(all(type(x) is int for x in coeff + nodes))
    check(len(coeff) == N+1 and len(nodes) == N+2)
    check(nodes[0] == 0 and nodes[-1] == Q)
    check(all(b-a > 2*RADIUS for a, b in zip(nodes, nodes[1:])))
    check(sum(map(abs, coeff)) <= 2*Q)
    err = 10**16
    check(4*N*(N+1)**2 + 2*121 + 2 < err)
    # |T_k''| <= k^4 by Markov twice, and the affine map has slope -2.
    second = 4*sum(abs(c)*k**4 for k, c in enumerate(coeff))
    second += (Q*Q + nodes[1]-RADIUS-1)//(nodes[1]-RADIUS)
    lower, upper = Q, 0
    for i, a in enumerate(nodes):
        value, slope = evaluate(a, coeff)
        lower = min(lower, (-1)**i*value - err)
        margin = 0
        if 0 < i <= N:
            left = evaluate(a-RADIUS, coeff)[1]
            right = evaluate(a+RADIUS, coeff)[1]
            check((-1)**i*left > err and (-1)**i*right < -err)
            margin = (abs(slope)+err)*RADIUS//Q + second*RADIUS**2//(2*Q**2) + 2
        upper = max(upper, abs(value) + err + margin)
    lo, hi = Fraction(N*N*lower, Q), Fraction(N*N*upper, Q)
    bound = Fraction((N+1)**2, N*N)*hi + Fraction(1, 2*N*(N+2))
    check(Fraction(226884, 10**6) < lo <= hi < Fraction(226885, 10**6))
    check(bound < Fraction(227329, 10**6))
    print("0.226884 < N^2 E_N < 0.226885; 0.226884 < C(infinity) < 0.227329")


if __name__ == "__main__":
    verify(*propose())
