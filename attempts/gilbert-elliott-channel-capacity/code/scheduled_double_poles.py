"""Exact finite tests of the Gilbert–Elliott four-variable obstruction.

Use python3 without -O. No library dependencies. The two pole tests use
parameters outside the channel domain, as permitted for rational identities.
"""
from fractions import Fraction as F
from math import comb


def check_words():
    """Compare the chart with an ordinary channel in the physical region."""
    a, q, r, t = F(77, 101), F(1, 2), F(3, 4), F(5, 128)
    c, rho = F(8, 15), F(203, 202)
    b, g, good, bad = F(10, 87), F(1, 3), F(3, 14), F(39, 116)
    assert rho == 1 + (1-a)*t*c and (rho-a*q-(1-a)*r)*c == 1-a

    def visit(n, G, B, x, weight):
        # G,B are joint masses of the prefix and the next hidden state.
        # weight tracks the unnormalized product of the chart multipliers.
        assert G+B == weight * (1+t*c*x) / (rho**n * (1+t*c*c))
        if n == 12:
            return
        for e in (0, 1):
            u = G * (good if e else 1-good)
            v = B * (bad if e else 1-bad)
            y = (1+r*x)/(1+t*x) if e else q*x
            scale = (1-a)*(1+t*x) if e else a
            visit(n+1, (1-b)*u+g*v, b*u+(1-g)*v, y, weight*scale)

    visit(0, g/(b+g), b/(b+g), c, F(1))


def check_primary(m):
    # On D_m = 0, strict convexity makes all intervening D_i positive.
    q, r = F(1, 2), F(2)
    a = (1 - r**m) / (q**m - r**m)
    d = 1 - a
    D = [1 - a*q**i - d*r**i for i in range(m+1)]
    assert not D[m] and min(D[1:m]) > 0
    moments = [F(1)]
    for k in range(1, m+1):
        B = d * sum(comb(k, i) * r**i * moments[i] for i in range(k))
        if k < m:
            moments.append(B / D[k])

    # Propagate D_m times the singular coefficient in the original moment
    # equations. Expand (1+u)^(1-k) by successive division by 1+u.
    residues = [F(0)] * m + [B]
    for k in range(m-1, 0, -1):
        series = [1] + [0] * (m-k)
        for _ in range(k-1):
            for i in range(1, len(series)):
                series[i] -= series[i-1]
        residues[k] = d * r**k * sum(
            series[i] * residues[k+i] for i in range(1, len(series))
        ) / D[k]
    assert not residues[1]
    # Multiply log(1+u) by the diagonal terms of the linear prefactor.
    log = [F(0)] + [F((-1)**(i-1), i) for i in range(1, m+1)]
    actual = d * sum(
        (log[k] + (1 + moments[1]*r)*log[k-1]) * residues[k]
        for k in range(1, m+1)
    )
    assert actual == (-1)**m * B**2 / (m*(m-1)) != 0


P = 1009


def collision(m, j, q, r):
    """Test a smooth D_m = D_j = 0 point over F_P, if available."""
    qm, rm = pow(q, m, P), pow(r, m, P)
    if qm == rm or 1 in (qm, rm):
        return False
    a = (1-rm) * pow(qm-rm, -1, P) % P
    d = 1-a
    if (1 - a*pow(q, j, P) - d*pow(r, j, P)) % P:
        return False
    D = [(1 - a*pow(q, i, P) - d*pow(r, i, P)) % P for i in range(1, m+1)]
    if [i for i, x in enumerate(D, 1) if x == 0] != [j, m]:
        return False
    # m V_m acts by (m, -q/a, r/d) on (a,q,r).
    def derivative(i):
        return (-m*(q**i-r**i) + i*q**i - i*r**i) % P
    assert derivative(m) == 0
    if not derivative(j):
        return False
    # Compute D_j B_m. Switch to the D_j-scaled moments at step j.
    M = [1]
    for k in range(1, m+1):
        B = d * sum(comb(k, i)*pow(r, i, P)*M[i] for i in range(k)) % P
        if k == j:
            M = [0]*j + [B]
        elif k < m:
            M.append(B * pow(D[k-1], -1, P) % P)
    return B != 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check_words()
    print("Channel and chart word probabilities agree through length 12")
    for m in range(2, 41):
        check_primary(m)
    print("Rational square residues verified for m = 2,...,40")
    count = 0
    for m in range(5, 31):
        for j in range(2, (m+1)//2):
            assert any(collision(m, j, q, r)
                       for q in range(2, P) for r in range(2, q)), (m, j)
            count += 1
    print(f"Transverse collisions with nonzero D_j B_m modulo {P}: {count}")
