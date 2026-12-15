"""Exact finite checks for the GADC audit. No third-party modules."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def require(ok):
    if not ok:
        raise ArithmeticError("failed GADC certificate")


def check_block():
    # Direct rational brackets for S and the two affinities.
    x, g, p = Q(9, 10), Q(9, 20), Q(1, 10)
    h = g*g*p*(1-p)
    s2 = (g*p+(1-g)*x)*(1-g*p-(1-g)*x)-(1-g)*x*(1-x)
    l, u = Q(445982, 10**6), Q(445983, 10**6)
    require(l*l < s2 < u*u)
    b, e = Q(895348, 10**6), Q(898822, 10**6)
    # A_E = 1 - 4x(1-x)(g+2h/S)/(1+2S).
    require(1-4*x*(1-x)*(1-g)/(1+2*u) < b)
    require(1-4*x*(1-x)*(g+2*h/l)/(1+2*l) > e)
    n = 1700
    require(0 < b < e < 1 and 41**2 < n <= 42**2)
    require(e**n/(16*42)-b**n > Q(n, 2**287))
    print("n = 1700, Ic/n > 2^-287 nats")


def check_grid():
    count = 0
    # Parameterize by g and p, check the odds-coordinate identity after
    # squaring the positive cross term. Test the Choi polynomial separately.
    for i in range(1, 10):
        g = Q(i, 20)
        for j in range(1, 11):
            p = Q(j, 20)
            a, c = g*(1-p), g*p
            b, d = 1-a, 1-c
            h, eta = a*c, 1-g
            for k in range(1, 20):
                x = Q(k, 20)
                y = c+eta*x
                t, r = x/(1-x), x*(1-x)
                D = y*(1-y)
                require(D/r == a*b*t + c*d/t + eta + 2*h)
                require(a*b*c*d == h*(eta+h))
                for w in (Q(1, 5), Q(1), Q(7)):
                    # Diagonal input, corner block times two scalar factors.
                    det = ((w+d*(1-x))*(w+b*x)-eta*r)*(w+a*x)*(w+c*(1-x))
                    s = w*(1+w)
                    require(det == w*w*(s+D-(1-2*g)*r-2*h*r)+h*r*w+(h*r)**2)
                count += 1
    print(count, "exact grid points")


def check_width():
    # Independent binary entropy sign tests by integer exponentiation.
    for q, m, below in [(282, 2563, True), (745, 6771, False)]:
        # 2 H(q/m) < log 2 iff m^(2m) < 2^m q^(2q) (m-q)^(2(m-q)).
        left = m**(2*m)
        right = (q**(2*q)*(m-q)**(2*(m-q))) << m
        require(left < right if below else left > right)
        g = Q(4*q*(m-q), m*m)
        require(Q(56479,10000) < 4*(1-2*g)/g**2 < Q(56482,10000))
    require(4*(Q(2,5)-Q(1,1+Q(1553,1000))) > Q(33,1000))
    require(Q(1553,1000)**2 < 1+Q(56479,40000))
    print("K0 bracket and width > 33 P/1000")


def check_flags():
    # Each column records output coefficients on matrix units E00,E01,E10,E11.
    # Choose rational sqrt(1-g). Check the flagged mixture and composition
    # on populations, and each transverse multiplier via its square.
    def channel(ret, bath):
        g = 1 - ret**2
        c, a = g*bath, g*(1-bath)
        return ((1-c, 0, 0, c), (0, ret, 0, 0),
                (0, 0, ret, 0), (a, 0, 0, 1-a))

    for ret in (Q(1, 2), Q(4, 5), Q(9, 10)):
        for p, q in ((Q(1, 10), Q(1, 2)), (Q(1, 4), Q(1, 3))):
            g = 1 - ret**2
            w = (q-p)/(1-2*p)
            t = g*(q-p)/(p+g*(q-p))
            gp = g*q/(p+g*(q-p))
            cold, hot = channel(ret, p), channel(ret, q)
            for i, j in product(range(4), repeat=2):
                require((1-w)*cold[i][j]+w*cold[3-i][3-j] == hot[i][j])
            for i in (0, 3):
                require((1-t)*hot[i][3] == gp*p+(1-gp)*(i == 3))
            require(ret**2*(1-t) == 1-gp)
            require(gp/(1-gp) == g/(1-g)*q/p)

    # Direct alternating sum over all two-qubit branch maps on all matrix
    # units. This tests the linear identity even for entangled inputs.
    maps = (cold, channel(ret, 1-p))
    signs = (1, 0, 0, -1)
    for i, j, k, l in product(range(4), repeat=4):
        actual = sum((-1)**(s+t)*maps[s][i][k]*maps[t][j][l]
                     for s, t in product(range(2), repeat=2))
        expected = (g*(1-2*p))**2*(i in (0, 3))*(j in (0, 3))*signs[k]*signs[l]
        require(actual == expected)
    print("6 mixture and composition tests, 256 two-copy parity coefficients")


def check_coherent_inputs():
    # det(tI + J(rho^T tensor I)) equals the congruence determinant by
    # Sylvester's identity. Real off-diagonals suffice by phase covariance.
    from itertools import permutations
    perms = list(permutations(range(4)))
    count = 0
    for ret, p, u in product((Q(1,2), Q(4,5), Q(9,10)),
                             (Q(1,10), Q(1,2)), (Q(1,10), Q(2,5))):
        x = Q(1, 5)
        g = 1-ret**2
        a, c = g*(1-p), g*p
        J = ((1-c, 0, 0, ret), (0, c, 0, 0),
             (0, 0, a, 0), (ret, 0, 0, 1-a))
        R = ((1-x, 0, u, 0), (0, 1-x, 0, u),
             (u, 0, x, 0), (0, u, 0, x))
        r = x*(1-x)-u*u
        y = c+ret**2*x
        D, z = y*(1-y)-ret**2*u*u, a*c*r
        for t in range(5):
            M = [[t*(i == j)+sum(J[i][k]*R[k][j] for k in range(4))
                  for j in range(4)] for i in range(4)]
            det = 0
            for perm in perms:
                inv = sum(perm[i] > perm[j] for j in range(4) for i in range(j))
                det += (-1)**inv*prod(M[i][perm[i]] for i in range(4))
            require(det == t**4+t**3+(D-(1-2*g)*r-2*z)*t*t+z*t+z*z)
        count += 1
    print(count, "coherent mixed or pure inputs, five polynomial evaluations each")


if __name__ == "__main__":
    check_block()
    check_grid()
    check_width()
    check_flags()
    check_coherent_inputs()
