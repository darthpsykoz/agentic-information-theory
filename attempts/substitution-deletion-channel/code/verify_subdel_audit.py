"""Independent exact checks for the joint substitution/deletion audit. Python 3."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial


def constants():
    # pi/4 = atan(1/2)+atan(1/3). Eight terms give lower bounds.
    pi_lo = 4 * sum(Q((-1)**j, (2*j+1)*b**(2*j+1))
                    for b in (2, 3) for j in range(8))
    root = Q(1772, 1000)
    assert pi_lo > root**2
    assert Q(1, 3) + 3 / (2*pi_lo) < Q(811, 1000)
    # Eight-term integrated Taylor minorant. Only positive terms use root.
    psi_lo = sum(3**(2*m+1)*2*root/(4**(2*m+2)*factorial(m+1))
                 - Q(3**(2*m+2)*factorial(m+1),
                     4**(m+1)*factorial(2*m+3)) for m in range(4))
    z = Q(5, 12)
    assert psi_lo > z
    length, width = Q(7, 5), Q(207, 250)
    assert width**2 < length**3/4
    d = 3*width/8
    # d(1-f)^2 + (z*f+(z*f)^2/2)/length
    lo = d - (2*d - z/length)**2 / (4*(d + z*z/(2*length)))
    assert lo > Q(6, 25)
    print('Exact scalar lower certificate:', lo)


def bridge():
    # Conditional on k successes the offsets form a hypergeometric bridge.
    cases = 0
    for n in range(2, 13):
        for k in range(n+1):
            paths = []
            for kept in combinations(range(n), k):
                paths.append([n*sum(t < i for t in kept) - k*i
                              for i in range(n+1)])
            assert len(paths) == comb(n, k)
            for i in range(n+1):
                assert sum(v[i] for v in paths) == 0
                for j in range(i, n+1):
                    assert (n-1)*sum(v[i]*v[j] for v in paths) == (
                        len(paths)*k*(n-k)*i*(n-j))
                    cases += 1
    print('Bridge covariance entries:', cases)


def shifted_windows():
    # Every interior grid point appears once per local offset.
    cases = 0
    for n in range(2, 61):
        for h in range(1, n//2+1):
            seen = [[0]*h for _ in range(n)]
            for shift in range(h):
                for start in range(shift, n-h+1, h):
                    for r in range(h):
                        seen[start+r][r] += 1
            assert all(row == [1]*h for row in seen[h:n-h])
            cases += 1
    print('Partition tests:', cases)


def lattice():
    # Two possible uniform locations per lattice site, or no observation.
    # Compute direct first and second factorial integrals and count variances.
    cases = 0
    for n in range(1, 6):
        for q in (Q(1, 4), Q(1, 2), Q(9, 10)):
            mass = [1-q, q/2, q/2]
            singles = [Q(0)]*(2*n)
            pairs = [[Q(0)]*(2*n) for _ in singles]
            for outcomes in product(range(3), repeat=n):
                prob = Q(1)
                loc = []
                for i, event in enumerate(outcomes):
                    prob *= mass[event]
                    if event:
                        loc.append(2*i+event-1)
                for i in loc:
                    singles[i] += prob
                for i, j in combinations(loc, 2):
                    pairs[i][j] += prob
            assert all(v == q/2 for v in singles)
            for i, j in combinations(range(2*n), 2):
                assert pairs[i][j] == (0 if i//2 == j//2 else q*q/4)
            for l in range(2*n):
                for r in range(l+1, 2*n+1):
                    mean = (r-l)*q/2
                    var = mean - mean**2 + 2*sum(pairs[i][j] for i, j
                                                 in combinations(range(l, r), 2))
                    assert 0 <= var <= (1-q)*mean+2
                    cases += 1
    print('Jittered lattice intervals:', cases)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    constants()
    bridge()
    shifted_windows()
    lattice()
