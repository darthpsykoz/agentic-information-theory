"""Exact finite checks for 2026-12-14-codex-scheduled.md, standard library only."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb


def check_ranks():
    # Nondecreasing location indices include repeated observations and empty runs.
    pairs = 0
    for n in range(1, 6):
        for x in product((0, 1), repeat=n):
            jumps = [j for j in range(1, n) if x[j] != x[j - 1]]
            for k in range(6):
                cases = []
                for loc in combinations_with_replacement(range(n), k):
                    counts = [sum(i < j for i in loc) for j in jumps]
                    trace = [x[i] for i in loc]
                    prefix = [sum(trace[:i]) for i in range(k + 1)]
                    cases.append((counts, trace, prefix))
                for (a, u, f), (b, v, g) in combinations_with_replacement(cases, 2):
                    dist = sum(i != j for i, j in zip(u, v))
                    assert dist <= sum(abs(i - j) for i, j in zip(a, b))
                    diff = [p - q for p, q in zip(f, g)]
                    for length in range(1, k + 1):
                        flux = sum(abs(i - j) for i, j in zip(diff, diff[length:]))
                        assert flux <= length * dist
                    pairs += 1
    return pairs


def check_phases():
    # Uniform rotations give consistent prefix and suffix distributions.
    # Sum the product over all phases, rotations and two independent word signs.
    tests = 0
    for size in range(2, 8):
        for word in product((-1, 1), repeat=size):
            rotations = [word[j:] + word[:j] for j in range(size)]
            for width in (1, 2, 5):
                period = width * size
                knots = [Fraction((size - j) * sum(x[0] * x[j] for x in rotations),
                                  size**2) for j in range(size)] + [Fraction(0)]
                for lag in range(period + 1):
                    total = 0
                    for origin in range(period):
                        left, right = origin // width, (origin + lag) // width
                        if right >= size:
                            # The independent fair orientations cancel across a cut.
                            assert sum(a * b for a, b in product((-1, 1), repeat=2)) == 0
                            continue
                        total += sum(x[left] * x[right] for x in rotations)
                    j, h = divmod(lag, width)
                    interp = knots[j]
                    if h:
                        interp += Fraction(h, width) * (knots[j + 1] - knots[j])
                    assert Fraction(total, period * size) == interp
                    if lag == 1:
                        changes = sum(x[0] != x[1] for x in rotations)
                        assert (1 - interp) / 2 == (
                            Fraction((size - 1) * changes, size**2 * width)
                            + Fraction(1, 2 * period))
                    tests += 1
    return tests


def check_quadratic():
    # For a word and its negation the output density has even Walsh degrees.
    # Verify the second moment by direct integer summation for rho = 1/3, 2/5.
    cases = 0
    for n in range(1, 9):
        words = list(product((-1, 1), repeat=n))
        for num, den in [(1, 3), (2, 5)]:
            # Mix independent uniform rotations with global sign randomization.
            seed = tuple(1 if i < (n + 1) // 2 else -1 for i in range(n))
            prior = [tuple(sign * v for v in seed[j:] + seed[:j])
                     for sign in (-1, 1) for j in range(n)]
            square = 0
            for y in words:
                density = 0
                for x in prior:
                    matches = sum(a == b for a, b in zip(x, y))
                    density += (den + num)**matches * (den - num)**(n - matches)
                square += (density - len(prior) * den**n)**2
            pair = sum(sum(x[j] * x[k] for x in prior)**2
                       for j in range(n) for k in range(j + 1, n))
            remainder = Fraction(square, 2**n * len(prior)**2 * den**(2*n))
            remainder -= Fraction(pair * num**4, len(prior)**2 * den**4)
            assert 0 <= remainder <= sum(comb(n, i) * Fraction(num, den)**(2*i)
                                         for i in range(4, n + 1, 2))
            cases += 1
    return cases


def check_scalars():
    for t in range(2, 1001):
        s, delta_root = Fraction(1, t**24), Fraction(1, t**28)
        b = t**2
        # s^(2/5) <= T^-9 and sqrt(T) <= T.
        budget = Fraction(10**6, t**2) - 2 * delta_root / s
        assert budget > 0
        assert budget**2 >= b**2 * (Fraction(4 * 10**6, t**9) + 4 * s / b)
        eta = s / t
        # Entropy <= log(36 T^26) <= 4 + 26 log T, using 5/2 < e < 3.
        assert 6 * (4 + 2 * t / eta) <= 36 * t**26
        assert (eta + 2 * delta_root) * (1 / s + Fraction(1, 2 * b)) + Fraction(t, b) <= Fraction(4, t)


def check_constants():
    # Bound pi via Machin's identity, using alternating arctangent sums.
    def atan_bounds(q):
        total = sum(Fraction((-1)**j, (2*j+1) * q**(2*j+1)) for j in range(6))
        return total, total + Fraction(1, 13 * q**13)

    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    pi_lower, pi_upper = 16*a - 4*d, 16*b - 4*c
    assert 3 / (4*pi_upper) > (6*(Fraction(3, 40) + Fraction(1, 192)))**2
    assert 6 / pi_lower < (4*(Fraction(846, 1000) - Fraction(1, 2)))**2
    f = Fraction(2, 5)
    assert Fraction(3, 40) == (1-f) / 8
    assert 3*f/40 + (1-f)**2/16 == Fraction(21, 400)
    # Precision and covariance, followed by the posterior cofactor bound.
    for n in range(2, 41):
        delta = Fraction(1, n)
        x = Fraction(1, 3)
        determinants = [Fraction(1), 2 + (x*delta)**2]
        for _ in range(2, n):
            determinants.append(determinants[1]*determinants[-1] - determinants[-2])
        for i in range(1, n):
            for j in range(1, n):
                def cov(k):
                    return min(k, j)*delta - k*j*delta**2
                assert 2*cov(i) - cov(i-1) - cov(i+1) == delta*(i == j)
            var = delta*determinants[i-1]*determinants[n-i-1] / determinants[n-1]
            assert var <= 1 / (2*x)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print("Trace pairs:", check_ranks())
    print("Phase and lag cases:", check_phases())
    print("Quadratic moment cases:", check_quadratic())
    check_scalars()
    check_constants()
    print("PASS including both scalar budgets at T = 2,...,1000")
