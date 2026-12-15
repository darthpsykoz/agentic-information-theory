"""Independent rational checks for the BSC and Z-channel audit. Use python3 -B."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import factorial, log2, sqrt


def example_rates():
    """Floating-point reproduction only, not used for any inequality."""
    def entropy(t):
        return -t*log2(t) - (1-t)*log2(1-t)

    z = sqrt(3/4)
    q = z/(1+z)
    return (entropy(0.5-sqrt(q*(1-q))),
            1-entropy(0.5/(0.5+z)), 1-(1+z)*entropy(q)/2)


def exp_bounds(x):
    assert 0 <= x <= 6
    total = sum(x**j / factorial(j) for j in range(31))
    return total, total + 2*x**31/factorial(31)


def scalar_checks():
    # Lambda, A and c in the reveal proof
    lam = Q(9, 5)
    lo, hi = exp_bounds(lam)
    assert Q('.165') < 1/hi < 1/lo < Q('.166')
    assert exp_bounds(Q('.587'))[1] < lam < exp_bounds(Q('.588'))[0]
    assert exp_bounds(Q('.50'))[1] < Q(81, 49)
    assert Q('.212')*(Q(49, 81)-Q('.166'))/(lam-Q('.50')) > Q('.070')
    assert Q('.213')*Q('.835')/lam < Q('.099')
    assert 4*Q('.835')*Q('.099') < (1-Q('.099'))**2
    for c in Q('.070'), Q('.099'):
        assert (2*(Q(1, 4)+3*c/4-Q('.182')))**2 < Q('.834')*c
    # Entropy and endpoint bounds
    x, k = Q(1, 8), Q('.252')
    assert (1/(2*k)-1)**2 < 1-x*x
    assert exp_bounds(Q('5.54'))[0]*k*x*x > 1
    assert k*x*Q('6.54') < Q('.207')
    assert 1-x/2+x*x/3-x**3/4 > Q('.942')
    assert 2+2*x*x/(3*(1-x*x)) < Q('2.011')
    assert (Q('.942')-Q('.207'))/(2*Q('2.011')) > Q('.182')
    assert exp_bounds(Q('.69'))[1] < 2
    assert Q('.69')/(1+x) > 1/(2*(1-x))
    # Both order-two comparisons
    assert 1+Q('.8')**2/2 > Q(9, 7)
    assert 1-1/(6*(Q(1, 2)-Q('.8')**2/12)) > Q('.62')
    assert Q(3, 4)-Q(5, 12)*Q('2.011')*x > Q('.62')
    assert Q('.62') > Q('.5') + Q('.207')/2
    assert exp_bounds(Q(1))[1]**2 < 8


def power(x, r, upper):
    """Outward enclosure of rational x**r by exact integer comparison."""
    assert 0 <= x <= 1 and r > 0
    if x in (0, 1):
        return x
    scale = 10**24
    lo, hi = 0, scale
    m, n = r.numerator, r.denominator
    goal = (x.numerator**m * scale**n) // x.denominator**m
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**n <= goal:
            lo = mid
        else:
            hi = mid
    return Q(hi if upper else lo, scale)


def power_sum(rows, w, alpha, upper):
    return sum(power((1-w)*power(u, alpha, upper) + w*power(v, alpha, upper),
                     1/alpha, upper) for u, v in zip(*rows))


def tilted_checks():
    count = 0
    for p in map(Q, ['.0001', '.01', '.125', '.25', '.4', '.49', '.4999']):
        b = 4*p*(1-p)
        for rho in (Q(1, 10), Q(1, 3), Q(1, 2), Q(3, 4), Q(9, 10)):
            for w in (Q('.354'), Q('.368'), Q('.4'), Q('.45'), Q('.5')):
                alpha = 1/(1+rho)
                bsc = power_sum(((1-p, p), (p, 1-p)), w, alpha, True)
                zed = power_sum(((Q(1), Q(0)), (b, 1-b)), w, alpha, False)
                assert bsc < zed, (p, w, rho)
                count += 1
    return count


def code_checks():
    # Integer numerators with denominator 4**n, b=3/4, p=1/4.
    count = 0
    for n in range(1, 7):
        for k in range(n+1):
            words = [x for x in range(2**n) if x.bit_count() == k]
            for code in combinations_with_replacement(words, 3):
                count += 1
                correct_b = correct_z = 0
                decisions = []
                for y in range(2**n):
                    distances = [(x ^ y).bit_count() for x in code]
                    i = distances.index(min(distances))
                    decisions.append(i)
                    bsc = [3**(n-d) for d in distances]
                    zed = [0 if (y & ~x) else 4**(n-k)*3**(k-y.bit_count())
                           for x in code]
                    assert bsc[i] == max(bsc) and zed[i] == max(zed)
                    correct_b += bsc[i]
                    correct_z += zed[i]
                for y, i in enumerate(decisions):
                    diff = y ^ code[i]
                    while diff:
                        bit = diff & -diff
                        assert decisions[y ^ bit] == i
                        diff ^= bit
                union = sum(Q(3, 4)**((x ^ y).bit_count()//2)
                            for i, x in enumerate(code) for y in code[i+1:])
                assert 3*4**n-min(correct_b, correct_z) <= 2*union*4**n
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required.')
    scalar_checks()
    print('Scalar comparisons passed.')
    print('Strict Gallager comparisons:', tilted_checks())
    print('Constant-weight indexed triples:', code_checks())
    print('Example r, t_B, t_Z in bits (floating point):', example_rates())
