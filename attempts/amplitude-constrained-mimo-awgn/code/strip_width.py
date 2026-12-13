"""Exact upper bound for the logistic convolution in the scheduled MIMO attempt."""
from fractions import Fraction as Q

N = 512  # cells of width 1/N, integer centers in units of 1/N
S = 10**12
B = Q(111, 25)
lam = Q(29, 50)


def exp_lower(x):
    """Lower bound on exp(x), x >= 0, by downward-rounded Taylor terms."""
    term = total = S
    for k in range(1, 81):
        term = term * x.numerator // (k * x.denominator)
        total += term
    return Q(total, S)


def upper(x):
    return -((-S * x.numerator) // x.denominator)


def kernel(x):
    return upper(Q(398943, 10**6) * (1 - lam + lam*x*x) / exp_lower(x*x/2))


def logistic(t):
    u = exp_lower(B * abs(t))
    return upper(B * u / (1 + u)**2)


def main():
    assert 2 * Q(314159, 100000) * Q(398943, 10**6)**2 > 1
    assert 2 / exp_lower(4 * B) < Q(1, 10**6)
    assert kernel(Q(4)) * 100 < S
    # For each x=i/N, multiply upper bounds for g(j/N) and k((i-j)/N).
    weights = [logistic(Q(j, N)) for j in range(-4*N, 4*N + 1)]
    values = [kernel(Q(j, N)) for j in range(0, 12*N + 1)]
    table = values[4*N:0:-1] + values
    best = max(sum(a*b for a, b in zip(weights, table[i:i+len(weights)]))
               for i in range(8*N + 1))
    grid = B * Q(best, N*S*S)
    assert grid < Q(9998, 10000)
    # Tail, midpoint quadrature and interpolation between grid points.
    total = grid + B * (Q(1, 10**6) + Q(100, 24*N*N) + Q(6, 8*N*N))
    assert total < Q(9999, 10000)
    print("Grid and continuous upper bounds, rounded up in millionths:",
          -(-grid * 10**6 // 1), -(-total * 10**6 // 1))


if __name__ == "__main__":
    main()
