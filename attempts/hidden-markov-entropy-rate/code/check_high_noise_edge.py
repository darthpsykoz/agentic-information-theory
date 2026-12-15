"""Exact checks for the high-noise singularity calculation. Python 3 stdlib."""

from fractions import Fraction as Q
from math import comb

from referee_poles_exact import kernel_coeffs


def moments(a, order):
    """Original filter recursion in t=b^2, independent of the second derivative."""
    height = order // 2
    m = [[Q(0)] * (order + 1) for _ in range(height + 1)]
    m[0][0] = Q(1)
    kernels = [None] + [kernel_coeffs(i, order) for i in range(1, height + 1)]
    for k in range(1, order):
        for i in range(1, min(height, k, order - k) + 1):
            x = a ** (2 * i)
            m[i][k] = x / (1 - x) * sum(
                w * m[j][k - r] for (j, r), w in kernels[i].items()
                if 1 <= r <= k and j <= height and w
            )
    return [sum(m[i][k - i] / (2 * i * (2 * i - 1))
                for i in range(1, k // 2 + 1)) for k in range(order + 1)]


def edge(a, i, j):
    """Entries of the unrestricted transfer matrix, indexed by powers of h."""
    terms = {}
    for u in range(min(i, j) + 1):
        w = comb(i, u) * comb(i + j - u + 2, j - u) * a ** u
        for r in range(3):
            e = i + j - 2 * u + 2 * r
            terms[e] = terms.get(e, 0) + w * comb(2, r) * a ** (2 - r)
    return terms


def entropy(a, order):
    """Sum all lengths by removing the zero-cost loop at each even index."""
    indices = range(0, order - 1, 2)
    entries = {(i, j): edge(a, i, j) for i in indices for j in indices}
    v = {j: [Q(0)] * (order + 1) for j in indices}
    result = [Q(0)] * (order + 1)
    for k in range(1, order):
        for j in indices:
            end = 1 + j // 2
            if end <= k <= order - end:
                incoming = sum(w * v[i][k - e // 2] for i in indices
                               for e, w in entries[i, j].items() if 0 < e <= 2 * k)
                v[j][k] = (int(k == end) + incoming) / (1 - a ** (j + 2))
                result[k + end] += v[j][k] / ((j + 1) * (j + 2))
    return result


def product(x, y, degree):
    return [sum(x[j] * y[k - j] for j in range(k + 1)) for k in range(degree + 1)]


def check_bridges(a, order, steps):
    """Compare full and even paths to the closed full formula and parity bounds."""
    indices = range(order + 1)
    entries = {(i, j): edge(a, i, j) for i in indices for j in indices}

    def advance(v, even):
        out = [[Q(0)] * (2 * order + 1) for _ in indices]
        for i in indices:
            for k in range(i, 2 * order - i + 1, 2):
                if not v[i][k]:
                    continue
                for j in range(0, order + 1, 2 if even else 1):
                    for e, w in entries[i, j].items():
                        if k + e + j <= 2 * order:
                            out[j][k + e] += w * v[i][k]
        return out

    full = [[Q(0)] * (2 * order + 1) for _ in indices]
    full[0][0] = Q(1)
    restricted = full
    # Bottom-right entry C and top-right entry h*B of the matrix power.
    c = [Q(1)] + [Q(0)] * order
    b = [Q(0)] * (order + 1)
    for n in range(1, steps + 1):
        full = advance(full, False)
        restricted = advance(restricted, True)
        c, b = ([c[0]] + [c[i] - b[i - 1] for i in range(1, order + 1)],
                [a * b[i] + c[i] for i in indices])
        cube = product(product(c, c, order), c, order)
        lhs = product(cube, full[0][::2], order)
        for k in indices:
            assert lhs[k] == comb(2 * n, k) * a ** (2 * n - k), (a, n, k)
            assert 0 <= restricted[0][2 * k] <= full[0][2 * k]
        # At h=c_critical, full exponents have a known sum. Truncated
        # nonnegative coefficients alone only certify a lower bound.
        h = (1 - a) / 2
        d = 1 - h
        assert sum(full[0][2 * k] * h ** (2 * k) for k in indices) <= d ** n / (1 + n * h / d) ** 3


if __name__ == "__main__":
    for a in (Q(1, 10), Q(1, 2), Q(4, 5), Q(19, 20)):
        original = moments(a, 24)
        transformed = entropy(a, 24)
        for k in range(2, 25):
            assert transformed[k] == original[k] / (-a) ** k > 0, (a, k)
        check_bridges(a, 12, 9)
        print(f"a={a}, t radius={(1-a)**2/(4*a)}: 23 entropy and 117 bridge coefficients passed")
