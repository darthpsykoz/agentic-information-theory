"""Exact finite checks for the short-memory noisy RLL attempt."""

from fractions import Fraction
from itertools import product


def solve(rows, rhs):
    system = [[Fraction(value) for value in row + [target]]
              for row, target in zip(rows, rhs, strict=True)]
    size = len(system)
    for column in range(size):
        pivot = next(i for i in range(column, size) if system[i][column])
        system[column], system[pivot] = system[pivot], system[column]
        scale = system[column][column]
        system[column] = [entry / scale for entry in system[column]]
        for i, row in enumerate(system):
            if i != column and row[column]:
                scale = row[column]
                system[i] = [entry - scale * other
                             for entry, other in zip(row, system[column], strict=True)]
    return [row[-1] for row in system]


def check_correlations(order, q, pattern):
    words = ["".join(bits) for bits in product("01", repeat=order)
             if "11" not in "".join(bits)]
    size = len(words)
    alternating = {i for i, word in enumerate(words) if "00" not in word}
    start = next(i for i in alternating if words[i][-1] == "0")
    transitions = [[Fraction(0) for _ in words] for _ in words]
    for i, word in enumerate(words):
        if word[-1] == "1":
            zero = Fraction(1)
        elif i == start:
            zero = q
        else:
            zero = Fraction(1 + (i * (pattern + 1) + pattern) % 12, 14)
        transitions[i][words.index(word[1:] + "0")] = zero
        if zero < 1:
            transitions[i][words.index(word[1:] + "1")] = 1 - zero

    stationary = solve(
        [[int(i == j) - transitions[j][i] for j in range(size)]
         for i in range(size - 1)] + [[1] * size],
        [0] * (size - 1) + [1],
    )
    signed = [[-p if words[i][-1] == words[j][-1] == "0" else p
               for j, p in enumerate(row)]
              for i, row in enumerate(transitions)]
    # Signed expectation up to the first hit of A, with value one at A itself.
    hit = solve(
        [[int(i == j) - (signed[i][j] if i != start else 0)
          for j in range(size)] for i in range(size)],
        [int(i == start) for i in range(size)],
    )
    mark = sum(p * value for p, value in zip(signed[start], hit, strict=True))
    d = sum(stationary[i] * transitions[i][j]
            for i in range(size) for j in range(size) if signed[i][j] < 0)
    beta = sum(stationary[i] for i in range(size) if i not in alternating)
    assert beta <= (order - 1) * d
    assert (1 - 2 * q) <= mark <= 1
    assert q * stationary[start] <= d
    # The signed transfer matrix computes the edge-product correlation directly.
    values = [Fraction(1)] * size
    for k in range(129):
        correlation = sum(p * value for p, value in zip(stationary, values, strict=True))
        cycles = k // 2
        for width in (1, 4, 16, 64):
            bound = 4 * beta + Fraction(2, width) * (1 + cycles * (2 * beta + d))
            bound += 4 * width * q
            assert abs(correlation - mark ** cycles) <= bound
        values = [sum(p * value for p, value in zip(row, values, strict=True))
                  for row in signed]
    return 129 * 4


def check_filter(q, strength):
    """Use joint masses indexed by the observed history, then condition."""
    d = q / (2 - q)
    alpha = 1 - q
    levels = [((1 + d) / 2, (1 - d) / 2)]
    checks = 0
    for _ in range(8):
        updated = []
        variance = Fraction(0)
        next_variance = Fraction(0)
        update_variance = Fraction(0)
        for mass_plus, mass_minus in levels:
            mass = mass_plus + mass_minus
            mean = (mass_plus - mass_minus) / mass
            variance += mass * (mean - d) ** 2
            update_variance += mass * strength ** 2 * (1 - mean ** 2) ** 2 / (
                1 - strength ** 2 * mean ** 2
            )
            for y in (-1, 1):
                plus = mass_plus * (1 + y * strength) / 2
                minus = mass_minus * (1 - y * strength) / 2
                posterior = (plus - minus) / (plus + minus)
                assert posterior == (mean + y * strength) / (1 + mean * y * strength)
                result = (q * plus + minus, (1 - q) * plus)
                next_mean = (result[0] - result[1]) / (plus + minus)
                assert next_mean - d == -alpha * (posterior - d)
                next_variance += (plus + minus) * (next_mean - d) ** 2
                updated.append(result)
                checks += 2
        assert next_variance == alpha ** 2 * (variance + update_variance)
        checks += 1
        levels = updated
    return checks


if __name__ == "__main__":
    correlation_checks = sum(
        check_correlations(order, q, pattern)
        for order in range(1, 7)
        for q in (Fraction(0), Fraction(1, 31), Fraction(1, 127), Fraction(1, 1021))
        for pattern in range(3)
    )
    filter_checks = sum(
        check_filter(q, strength)
        for q in (Fraction(1, 3), Fraction(1, 31), Fraction(1, 127))
        for strength in (Fraction(1, 2), Fraction(1, 10), Fraction(1, 101))
    )
    print(f"Passed {correlation_checks} rational return bounds and {filter_checks} filtering identities.")
