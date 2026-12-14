"""Certified entropy-rate intervals for two hidden states, using rational arithmetic."""
import argparse
from fractions import Fraction
from math import ceil, floor, lcm


def log_series(x, terms):
    """Truncated log(x) at 1 <= x <= 2, with tail at most 9**(-terms)."""
    z = (x - 1) / (x + 1)
    power = z
    total = Fraction(0)
    for i in range(terms):
        total += power / (2 * i + 1)
        power *= z * z
    return 2 * total


def log_approx(x, log_two, terms):
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    scaled = x / (Fraction(2) ** exponent)
    if scaled < 1:
        scaled *= 2
        exponent -= 1
    return log_series(scaled, terms) + exponent * log_two


def taylor_matrix(offset, slope, outputs, degree):
    # A column is the Taylor expansion of L(z**j). Each branch advances j
    # by multiplying by one linear fractional function.
    transition_denominator = lcm(offset.denominator, slope.denominator)
    h = int(offset * transition_denominator)
    a = int(slope * transition_denominator)
    branch_denominators = [
        c.denominator * b.denominator ** (2 * degree + 1) for c, b in outputs
    ]
    shared = lcm(*branch_denominators)
    denominator = transition_denominator**degree * shared
    matrix = [[0] * (degree + 1) for _ in range(degree + 1)]
    transition_powers = [transition_denominator**j for j in range(degree + 1)]
    for (c, b), branch_denominator in zip(outputs, branch_denominators):
        numerator, base = b.as_integer_ratio()
        base_powers = [base**i for i in range(2 * degree + 2)]
        constant = h * base + a * numerator
        linear = a * base + h * numerator
        previous = [0] * (degree + 1)
        previous[0] = base
        if degree:
            previous[1] = numerator * base
        for j in range(degree + 1):
            weight = (shared // branch_denominator) * c.numerator
            weight *= transition_powers[degree - j]
            for i, coefficient in enumerate(previous):
                matrix[i][j] += coefficient * weight * base_powers[2 * degree - i - j]
            current = [constant * previous[0]]
            for i in range(1, degree + 1):
                current.append(
                    constant * previous[i]
                    + base * linear * previous[i - 1]
                    - numerator * current[i - 1]
                )
            previous = current
    return denominator, matrix


def entropy_interval(flip_plus, flip_minus, emit_plus, emit_minus, bits):
    """Return an exact rational interval in bits and (window, degree, working bits)."""
    flip_plus, flip_minus = Fraction(flip_plus), Fraction(flip_minus)
    emit_plus = tuple(map(Fraction, emit_plus))
    emit_minus = tuple(map(Fraction, emit_minus))
    if not (bits >= 1 and 0 < flip_plus < 1 and 0 < flip_minus < 1):
        raise ValueError("need positive transitions and at least one bit")
    if not (
        len(emit_plus) == len(emit_minus)
        and sum(emit_plus) == sum(emit_minus) == 1
        and min(emit_plus + emit_minus) >= 0
    ):
        raise ValueError("emission rows must be probability vectors")
    outputs = [
        ((p + q) / 2, (p - q) / (p + q))
        for p, q in zip(emit_plus, emit_minus) if p + q
    ]
    offset = flip_minus - flip_plus
    slope = 1 - flip_plus - flip_minus
    radius = abs(offset) + abs(slope)
    margin = 1 - radius
    stationary = offset / (1 - slope)
    alphabet = len(outputs)
    norm_bound = 2 * alphabet + 2
    budget = Fraction(1, (norm_bound + 1) << (bits + 5))

    window = 0
    history_error = 2 * (alphabet + 1 + 1 / margin) / margin
    while history_error > budget:
        history_error *= radius
        window += 1

    degree = 0
    analytic_error = (8 * window + 2) * norm_bound * 2 * radius / margin
    while analytic_error > budget:
        analytic_error *= radius
        degree += 1

    working_bits = 1
    while (8 * (window + 1) * (degree + 1)) > (1 << working_bits) * margin * budget:
        working_bits += 1
    scale = 1 << working_bits
    log_budget = min(budget, Fraction(1, scale))
    log_factor = max(c.denominator.bit_length() + 2 for c, _ in outputs)
    terms = 1
    while log_factor > log_budget * 9**terms:
        terms += 1
    log_two = log_series(Fraction(2), terms)
    log_error = Fraction(1, 9**terms)

    coeff = [Fraction(0)] * (degree + 1)
    for c, b in outputs:
        log_c = log_approx(c, log_two, terms)
        coeff[0] -= c * log_c
        if degree:
            coeff[1] -= c * b * (log_c + 1)
        power = b * b
        for j in range(2, degree + 1):
            coeff[j] += (-1 if j % 2 == 0 else 1) * c * power / (j * (j - 1))
            power *= b

    denominator, matrix = taylor_matrix(offset, slope, outputs, degree)
    # Python's // is floor, including for negative coefficients.
    vector = [floor(value * scale) for value in coeff]
    for _ in range(window):
        vector = [
            sum(coefficient * value for coefficient, value in zip(row, vector)) // denominator
            for row in matrix
        ]
    value = Fraction(0)
    for coefficient in reversed(vector):
        value = value * stationary + coefficient
    value /= scale

    error = history_error + analytic_error + Fraction(8 * (window + 1) * (degree + 1), scale) / margin
    lower = max(0, value - error) / (log_two + log_error)
    upper = (value + error) / log_two
    assert 0 <= upper - lower <= Fraction(1, 1 << bits)
    return lower, upper, (window, degree, working_bits)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alpha", type=Fraction, default=Fraction(1, 10))
    parser.add_argument("--noise", type=Fraction, default=Fraction(1, 10))
    parser.add_argument("--bits", type=int, default=128)
    args = parser.parse_args()
    same, flip = 1 - args.noise, args.noise
    lower, upper, sizes = entropy_interval(
        args.alpha, args.alpha, [same, flip], [flip, same], args.bits,
    )
    # Round each endpoint outwards on a decimal grid.
    digits = len(str(1 << args.bits)) + 2
    grid = 10**digits
    lo = floor(lower * grid)
    hi = ceil(upper * grid)
    for value in (lo, hi):
        integer, decimal = divmod(value, grid)
        print(f"{integer}.{decimal:0{digits}d}")
    print(f"window={sizes[0]} degree={sizes[1]} working_bits={sizes[2]}")


if __name__ == "__main__":
    main()
