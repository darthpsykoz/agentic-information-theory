"""Certify the scalar inequalities for the BSC–Z reliability reduction."""

from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from math import factorial


DOWN = Context(prec=36, rounding=ROUND_FLOOR)
UP = Context(prec=36, rounding=ROUND_CEILING)
NEAREST = Context(prec=36, rounding=ROUND_HALF_EVEN)


class Interval:
    def __init__(self, lower, upper=None):
        self.lower = Decimal(lower)
        self.upper = self.lower if upper is None else Decimal(upper)
        assert self.lower <= self.upper

    def __add__(self, other):
        other = interval(other)
        return Interval(DOWN.add(self.lower, other.lower), UP.add(self.upper, other.upper))

    __radd__ = __add__

    def __neg__(self):
        return Interval(self.upper.copy_negate(), self.lower.copy_negate())

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        other = interval(other)
        pairs = [(a, b) for a in (self.lower, self.upper) for b in (other.lower, other.upper)]
        return Interval(min(DOWN.multiply(*pair) for pair in pairs),
                        max(UP.multiply(*pair) for pair in pairs))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = interval(other)
        assert other.lower > 0
        return self * Interval(DOWN.divide(1, other.upper), UP.divide(1, other.lower))

    def __rtruediv__(self, other):
        return interval(other) / self

    def log(self):
        assert self.lower > 0
        return Interval(NEAREST.next_minus(NEAREST.ln(self.lower)),
                        NEAREST.next_plus(NEAREST.ln(self.upper)))

    def exp(self):
        return Interval(NEAREST.next_minus(NEAREST.exp(self.lower)),
                        NEAREST.next_plus(NEAREST.exp(self.upper)))

    def sqrt(self):
        assert self.lower > 0
        return Interval(NEAREST.next_minus(NEAREST.sqrt(self.lower)),
                        NEAREST.next_plus(NEAREST.sqrt(self.upper)))


def interval(value):
    return value if isinstance(value, Interval) else Interval(value)


TERMS = 30
EXP_COEFFICIENTS = [1 / Interval(factorial(k + 1)) for k in range(TERMS)]
LOG_COEFFICIENTS = [1 / Interval(k + 1) for k in range(TERMS)]
SERIES_TAIL = Interval(0, UP.divide(1, 2 ** (TERMS - 2)))
LOG_2 = Interval(2).log()


def polynomial_and_derivative(x, coefficients):
    """Enclose a series and its derivative for 0 <= x <= 1/2."""
    assert x.lower >= 0 and x.upper <= Decimal('0.5')
    value, derivative = coefficients[-1], Interval(0)
    for coefficient in reversed(coefficients[:-1]):
        derivative = derivative * x + value
        value = value * x + coefficient
    return value + SERIES_TAIL, derivative + SERIES_TAIL


def gallager_difference(rho, b, log_b, log_good, log_bad):
    """Enclose H and dH/drho at the matched BSC parameter."""
    beta = 1 + rho
    x = -log_b * rho / beta
    dx = -log_b / (beta * beta)
    exprel, dexprel = polynomial_and_derivative(x, EXP_COEFFICIENTS)
    factor = -b * log_b / (1 - b)
    t = factor * exprel / beta
    dt = (factor * dexprel * dx - t) / beta
    raw_u = rho * t
    # Exactly u=(b**(1/beta)-b)/(1-b) <= sqrt(b)/(1+sqrt(b)) < 1/2.
    u = Interval(raw_u.lower, min(raw_u.upper, Decimal('0.5')))
    du = t + rho * dt
    ell, dell = polynomial_and_derivative(u, LOG_COEFFICIENTS)
    k = (-t * ell).exp()
    dk = -k * (dt * ell + t * dell * du)

    def tilted(log_probability):
        value = (log_probability / beta).exp()
        return value, -value * log_probability / (beta * beta)

    s, ds = tilted(log_b)
    a, da = tilted(log_good)
    d, dd = tilted(log_bad)
    g, dg = 1 - s * k, -ds * k - s * dk

    def term(value, derivative):
        log_value = value.log()
        power = (beta * log_value).exp()
        return power, power * (log_value + beta * derivative / value)

    first, dfirst = term(a * g + d * k, da * g + a * dg + dd * k + d * dk)
    second, dsecond = term(d * g + a * k, dd * g + d * dg + da * k + a * dk)
    return 1 + (1 - s) * k - first - second, (1 - s) * dk - ds * k - dfirst - dsecond


def entropy(p):
    return (-p * p.log() - (1 - p) * (1 - p).log()) / LOG_2


def check_rates(b, p):
    z = b.sqrt()
    q = z / (1 + z)
    cutoff = 1 - (1 + z).log() / LOG_2
    first_lp = entropy(Interval('0.5') - (q * (1 - q)).sqrt())
    z_critical = 1 - (1 + z) * entropy(q) / 2
    b_critical = 1 - entropy(p.sqrt() / (p.sqrt() + (1 - p).sqrt()))

    # The low-rate cutoff from the earlier Z-channel reveal theorem.
    lam = Interval('1.8')
    decay = (-lam).exp()
    a = 1 - decay
    c = (lam - 1 - lam.log()) * (b - decay) / (lam + b.log())
    reveal = -b.log() / LOG_2 * (Interval('0.25') - (a * c).sqrt() / 2 + 3 * c / 4)
    assert (cutoff - first_lp - reveal).lower > 0
    assert (b_critical - first_lp).lower > 0
    assert (z_critical - b_critical).lower > 0
    assert (b / (1 + b) - p).lower > 0


def check_orders(b, p):
    parameters = b, b.log(), (1 - p).log(), p.log()
    covered = 0

    def cover(lower, upper, depth, endpoint=0):
        nonlocal covered
        assert depth <= 14, (b.lower, b.upper, lower, upper)
        center = (lower + upper) / 2
        # Start with short panels to keep both tilted column sums positive.
        if upper - lower <= Decimal("0.03125"):
            _, derivative = gallager_difference(Interval(lower, upper), *parameters)
            if endpoint == -1:
                certified = derivative.lower > 0
            elif endpoint == 1:
                certified = derivative.upper < 0
            else:
                value, _ = gallager_difference(Interval(center), *parameters)
                enclosure = value + derivative * Interval(lower - center, upper - center)
                certified = enclosure.lower > 0
            if certified:
                covered += 1
                return
        cover(lower, center, depth + 1, endpoint)
        cover(center, upper, depth + 1, endpoint)

    cover(Decimal(0), Decimal("0.125"), 0, endpoint=-1)
    cover(Decimal("0.125"), Decimal("0.875"), 0)
    cover(Decimal("0.875"), Decimal(1), 0, endpoint=1)
    return covered


def main():
    panels = 0
    for numerator in range(7400, 7600):
        b = Interval(Decimal(numerator) / 10000, Decimal(numerator + 1) / 10000)
        p = (1 - (1 - b).sqrt()) / 2
        check_rates(b, p)
        panels += check_orders(b, p)
    print(f'Certified 200 noise intervals and {panels} joint noise/order panels.')


if __name__ == '__main__':
    main()
