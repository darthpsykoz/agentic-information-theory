"""Exact checks for the 2026-12-12 influence and orbit-density argument.

From repository root run
    python3 attempts/union-closed-sets-conjecture/code/orbit_density.py
No external packages or floating-point arithmetic are needed.
"""
from fractions import Fraction
from itertools import combinations


def ceil_div(a, b):
    return (a + b - 1) // b


def kernel_upper(m, r, steps=1024, scale=1 << 48):
    """Upper bound for 2 * integral_0^1 (m/r)^s / (1+s)^2 ds."""
    assert 0 < m < r
    lo, hi = 0, scale
    target = m * scale**steps
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if r * mid**steps >= target:
            hi = mid
        else:
            lo = mid
    assert r * hi**steps >= target
    # The integrand is convex. Integrate the chords, rounding upwards.
    power = scale
    total = 0
    for j in range(steps + 1):
        weight = 1 if j in (0, steps) else 2
        total += weight * ceil_div(power * steps**2, (steps + j)**2)
        power = ceil_div(power * hi, scale)
    return Fraction(total, scale * steps)


def check_thresholds():
    # exceptional coordinates, minimum remaining orbit, density in thousandths
    for k, r, numerator in (
        (0, 16, 331), (0, 32, 259), (0, 100, 195), (0, 1000, 133),
        (0, 10**6, 69), (1, 10000, 131), (2, 10**9, 63),
    ):
        m = 1 << k
        upper = kernel_upper(m, r)
        a = Fraction(numerator, 1000)
        assert 2 * m * upper < 1
        assert 2 * m * a < 1 and upper < 2 * a * (1 - m * a)
        print(f"k={k} r={r} K <= {ceil_div(10**6 * upper.numerator, upper.denominator)}"
              f"/1000000; density {a} suffices")


def check_family(family, n):
    cube = 1 << n
    bits = [1 << i for i in range(n)]
    losses = [sum((x | b) not in family for x in family) for b in bits]
    gains = [sum((x ^ b) not in family for x in family if x & b) for b in bits]
    surplus = [2 * sum(bool(x & b) for x in family) - len(family) for b in bits]
    assert [u - d for u, d in zip(gains, losses)] == surplus
    assert 2 * sum(losses) <= cube
    for head in range(cube - 1):
        tail = (cube - 1) ^ head
        directions = [i for i, b in enumerate(bits) if b & tail]
        fibers = {x: set() for x in range(cube) if not x & tail}
        for x in family:
            fibers[x & head].add(x & tail)
        size = cube // len(fibers)
        total = 0
        for members in fibers.values():
            shadow = [x | bits[i] for x in members for i in directions
                      if (x | bits[i]) not in members]
            assert len(set(shadow)) == len(shadow)
            assert not (set(shadow) & fibers[0])
            total += len(shadow)
        assert total == sum(losses[i] for i in directions)
        assert total <= len(fibers) * (size - len(fibers[0]))
        error = sum(min(len(s), size - len(s)) for s in fibers.values())
        if 2 * error < size:
            rounded = {a for a, s in fibers.items() if 2 * len(s) > size}
            assert all(a | b in rounded for a, b in combinations(rounded, 2))
            for i, b in enumerate(bits):
                if b & head:
                    bias = 2 * sum(bool(a & b) for a in rounded) - len(rounded)
                    assert abs(size * bias - surplus[i]) <= error


def check_cubes():
    counts = []
    for n in range(1, 5):
        count = 0
        for mask in range(1 << (1 << n)):
            family = {x for x in range(1 << n) if mask >> x & 1}
            if len(family) >= 2 and all(a | b in family for a, b in combinations(family, 2)):
                check_family(family, n)
                count += 1
        counts.append(count)
    assert counts == [1, 9, 113, 4943]
    print(f"{sum(counts)} families, {sum(c * ((1 << n) - 1) for n, c in enumerate(counts, 1))}"
          " choices of family and proper head")


if __name__ == "__main__":
    check_thresholds()
    check_cubes()
