"""Exact checks for the Johnson LP threshold attempt."""
from fractions import Fraction
from math import comb


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def steiner_distribution(n, w, k):
    ratios = [
        Fraction(comb(n - r, k - r), comb(w - r, k - r))
        for r in range(k)
    ]
    return [
        comb(w, s) * sum(
            (-1) ** (r - s) * comb(w - s, r - s) * (ratios[r] - 1)
            for r in range(s, k)
        )
        for s in range(k)
    ]


def hahn_coefficients(n, w, j):
    coefficients = [Fraction(0)] * j + [Fraction(1)]
    for r in range(j - 1, -1, -1):
        coefficients[r] = -coefficients[r + 1] * Fraction(
            (w - r) ** 2, (j - r) * (n + 1 - j - r)
        )
    normalization = sum(c * comb(w, r) for r, c in enumerate(coefficients))
    assert normalization > 0
    return [c / normalization for c in coefficients]


def eberlein_hahn(n, w, j, x):
    distance = w - x
    eigenvalue = sum(
        (-1) ** h * comb(j, h)
        * choose(w - j, distance - h) * choose(n - w - j, distance - h)
        for h in range(j + 1)
    )
    return Fraction(eigenvalue, comb(w, distance) * comb(n - w, distance))


def sign(value):
    return (value > 0) - (value < 0)


def spectral_test(n, w, k):
    return (
        (n - 2 * k - 2) * (n + w - 2 * k - 1)
        - (k + 2) * (w - k - 1) * (n - k - 1)
    )


def check(n, w, k, compare_polynomials=False):
    distribution = steiner_distribution(n, w, k)
    packing = Fraction(comb(n, k), comb(w, k))
    excess = [Fraction(0)] * (k + 1) + [
        comb(w, r) * (1 - packing * Fraction(comb(w, r), comb(n, r)))
        for r in range(k + 1, w + 1)
    ]
    for r in range(k + 1):
        moment = comb(w, r) + sum(
            distribution[s] * comb(s, r) for s in range(r, k)
        )
        assert moment == packing * Fraction(comb(w, r) ** 2, comb(n, r))

    transforms = {}
    for j in range(k + 1, w + 1):
        coefficients = hahn_coefficients(n, w, j)
        transforms[j] = sum(c * excess[r] for r, c in enumerate(coefficients))
        if compare_polynomials:
            spectral_sum = Fraction(1)
            for x, mass in enumerate(distribution):
                eberlein = eberlein_hahn(n, w, j, x)
                assert eberlein == sum(
                    c * choose(x, r) for r, c in enumerate(coefficients)
                )
                spectral_sum += mass * eberlein
            assert transforms[j] == spectral_sum

    assert sign(distribution[k - 2]) == sign(n - w - (w - k + 1) ** 2)
    assert transforms[k + 1] > 0
    assert sign(transforms[k + 2]) == sign(spectral_test(n, w, k))
    return distribution, transforms


def main():
    small_cases = 0
    for w in range(4, 19):
        for k in range(2, w - 1):
            for n in {2 * w, max(2 * w, w + (w - k + 1) ** 2), w ** 2}:
                check(n, w, k, compare_polynomials=True)
                small_cases += 1
    distribution, transforms = check(37, 11, 7, compare_polynomials=True)
    assert min(distribution) == Fraction(119912, 315)
    assert transforms[9] == Fraction(-39, 95)

    threshold_cases = 0
    for w in (48, 64, 96):
        for k in (w // 4, w // 2, 2 * w // 3, 3 * w // 4):
            packing_threshold = w + (w - k + 1) ** 2
            spectral_threshold = 2 * w
            while spectral_test(spectral_threshold, w, k) < 0:
                spectral_threshold += 1
            for threshold in {packing_threshold, spectral_threshold}:
                for n in range(threshold - 2, threshold + 3):
                    distribution, transforms = check(n, w, k)
                    feasible = min(distribution) >= 0 and min(transforms.values()) >= 0
                    assert feasible == (n >= max(packing_threshold, spectral_threshold))
                    threshold_cases += 1

    print(f"{small_cases} small cases, one spectral witness, "
          f"and {threshold_cases} threshold cases passed.")


if __name__ == "__main__":
    main()
