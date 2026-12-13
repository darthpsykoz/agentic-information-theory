"""Integer certificates for sum/difference entropy ratios. Run with Python 3."""

from collections import Counter
from functools import lru_cache


# Every interval endpoint below is scaled by SCALE. Repeated squaring of the
# normalized mantissa reads successive binary digits of the logarithm.
BITS = 40  # SCALE = 2**BITS


@lru_cache(None)
def log_floor(x):
    if x < 1:
        raise ValueError(x)
    k = x.bit_length() - 1
    unit = 1 << (k + 128)
    lo = hi = x << 128
    digits = k
    for _ in range(BITS):
        lo = lo * lo // unit
        hi = (hi * hi + unit - 1) // unit
        digits *= 2
        if lo >= 2 * unit:
            digits += 1
            lo //= 2
            hi = (hi + 1) // 2
        elif hi >= 2 * unit:
            raise ArithmeticError("increase guard precision")
    return digits


def entropy(weights):
    n = sum(weights)
    # log(n) - sum_i (w_i / n) log(w_i)
    value = log_floor(n) - sum(w * log_floor(w) for w in weights) // n
    return value - 2, value + 2


def geometric(m, n):
    # Maximum entropy for a nonnegative integer of mean m/n.
    value = ((m + n) * log_floor(m + n) - m * log_floor(m)
             - n * log_floor(n)) // n
    err = (m + n + n - 1) // n + 1
    return value - err, value + err


def ratio(weights, use_mean=False):
    p = {i: w for i, w in enumerate(weights) if w}
    sums, diffs = Counter(), Counter()
    for i, x in p.items():
        for j, y in p.items():
            sums[i + j] += x * y
            diffs[i - j] += x * y
    h, H = entropy(p.values())
    s, S = entropy(sums.values())
    d, D = entropy(diffs.values())
    if use_mean:
        s, S = geometric(2 * sum(i * x for i, x in p.items()), sum(p.values()))
    if min(s, d) <= H:
        raise ArithmeticError("positive increments required")
    # Outward rounding in units of 10^-9.
    return ((s - H) * 10**9 // (D - h), -((H - S) * 10**9 // (d - H)))


def large_sum():
    # A broad residue class, a single atom and a sparse third class.
    weights = [0] * 572
    weights[1::4] = [
        10, 11, 12, 14, 15, 16, 18, 20, 22, 24, 27, 30, 32,
        36, 39, 43, 47, 51, 57, 62, 68, 75, 82, 89, 97, 106,
        115, 126, 137, 148, 161, 174, 190, 205, 221, 238, 256, 275, 296,
        317, 339, 362, 385, 409, 434, 459, 486, 511, 537, 562, 588, 613,
        638, 662, 686, 709, 730, 750, 768, 786, 802, 815, 826, 835, 843,
        848, 851, 852, 850, 846, 840, 832, 822, 810, 795, 779, 761, 742,
        721, 699, 677, 653, 628, 603, 578, 552, 527, 501, 475, 449, 424,
        399, 376, 353, 328, 307, 286, 267, 248, 230, 214, 198, 183, 169,
        156, 143, 132, 121, 110, 101, 92, 85, 78, 71, 65, 59, 53,
        48, 44, 40, 36, 33, 30, 26, 24, 22, 20, 18, 17, 15,
        13, 12, 11, 10, 8, 7, 6, 6, 5, 5, 4, 4, 3,
    ]
    for i, mass in [
        (6, 104), (14, 79), (90, 178), (106, 696),
        (162, 1756), (194, 2367), (210, 2169), (222, 2474),
        (246, 3007), (262, 3247), (266, 3461), (268, 17978),
        (270, 3461), (274, 3250), (290, 3013), (314, 2484),
        (326, 2180), (342, 2378), (374, 1765), (430, 696),
        (446, 177), (522, 76), (530, 100), (558, 1),
    ]:
        weights[i] = mass
    return weights


if __name__ == "__main__":
    small = [8816231, 1015451, 148573, 17739, 1824, 167, 14, 1]
    full = [87875219, 10044905, 1713611, 301614, 53236, 9399, 1659, 293, 52, 9, 2]
    for name, bounds, expected in [
        ("sum dominant", ratio(large_sum()), (1053568631, 1053568632)),
        ("difference dominant", ratio(small), (711652110, 711652111)),
        ("typical sums for full witness", ratio(full), (712086631, 712086632)),
        ("full sumset increment", ratio(full, use_mean=True), (712195506, 712195507)),
    ]:
        if bounds != expected:
            raise ArithmeticError((name, bounds, expected))
        print(name, bounds, "in billionths")
