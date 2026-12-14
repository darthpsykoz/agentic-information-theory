"""Dyadic interval proof for the binary sticky-channel Poisson limit."""
from math import factorial

from elementary_threshold import D, I, LOG2, ONE, ZERO, exp_neg, log_int, rat, up


def log(x):
    assert x.lo > 0
    return I(log_int(x.lo).lo, log_int(x.hi).hi) - LOG2 * 576


def profile(x):
    # x in [1/4, 1.3]. P_k <= 1.3^k/k!, log(k!) <= k^2.
    # For k >= 80 the successive ratios of k^2 * 1.3^k/k! are < 1/2.
    tail = (rat(13, 10)**80) * rat(2 * 80**2, factorial(80))
    err = I(0, tail.hi)
    prob = [exp_neg(x)]
    for k in range(1, 80):
        prob.append(prob[-1] * x * rat(1, k))
    a = [t * rat(1, 1 << (k//2)) for k, t in enumerate(prob)]
    b = [sum(a[r::2], err) for r in range(2)]
    mean = sum((t * a[k] * b[k % 2].inv() for k, t in enumerate(prob)), err)
    # -E log(w_K) with w_k = a_k/b_{k mod 2}.
    even = (ONE + exp_neg(x * 2)) * rat(1, 2)
    odd = ONE - even
    log_fact = sum((t * log_int(factorial(k)) for k, t in enumerate(prob)), err)
    loss = (x - x * log(x) + log_fact + (x - odd) * LOG2 * rat(1, 2)
            + even * log(b[0]) + odd * log(b[1]))
    return exp_neg(loss), mean, a, b


def check_range():
    # Subdivide adaptively. A failed test leads only to finer intervals.
    def certify(i, j, den):
        x = I(i*D//den, up(j*D, den))
        R, mean, _, _ = profile(x)
        if (R + mean - ONE).lo > 0:
            return 1
        assert den < 10**6
        return certify(2*i, i+j, 2*den) + certify(i+j, 2*j, 2*den)

    count = sum(certify(i, i+1, 100) for i in range(25, 130))
    print("R + mean > 1 on [1/4, 13/10] using", count, "intervals")


def check_cutoff():
    R, _, a, b = profile(ONE)
    print("R(1):", R.show(14))
    assert R.lo > D // 2
    # Approximate stationary point, rounded to 15 decimal places.
    z = [rat(t, 10**15) for t in (
        1168080609975727, 979293044265040, 1002397778208051, 999725774627954,
        1000031288490087, 999996431601244, 1000000406937837, 999999953593734,
        1000000005292052, 999999999396508, 1000000000068820, 999999999992152,
        1000000000000895, 999999999999898, 1000000000000012, 999999999999999)]
    assert all(0 < t.lo and t.hi < 2*D for t in z)
    size = len(z)
    grad = [ZERO] * size
    cost = b[0] + b[1]
    for j in range(32):
        for r in range(2):
            y = sum((a[2*(j-i)+r] * (z[i] if i < size else ONE)
                     for i in range(j+1)), ZERO)
            slope = log(y * b[r].inv())
            cost = cost + (y * slope - y + b[r]) * (1 << j)
            if j < size:
                for i in range(j+1):
                    grad[i] = grad[i] + slope * a[2*(j-i)+r] * (1 << j)
        if j == size-1:
            # Tangent inequality on [0,2]^size, ignoring later nonnegative terms.
            lower = cost.lo - 2*sum(max(abs(t.lo), abs(t.hi)) for t in grad)

    # Jensen: for j >= 32 only l >= j-15 can contribute, with psi <= 1.
    # Sum first over j <= l+15, then bound the Poisson(1) tail.
    upper = cost.hi + rat(1 << 17, factorial(34)).hi
    bound = R * I(lower, upper) * rat(1, 2)
    print("Cutoff constant in nats:", bound.show(14))
    assert 22178429594 * D < bound.lo * 10**11
    assert bound.hi * 10**11 < 22178429596 * D


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate assertions")
    check_cutoff()
    check_range()
