"""Rational checks for the ordered timing flow at q = 1/2. Run without -O."""

import json
from fractions import Fraction as Q
from pathlib import Path

from verify_q_half import LOG2_HIGH, LOG2_LOW, R, log_bounds, lower_rate, upper_rate


def evaluate(edges, last):
    """Flow is specified before energy arrivals. Failure has mass R**last."""
    balance = [Q(1)] + [Q(0)] * last
    p = [Q(0)] * (last + 1)
    lo = hi = Q(0)
    for i, j, mass in edges:
        assert 0 <= i < j <= last and mass > 0
        balance[i] -= mass
        balance[j] += mass
        w = R**i - R**j
        p[j] += mass * w
        low, high = log_bounds(w)
        lo += mass * w * low
        hi += mass * w * high
    assert balance == [0] * last + [1]
    assert sum(p) == 1 - R**last
    return p, lo, hi


def ordered(p):
    # Work through the queue of last attempts from earliest to latest.
    available = [Q(1)]
    first = 0
    edges = []
    for j, target in enumerate(p[1:], 1):
        visits = Q(0)
        while target:
            while first < j and not available[first]:
                first += 1
            assert first < j
            w = R**first - R**j
            mass = min(available[first], target / w)
            edges.append((first, j, mass))
            target -= mass * w
            visits += mass
            available[first] -= mass
        available.append(visits)
    assert available[-1] == 1
    return edges


def phase_flow(edges, last):
    """Integrate over all constant-decision intervals for the uniform phase."""
    visits = [Q(0)] * (last + 1)
    for _, j, mass in edges:
        visits[j] += mass
    cuts = [Q(0)]
    for mass in visits[1:]:
        cuts.append(cuts[-1] + mass)
    points = sorted({x % 1 for x in cuts} | {Q(1)})
    flow = {}
    for u, end in zip(points, points[1:]):
        i = 0
        next_point = u
        for j in range(1, last + 1):
            if next_point < cuts[j]:
                flow[i, j] = flow.get((i, j), 0) + end - u
                next_point += 1
                i = j
        assert i == last
    return sorted((i, j, mass) for (i, j), mass in flow.items())


def main():
    data = json.loads(Path(__file__).with_name("q_half_certificate.json").read_text())
    rows = data["physical_flow"]
    last = len(rows)
    assert last == 48
    original = [(i, j, Q(n, data["flow_units"]))
                for i, row in enumerate(rows) for j, n in row]
    p, old_lo, old_hi = evaluate(original, last)
    new = ordered(p)
    p_new, new_lo, new_hi = evaluate(new, last)
    assert p_new == p
    assert phase_flow(new, last) == new
    assert len(new) <= 2 * last - 1
    assert all(i <= h and j <= k for (i, j, _), (h, k, _) in zip(new, new[1:]))

    # Same output and same all-attempt tail. Only conditional entropy changes.
    mean = sum(j * mass for j, mass in enumerate(p)) + R**last * (last + 1 / (1 - R))
    gain_lo = (new_lo - old_hi) / (mean * LOG2_HIGH)
    gain_hi = (new_hi - old_lo) / (mean * LOG2_LOW)
    assert (len(original), len(new)) == (346, 95)
    assert Q(250729026, 10**18) < gain_lo <= gain_hi < Q(250729027, 10**18)
    print(f"Edges: {len(original)} -> {len(new)}")
    print("Gain in bits/slot (units of 1e-18), floor and ceiling:",
          gain_lo * 10**18 // 1, -(-gain_hi * 10**18 // 1))

    # Bound u=C(1/2) in bits by the prior certificate. Check
    # (1 - exp(-u ln 2))**4 < u**3 / 16 with a Taylor lower bound for exp.
    low, high = Q("0.6112"), Q("0.6113")
    assert lower_rate(rows, data["flow_units"], extend_tail=True) > low
    assert upper_rate(data["dual_mass_and_survival"], data["dual_beta"],
                      data["dual_units"]) < high
    x = high * LOG2_HIGH
    assert 0 < x < 1
    term = partial = Q(1)
    for k in range(1, 8):
        term *= -x / k
        partial += term
    assert 0 < partial < 1 and (1 - partial)**4 < low**3 / 16
    print("Verified s_* > 3/4")


if __name__ == "__main__":
    main()
