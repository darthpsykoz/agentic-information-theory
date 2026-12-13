"""Verify unit-battery timing-channel bounds with rational arithmetic."""

import json
from fractions import Fraction
from functools import cache
from math import ceil, floor
from pathlib import Path


R = Fraction(1, 2)
LOG_SCALE = 2**80
LOG_TERMS = 28


def log_series(value):
    # For 1 <= value <= 2, sum the atanh series with a geometric remainder.
    assert 1 <= value <= 2
    z = (value - 1) / (value + 1)
    power = z
    total = Fraction(0)
    for index in range(LOG_TERMS):
        total += 2 * power / (2 * index + 1)
        power *= z * z
    tail = 2 * power / ((2 * LOG_TERMS + 1) * (1 - z * z))
    return total, total + tail


LOG2_LOW, LOG2_HIGH = log_series(Fraction(2))


@cache
def log_bounds(value):
    assert value > 0
    exponent = value.numerator.bit_length() - value.denominator.bit_length()
    reduced = value / Fraction(2)**exponent
    if reduced < 1:
        reduced *= 2
        exponent -= 1
    low, high = log_series(reduced)
    log2_terms = (LOG2_LOW, LOG2_HIGH) if exponent >= 0 else (LOG2_HIGH, LOG2_LOW)
    low += exponent * log2_terms[0]
    high += exponent * log2_terms[1]
    return (
        Fraction(floor(low * LOG_SCALE), LOG_SCALE),
        Fraction(ceil(high * LOG_SCALE), LOG_SCALE),
    )


def lower_rate(rows, unit, *, extend_tail):
    last = len(rows)
    incoming = [unit] + [0] * last
    marginal = [Fraction(0)] * (last + 1)
    conditional_entropy_upper = Fraction(0)
    for start, edges in enumerate(rows):
        endpoints = [end for end, _ in edges]
        assert len(set(endpoints)) == len(endpoints)
        assert sum(flow for _, flow in edges) == incoming[start]
        for end, flow in edges:
            assert start < end <= last and flow > 0
            incoming[end] += flow
            weight = R**start - R**end
            mass = Fraction(flow, unit) * weight
            marginal[end] += mass
            conditional_entropy_upper -= mass * log_bounds(weight)[0]
    assert incoming[last] == unit
    failure = R**last
    assert sum(marginal) + failure == 1
    # The failure has the same probability under every schedule and cancels.
    marginal_entropy_lower = -sum(p * log_bounds(p)[1] for p in marginal if p)
    cost = sum(j * p for j, p in enumerate(marginal)) + last * failure
    if extend_tail:
        # On failure the physical schedule attempts in every subsequent slot.
        cost += failure / (1 - R)
    return (marginal_entropy_lower - conditional_entropy_upper) / (cost * LOG2_HIGH)


def upper_rate(masses, beta_numerator, unit):
    assert sum(masses) == unit and min(masses) > 0
    prefix = [Fraction(0)] + [Fraction(mass, unit) for mass in masses[:-1]]
    survival = Fraction(masses[-1], unit)
    cutoff = len(prefix) - 1
    beta = Fraction(beta_numerator, unit)
    assert 0 < beta < 1
    log_beta_low, log_beta_high = log_bounds(beta)
    value = [Fraction(0)] * (cutoff + 1)
    for start in range(cutoff, -1, -1):
        # Stop the prefix and use the geometric reference from cutoff + 1.
        terminal_weight = R**start
        terminal_log = log_bounds(terminal_weight / (survival * (1 - beta)))[1]
        best = terminal_weight * (terminal_log + (cutoff + 1) * log_beta_high)
        for end in range(start + 1, cutoff + 1):
            weight = R**start - R**end
            edge_log = log_bounds(weight / prefix[end])[1]
            best = max(best, weight * (edge_log + end * log_beta_high) + value[end])
        value[start] = best
    assert value[0] < 0
    return -log_beta_low / LOG2_LOW


def display_bound(value, rounding):
    scale = 10**12
    integer, remainder = divmod(rounding(scale * value), scale)
    return f"{integer}.{remainder:012d}"


def main():
    path = Path(__file__).with_name("q_half_certificate.json")
    data = json.loads(path.read_text())
    q_graph = lower_rate(data["twenty_slot_flow"], data["flow_units"], extend_tail=False)
    physical = lower_rate(data["physical_flow"], data["flow_units"], extend_tail=True)
    boosted = upper_rate(
        data["dual_mass_and_survival"], data["dual_beta"], data["dual_units"]
    )
    assert len(data["twenty_slot_flow"]) == 20
    assert q_graph > Fraction("0.611114650")
    assert physical > Fraction("0.611284902")
    assert boosted < Fraction("0.611284907")
    print("20-node Q-graph lower bound >", display_bound(q_graph, floor))
    print("C(1/2) >", display_bound(physical, floor))
    print("C(1/2) <", display_bound(boosted, ceil))


if __name__ == "__main__":
    main()
