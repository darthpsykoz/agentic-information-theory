"""Re-evaluate the audited attempt's frozen flows with Arb, and bracket the 20-node reset graph.

Independent evaluation (referee): reads q_half_certificate.json only as data and recomputes
each flow's rate with python-flint ball arithmetic, using the referee's own formulas.
"""
import json
from pathlib import Path

from flint import arb, ctx, fmpq

from referee_certify import LN2, certify_reset_value, fmt

ctx.prec = 256
data = json.loads(Path(__file__).with_name("q_half_certificate.json").read_text())
U = data["flow_units"]
r = fmpq(1, 2)


def rate(rows, physical_tail):
    L = len(rows)
    inflow = [fmpq(0)] * (L + 1)
    inflow[0] = fmpq(1)
    p = [arb(0)] * (L + 1)
    negH = arb(0)
    for i, edges in enumerate(rows):
        assert sum(fmpq(f, U) for _, f in edges) == inflow[i]
        for j, f in edges:
            fl = fmpq(f, U)
            inflow[j] += fl
            w = arb(r ** i - r ** j)
            p[j] += arb(fl) * w
            negH += arb(fl) * w * w.log()
    assert inflow[L] == 1
    info = negH - sum((x * x.log() for x in p if x > 0), arb(0))
    cost = sum((arb(j) * p[j] for j in range(L + 1)), arb(0)) + arb(L * r ** L)
    if physical_tail:
        cost += arb(r ** L) * 2  # attempt every slot after L: extra mean 1/q = 2
    return info / cost / LN2


print("attempt 20-slot reset flow rate  >", fmt(rate(data["twenty_slot_flow"], False), 13, up=False))
print("attempt L=48 physical flow rate  >", fmt(rate(data["physical_flow"], True), 13, up=False))
up = certify_reset_value(fmpq(1, 2), 20, "upper")
print("20-node reset-graph optimum      <", fmt(up / LN2, 13, up=True))
lo = certify_reset_value(fmpq(1, 2), 20, "lower")
print("20-node reset-graph optimum      >", fmt(lo / LN2, 13, up=False), "(referee flow)")
up9 = certify_reset_value(fmpq(9, 10), 7, "upper")
print("eta=0.9, 7-node reset optimum    <", fmt(up9 / LN2, 9, up=True), "(SSP Table I prints LB 0.884596 at |Q|=7)")
