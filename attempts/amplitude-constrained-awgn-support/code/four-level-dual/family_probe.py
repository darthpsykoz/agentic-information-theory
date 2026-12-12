"""Probe (not a certificate of this attempt): how wide an amplitude cell
[A4*_lo, hi] the 2026-12-07 Krawczyk/slope checker accepts for the four-level
stationary family just above the third transition.  Usage: python family_probe.py hi..."""
import sys, json, time
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from certify_support_transitions import enclose, arb

seeds = {e["state_at_transition"]["K"]: e for e in
         json.loads((HERE.parent / "transition-table/data/hp_transitions.json").read_text())}
st = seeds[4]["state_at_transition"]
seed = [(2 * arb(x)).mid() for x in st["pos_masses"][:-1]] + [arb(x).mid() for x in st["pos_atoms"][:-1]]
lo = arb("4.021275322206912323345")
for hi in sys.argv[1:]:
    t = time.time()
    try:
        box, ev, der = enclose(lo, arb(hi), seed, 0, 5)
        print(hi, "OK slope lower", der.lower().str(5), "box", [b.str(6) for b in box],
              f"{time.time() - t:.0f}s", flush=True)
    except AssertionError as e:
        print(hi, "FAIL", e, f"{time.time() - t:.0f}s", flush=True)
