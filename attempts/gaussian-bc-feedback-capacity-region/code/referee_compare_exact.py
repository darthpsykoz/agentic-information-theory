"""Check that the referee's independent engine (referee_exact_moments.py) and the attempt's
cert.py give IDENTICAL exact rationals for E, B1, B2 on every certificate, and print a rigorous
rational lower bound on W_lb/E (floor at 1e-6) from the referee engine.
Usage: python3 referee_compare_exact.py [label ...]"""
import sys, os, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "claude-opus-5-5-moment-certificate"))
sys.path.insert(0, HERE)
import referee_exact_moments as ref
from cert import build, moments, lb
from run_certificates import CERTS

for lab in sys.argv[1:] or list(CERTS):
    t = time.time()
    prm, s1, s2 = CERTS[lab]
    tot = ref.run(prm, s1, s2, verbose=False)
    b = build(prm, Fr)
    B1 = lb(moments(b["F1"], b["u1"], b["var"]), s1)
    B2 = lb(moments(b["F2"], b["u2"], b["var"]), s2)
    same = (tot["E"] == b["E"], tot["B"][0] == B1, tot["B"][1] == B2)
    W, E = tot["W"], tot["E"]
    n = prm["R0"] + prm["R1"] + 1
    ratio = W / E
    fl = Fr(int(ratio * 10 ** 6), 10 ** 6)
    print(f"{lab}: identical (E,B1,B2) = {same}; W-E/2>0: {W - E / 2 > 0}; "
          f"W/E >= {fl} (exact check {ratio >= fl}); W/E~{float(ratio):.10f}; "
          f"P0=E/n~{float(E / n):.6e}; bits(num W-E/2)={(W - E / 2).numerator.bit_length()}; "
          f"time {time.time() - t:.0f}s", flush=True)
