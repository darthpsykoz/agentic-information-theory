"""Exact replay of the stored Farkas certificates (no floating point anywhere).

For every entry {d, scheme, y, z} of certs_W<W>.json, rebuild the copy-lemma system for
h = r + sum_s d_s v_s and check  y^T A + z^T G = 0,  y^T b = 1,  z >= 0  in Fraction arithmetic.
Then check coverage: the certified d are exactly all d in Z^10_{>=0} with sum rk_s d_s = W.

Usage: python3 check_frontier_certs.py certs_W3.json [certs_W4.json ...]
"""
import sys
import json
from fractions import Fraction as Fr
from integer_frontier_core import point
from exact_frontier_lb import check_certificate, weight_vectors

if __name__ == "__main__":
    for path in sys.argv[1:]:
        data = json.load(open(path))
        W = data["W"]
        ok = 0
        for e in data["certified"]:
            sc = [(tuple(A), tuple(B)) for A, B in e["scheme"]]
            y = [Fr(v) for v in e["y"]]
            z = {int(k): Fr(v) for k, v in e["z"].items()}
            assert check_certificate(point(1, e["d"]), sc, y, z), e["d"]
            ok += 1
        allW = {tuple(d) for d in weight_vectors(W)}
        cert = {tuple(e["d"]) for e in data["certified"]}
        unc = sorted(allW - cert)
        steps = {}
        for e in data["certified"]:
            steps[len(e["scheme"])] = steps.get(len(e["scheme"]), 0) + 1
        print(f"{path}: weight {W}: {ok}/{len(allW)} exact certificates replayed OK "
              f"(by number of copy steps: {dict(sorted(steps.items()))}); uncertified: {unc}")
