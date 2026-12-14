import json, sys
from fractions import Fraction as Fr
D = json.load(open(sys.argv[1])); den = int(sys.argv[3])
for r in D["rows"]:
    r["w"] = str(Fr(r["w"]).limit_denominator(den))
D["claim"] = [str(x) for x in D["objective"]] + [sys.argv[4]]
json.dump(D, open(sys.argv[2], "w"), indent=0)
