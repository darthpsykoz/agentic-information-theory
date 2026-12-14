import json, sys
from fractions import Fraction as Fr
names = "abcdt"
def fs(f):
    s = ""
    for i, c in enumerate(f):
        if c == 0: continue
        sg = "+" if c > 0 else "-"
        m = "" if abs(c) == 1 else str(abs(c))
        s += sg + m + names[i]
    return s.lstrip("+")
def H(forms): return "H(" + ",".join(fs(f) for f in forms) + ")" if forms else "0"
D = json.load(open(sys.argv[1]))
for r in D["rows"]:
    w = Fr(r["w"])
    t = " ".join(("+" if co > 0 else "-") + ("" if abs(co) == 1 else str(abs(co))) + H(forms) for co, forms in r["terms"])
    print(f'{r["kind"]:3s} w={str(w):6s} {t} {"<= 0" if r["kind"]=="ub" else ("= %s" % r["rhs"] if r["kind"]=="eq" else ">= 0")}')
