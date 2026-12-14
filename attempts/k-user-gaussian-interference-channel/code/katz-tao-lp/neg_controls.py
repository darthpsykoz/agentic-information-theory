"""Negative controls for check_kt.py: each perturbed certificate must be REJECTED.
Usage: python3 neg_controls.py   (run from this directory)"""
import json, subprocess, sys, tempfile, os
from fractions import Fraction as Fr
D = json.load(open("kt_cert.json"))
cases = {}
x = json.loads(json.dumps(D)); x["claim"][3] = "13"; cases["stronger claim 13*H(X-Y)"] = x
x = json.loads(json.dumps(D)); x["rows"][0]["w"] = str(Fr(x["rows"][0]["w"]) + 1); cases["perturbed weight"] = x
x = json.loads(json.dumps(D)); r = [y for y in x["rows"] if y["kind"] == "ub"][0]; r["terms"][2][1].append([0, 0, 0, 0, 1]); cases["invalid submodular row"] = x
x = json.loads(json.dumps(D)); x["rows"] = [y for y in x["rows"] if not (y["kind"] == "eq" and len(y["terms"]) == 2 and y["terms"][0][1] == [[1, -1, 0, 0, 0]])]; cases["DI row removed"] = x
ok = True
for name, c in cases.items():
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f: json.dump(c, f); p = f.name
    r = subprocess.run([sys.executable, "check_kt.py", p], capture_output=True, text=True); os.unlink(p)
    rej = r.returncode != 0
    ok &= rej
    print(("REJECTED" if rej else "ACCEPTED (BAD)"), "-", name)
print("all negative controls rejected" if ok else "NEGATIVE CONTROL FAILURE")
