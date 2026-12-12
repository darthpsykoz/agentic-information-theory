"""Cross-check of the budgeted search (BETA mode) against the exact DP in bmc_dp_reduced.cpp.

Usage: python3 bmc_budget_selftest.py /path/to/compiled/bmc_dp_reduced
On 150 random weighted-free instances (rows<=5, cols<=3, <=4 tau labels, ~15% missing pairs)
checks: with BETA=g the result is a lower bound >= g; with BETA=g+1 the result is exactly g.
"""
import os, random, re, subprocess, sys

exe = sys.argv[1]
random.seed(7); bad = 0; n = 0
for trial in range(150):
    R = random.randint(2, 5); C = random.randint(2, 3); L = random.randint(2, 4)
    ents = [(i, j, random.randrange(L)) for i in range(R) for j in range(C) if random.random() < 0.85]
    inp = f"{R} {C} {len(ents)}\n" + "\n".join(f"{i} {j} {t}" for i, j, t in ents) + "\n"
    run = lambda env: subprocess.run([exe], input=inp, capture_output=True, text=True, env=env).stdout
    out = run(dict(os.environ))
    g = int(re.search(r'g=(\d+)', out).group(1))
    if g == 0: continue
    r1 = run({**os.environ, 'BETA': str(g)})
    if 'not connected' in r1: continue
    r2 = run({**os.environ, 'BETA': str(g + 1)})
    v1 = int(re.search(r'result=(\d+)', r1).group(1)); v2 = int(re.search(r'result=(\d+)', r2).group(1))
    n += 1
    if not (v1 >= g and 'lower bound' in r1 and v2 == g and 'exact' in r2):
        bad += 1; print(inp, g, r1, r2)
print("tested", n, "bad", bad)
