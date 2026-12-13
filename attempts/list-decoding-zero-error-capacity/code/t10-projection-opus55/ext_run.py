import sys, time
from proj_ilp import solve
d = int(sys.argv[1]); extras = sys.argv[2].split(',') if len(sys.argv) > 2 else ['']
for np_ in range(d+1):
    for nq in range(d+1-np_):
        nr = d - np_ - nq
        if nq < nr: continue
        base = 'P'*np_ + 'Q'*nq + 'R'*nr
        for e in extras:
            t0 = time.time()
            print(d, base, e, solve(base + e), round(time.time()-t0, 1), flush=True)
