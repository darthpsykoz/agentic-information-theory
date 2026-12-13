"""Lower bounds on m3(q) for larger q: SAT search with a wall-clock limit per instance.

Usage: python find_lb.py SECONDS q1 q2 ...
For each q, tries g = 2, 3, ... (first triple fixed on z=0, no other symmetry
breaking) until an instance is UNSAT or times out.  Every SAT witness is checked
independently with mct_sat.verify.  Only SAT answers are used as results
(m3(q) >= g); timeouts establish nothing.
"""
import sys
import threading
import time

from pysat.solvers import Glucose4

from mct_sat import build, verify

limit = float(sys.argv[1])
for q in map(int, sys.argv[2:]):
    best = 1
    g = 2
    while 3 * g <= q + 3:
        F, pts, pidx, lines, lop, x, t, cls = build(q, g)
        z, o = F.zero, F.one
        first = [pidx[(o, z, z)], pidx[(z, o, z)], pidx[(o, o, z)]]
        L1 = [L for L in lop[first[0]] if first[1] in lines[L]][0]
        s = Glucose4(bootstrap_with=cls)
        timer = threading.Timer(limit, s.interrupt)
        timer.start()
        t0 = time.time()
        r = s.solve_limited(assumptions=[t[L1]] + [x[i] for i in first], expect_interrupt=True)
        timer.cancel()
        dt = time.time() - t0
        if r is True:
            m = set(v for v in s.get_model() if v > 0)
            A = [i for i in range(len(pts)) if x[i] in m]
            ok, k = verify(A, lines)
            assert ok
            best = max(best, k)
            print(f"q={q} g>={k} (asked {g}) SAT verified ({dt:.1f}s)", flush=True)
            g = k + 1
        else:
            print(f"q={q} g={g} {'UNSAT' if r is False else 'TIMEOUT'} ({dt:.1f}s)", flush=True)
            s.delete()
            break
        s.delete()
    print(f"RESULT q={q} m3>={best}  (q+2)/3={(q + 2) / 3:.2f}", flush=True)
