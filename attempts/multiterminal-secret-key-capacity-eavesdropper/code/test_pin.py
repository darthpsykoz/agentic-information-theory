import numpy as np, itertools, sys
from fractions import Fraction
from linear_wsk import analyze, pin_source
p = int(sys.argv[1]) if len(sys.argv) > 1 else 2
rng = np.random.default_rng(0)
# sanity: prior ternary example X, Y, X+Y ; Z = X - Y over GF(3)
A = [np.array([[1,0]]), np.array([[0,1]]), np.array([[1,1]])]
W = np.array([[1,2]])
print("ternary example:", analyze(A, W, 3))
graphs = {
 'K4': (4, list(itertools.combinations(range(4), 2))),
 'C4': (4, [(0,1),(1,2),(2,3),(3,0)]),
 'K4-e': (4, [(0,1),(0,2),(0,3),(1,2),(1,3)]),
 'C5': (5, [(0,1),(1,2),(2,3),(3,4),(4,0)]),
}
for name, (m, E) in graphs.items():
    A, N = pin_source(m, E)
    gaps = 0; trials = 0
    for w in range(1, N + 1):
        for t in range(60):
            W = rng.integers(0, p, size=(w, N))
            d, ba, bp = analyze(A, W, p)
            trials += 1
            if ba[0] != bp[0]:
                gaps += 1
                if gaps <= 3: print(name, 'GAP', 'W=', W.tolist(), 'd=', d, 'all=', ba[0], ba[1].tolist(), 'part=', bp[0], bp[1])
    print(name, 'trials', trials, 'gaps', gaps)
