# ILP over the projection of a hypothetical 40-word length-10 trifferent code onto the
# support S of a pair x,y at distance d.  Labelling: symbol 2 is the count-14 symbol at
# every coordinate.  Per-coordinate type of (x_i,y_i): P=(0,1), Q=(0,2), R=(2,0).
import itertools, sys, highspy, numpy as np
T = {9:27, 8:20, 7:16, 6:13, 5:10, 4:9, 3:6, 2:4, 1:3}
N = [[4,4,5],[4,4,5],[5,5,4]]
TYPES = {'P':(0,1), 'Q':(0,2), 'R':(2,0), 'A':(0,0), 'B':(2,2)}
def solve(types, use_short=True):
    d = len(types)
    cells = list(itertools.product(range(3), repeat=d))
    idx = {w:j for j,w in enumerate(cells)}
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    nv = len(cells)
    for _ in range(nv):
        h.addVar(0, 40)
    h.changeColsIntegrality(nv, np.arange(nv, dtype=np.int32), np.ones(nv, dtype=np.uint8))
    def row(lo, hi, cols):
        cols = list(cols)
        h.addRow(lo, hi, len(cols), np.array(cols, dtype=np.int32), np.ones(len(cols)))
    row(40, 40, range(nv))
    for i in range(d):
        for a in range(3):
            v = 14 if a == 2 else 13
            row(v, v, [idx[w] for w in cells if w[i] == a])
    for i in range(d):
        for k in range(i+1, d):
            for a in range(3):
                for b in range(3):
                    row(N[a][b], N[a][b], [idx[w] for w in cells if w[i] == a and w[k] == b])
    x = tuple(TYPES[t][0] for t in types); y = tuple(TYPES[t][1] for t in types)
    S = [i for i in range(d) if x[i] != y[i]]
    for w in cells:
        if all(w[i] in (x[i], y[i]) for i in S):
            ws = tuple(w[i] for i in S)
            if ws in (tuple(x[i] for i in S), tuple(y[i] for i in S)):
                v = 1 if w in (x, y) else 0
            else:
                v = 0
            row(v, v, [idx[w]])
    if use_short:
        for r in range(1, d+1):
            for Sp in itertools.combinations(range(d), r):
                for z in itertools.product(range(3), repeat=r):
                    cols = [idx[w] for w in cells if all(w[Sp[t]] != z[t] for t in range(r))]
                    L = 10 - r
                    bound = T[L]
                    # Kurz Thm 3 / Cor 5 refinement when both x and y survive the shortening:
                    # they then form a pair at distance delta in a code of length L.
                    if all(z[t] not in (x[Sp[t]], y[Sp[t]]) for t in range(r)):
                        delta = len(S) - sum(1 for t in Sp if t in S)
                        if delta == 1 and L - 1 in T:
                            bound = min(bound, T[L-1] + 1)
                        elif delta >= 2 and L - delta in T:
                            bound = min(bound, (T[L-delta] * (3**delta - 1)) // 2**delta)
                    row(0, bound, cols)
    h.run()
    return h.modelStatusToString(h.getModelStatus())
if __name__ == '__main__':
    d = int(sys.argv[1])
    for np_ in range(d+1):
        for nq in range(d+1-np_):
            nr = d - np_ - nq
            if nq < nr: continue  # x<->y swap symmetry exchanges Q and R
            types = 'P'*np_ + 'Q'*nq + 'R'*nr
            print(d, types, solve(types), flush=True)
