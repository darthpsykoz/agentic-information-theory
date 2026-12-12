# Delsarte LP / ILP for the distance distribution of a hypothetical 40-word ternary
# trifferent code of length 10 with coordinate counts (13,13,14) and pair counts N.
# Exact rational check of the dual certificate is in delsarte40_cert.py.
import highspy, numpy as np
from math import comb
n, q, M = 10, 3, 40
def K(k, w):
    return sum((-1)**j * (q-1)**(k-j) * comb(w, j) * comb(n-w, k-j) for j in range(k+1))
pairs = comb(M, 2)
sumA = 10 * (13*13 + 13*13 + 14*14 - M) // 2          # unordered agreeing pairs, summed over coords
Nm = [[4,4,5],[4,4,5],[5,5,4]]
sq = sum(v*v for r in Nm for v in r)
sumC2A = 45 * (sq - M) // 2                             # sum over unordered pairs of C(A,2)
sumA2 = 2*sumC2A + sumA
sumd = n*pairs - sumA
sumd2 = n*n*pairs - 2*n*sumA + sumA2
print('pairs', pairs, 'sum d', sumd, 'sum d^2', sumd2)
def run(dmin, integer):
    ws = list(range(dmin, n+1))
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    for _ in ws: h.addVar(0, pairs)
    if integer:
        h.changeColsIntegrality(len(ws), np.arange(len(ws), dtype=np.int32), np.ones(len(ws), dtype=np.uint8))
    idx = np.arange(len(ws), dtype=np.int32)
    def row(lo, hi, coef): h.addRow(lo, hi, len(ws), idx, np.array(coef, dtype=float))
    row(pairs, pairs, [1]*len(ws))
    row(sumd, sumd, ws)
    row(sumd2, sumd2, [w*w for w in ws])
    # Delsarte: M*B'_k = sum_w B_w K_k(w) >= 0 with B_w = 2 P_w / M, B_0 = 1
    for k in range(1, n+1):
        row(-K(k, 0) * M / 2, highspy.kHighsInf, [K(k, w) for w in ws])
    h.run()
    st = h.modelStatusToString(h.getModelStatus())
    sol = h.getSolution().col_value if st == 'Optimal' else None
    return st, (dict(zip(ws, [round(v, 3) for v in sol])) if sol is not None else None)
for dmin in range(1, 8):
    print(dmin, 'LP', run(dmin, False), 'ILP', run(dmin, True)[0])
