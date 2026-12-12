# Delsarte LP for a hypothetical 60-word trifferent code of length 11 whose 1-, 2- and
# 3-coordinate projections are forced (counts 20; pair matrix 7J-P; triple counts 3 on
# rainbow cells, 2 elsewhere).  These fix sum C(A,1), C(A,2), C(A,3) over pairs, A = #agreements.
import highspy, numpy as np
from math import comb
n, q, M = 11, 3, 60
def K(k, w):
    return sum((-1)**j * (q-1)**(k-j) * comb(w, j) * comb(n-w, k-j) for j in range(k+1))
pairs = comb(M, 2)
s1 = (n * 3 * 20 * 20 - M * n) // 2
s2 = (comb(n, 2) * (3*36 + 6*49) - M * comb(n, 2)) // 2
s3 = (comb(n, 3) * (6*9 + 21*4) - M * comb(n, 3)) // 2
print('pairs', pairs, 'sum C(A,1..3)', s1, s2, s3)
def run(dmin, nmom, integer=False):
    As = list(range(0, n - dmin + 1))        # agreements A = n - distance
    h = highspy.Highs(); h.setOptionValue('output_flag', False)
    for _ in As: h.addVar(0, pairs)
    if integer:
        h.changeColsIntegrality(len(As), np.arange(len(As), dtype=np.int32), np.ones(len(As), dtype=np.uint8))
    idx = np.arange(len(As), dtype=np.int32)
    def row(lo, hi, coef): h.addRow(lo, hi, len(As), idx, np.array(coef, dtype=float))
    row(pairs, pairs, [1]*len(As))
    for r, s in zip((1, 2, 3)[:nmom], (s1, s2, s3)[:nmom]):
        row(s, s, [comb(A, r) for A in As])
    for k in range(1, n+1):
        row(-K(k, 0) * M / 2, highspy.kHighsInf, [K(k, n - A) for A in As])
    h.run()
    st = h.modelStatusToString(h.getModelStatus())
    return st, (dict(zip([n-A for A in As], [round(v, 3) for v in h.getSolution().col_value])) if st == 'Optimal' else None)
for nmom in (2, 3):
    for dmin in range(1, 9):
        print('moments', nmom, 'dmin', dmin, run(dmin, nmom), 'ILP', run(dmin, nmom, True)[0])
