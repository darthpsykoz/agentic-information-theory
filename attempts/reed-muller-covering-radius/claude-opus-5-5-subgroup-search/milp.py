# MILP feasibility: is there an 11-variable Boolean function invariant under the
# order-23 multiplicative subgroup H of GF(2^11)^* with max|W_f| <= M ?
# Variables: b_j in {0,1} (value of f on coset j), j = 0..88; f(0) fixed to 0
# (complementing f negates W, so this is w.l.o.g.).
# W_i = 1 + sum_j (1 - 2 b_j) A[i][j+1],  constraint -M <= W_i <= M for all 90 rows.
# usage: python3 milp.py M time_limit_seconds
import sys
import numpy as np
import highspy

M = int(sys.argv[1])
tl = float(sys.argv[2])
lines = open("A_sub23.txt").read().split("\n")
r = int(lines[0])
A = np.array([list(map(int, l.split())) for l in lines[1:r + 1]])
n = r - 1
h = highspy.Highs()
h.setOptionValue("time_limit", tl)
h.setOptionValue("output_flag", True)
inf = highspy.kHighsInf
for j in range(n):
    h.addVar(0, 1)
h.changeColsIntegrality(n, np.arange(n, dtype=np.int32),
                        np.array([highspy.HighsVarType.kInteger] * n))
for i in range(r):
    # W_i = 1 + sum_j A_ij - 2 sum_j A_ij b_j
    const = 1 + int(A[i, 1:].sum())
    coef = -2 * A[i, 1:]
    idx = np.arange(n, dtype=np.int32)
    h.addRow(-M - const, M - const, n, idx, coef.astype(float))
h.run()
print("model status:", h.modelStatusToString(h.getModelStatus()))
if h.getModelStatus() == highspy.HighsModelStatus.kOptimal:
    b = np.round(h.getSolution().col_value[:n]).astype(int)
    v = np.concatenate([[1], 1 - 2 * b])
    W = A @ v
    print("max|W| =", int(np.abs(W).max()), "bits:", " ".join(map(str, b)))
