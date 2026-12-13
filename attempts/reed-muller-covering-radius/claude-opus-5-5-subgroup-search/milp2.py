# Exact MILP decision for the (89,23) class (f invariant under the order-23
# subgroup H of GF(2^11)^*): is there such f with nl(f) > 992, i.e. max|W_f| <= 62?
#
# Reduction (see the attempt file, Claim 3): w.l.o.g. f(0) = 0 (complementing f
# negates W).  Let sigma = sum_j s_j (89 signs, odd).  W(0) = 1 + 23 sigma, so
# |W(0)| <= 62 forces sigma = +1 (case "u0") or sigma = -1 (case "u2").
# For a != 0, W = u + 8 m with m odd, u = 1 - sigma in {0, 2}, so
#   case u0: W_i in 8*(2k+1),  |W_i| <= 62  <=>  -56 <= W_i <= 56
#   case u2: W_i in 2 + 8*(2k+1), |W_i| <= 62 <=> -54 <= W_i <= 58
# We encode W_i = u + 8 + 16 k_i with integer k_i, which is exact.
# Symmetry: multiplying x by a primitive element shifts coset indices
# cyclically and permutes the Walsh rows, so w.l.o.g. b_0 = 1.
# usage: python3 milp2.py {u0|u2} time_limit_seconds [lo hi]
# (optional lo hi override the Walsh window, e.g. "u2 T -54 54" asks for nl >= 997)
import sys
import numpy as np
import highspy

case = sys.argv[1]
tl = float(sys.argv[2])
lines = open("A_sub23.txt").read().split("\n")
r = int(lines[0])
A = np.array([list(map(int, l.split())) for l in lines[1:r + 1]])
n = r - 1  # 89 coset variables
if case == "u0":
    u, ones, lo, hi = 0, 44, -56, 56     # sigma = +1: 45 plus signs, 44 ones
elif case == "u2":
    u, ones, lo, hi = 2, 45, -54, 58     # sigma = -1: 44 plus signs, 45 ones
else:
    raise SystemExit("case must be u0 or u2")
if len(sys.argv) > 4:
    lo, hi = int(sys.argv[3]), int(sys.argv[4])
klo = int(np.ceil((lo - u - 8) / 16))
khi = int(np.floor((hi - u - 8) / 16))
h = highspy.Highs()
h.setOptionValue("time_limit", tl)
h.setOptionValue("output_flag", True)
INT = highspy.HighsVarType.kInteger
for j in range(n):
    h.addVar(1 if j == 0 else 0, 1)               # b_j, with b_0 = 1
for i in range(n):
    h.addVar(klo, khi)                            # k_i for Walsh row i+1
h.changeColsIntegrality(2 * n, np.arange(2 * n, dtype=np.int32), np.array([INT] * (2 * n)))
idx_b = np.arange(n, dtype=np.int32)
# cardinality: sum b_j = ones
h.addRow(ones, ones, n, idx_b, np.ones(n))
for i in range(1, r):
    # W_i = 1 + sum_j A_ij - 2 sum_j A_ij b_j  ==  u + 8 + 16 k_{i}
    const = 1 + int(A[i, 1:].sum())
    idx = np.concatenate([idx_b, [n + i - 1]]).astype(np.int32)
    coef = np.concatenate([-2.0 * A[i, 1:], [-16.0]])
    rhs = u + 8 - const
    h.addRow(rhs, rhs, n + 1, idx, coef)
h.run()
st = h.getModelStatus()
print("case", case, "model status:", h.modelStatusToString(st))
if st == highspy.HighsModelStatus.kOptimal:
    b = np.round(h.getSolution().col_value[:n]).astype(int)
    v = np.concatenate([[1], 1 - 2 * b])
    W = A @ v
    print("max|W| =", int(np.abs(W).max()), "bits:", " ".join(map(str, b)))
