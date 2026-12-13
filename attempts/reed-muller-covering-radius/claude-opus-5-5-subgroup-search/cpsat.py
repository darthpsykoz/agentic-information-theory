# CP-SAT version of milp2.py (same model, exact integer arithmetic):
# b in {0,1}^89, b_0 = 1, sum b = ones, and for every Walsh row i = 1..89
#   W_i = 1 + sum_j (1 - 2 b_j) A[i][j+1]  in  u + 8 + 16 Z,  lo <= W_i <= hi.
# usage: python3 cpsat.py {u0|u2} time_limit_seconds workers [lo hi]
# "u2 T w -54 54" decides whether the (89,23) class has nonlinearity >= 997.
import sys
import numpy as np
from ortools.sat.python import cp_model

case, tl, workers = sys.argv[1], float(sys.argv[2]), int(sys.argv[3])
lines = open("A_sub23.txt").read().split("\n")
r = int(lines[0])
A = np.array([list(map(int, l.split())) for l in lines[1:r + 1]])
n = r - 1
if case == "u0":
    u, ones, lo, hi = 0, 44, -56, 56
elif case == "u2":
    u, ones, lo, hi = 2, 45, -54, 58
else:
    raise SystemExit("case must be u0 or u2")
if len(sys.argv) > 5:
    lo, hi = int(sys.argv[4]), int(sys.argv[5])
klo = -((-(lo - u - 8)) // 16)   # ceil
khi = (hi - u - 8) // 16         # floor
m = cp_model.CpModel()
b = [m.NewBoolVar(f"b{j}") for j in range(n)]
m.Add(b[0] == 1)
m.Add(sum(b) == ones)
for i in range(1, r):
    const = 1 + int(A[i, 1:].sum())
    k = m.NewIntVar(klo, khi, f"k{i}")
    # const - 2 sum A_ij b_j == u + 8 + 16 k
    m.Add(sum(int(-2 * A[i, j + 1]) * b[j] for j in range(n)) - 16 * k == u + 8 - const)
s = cp_model.CpSolver()
s.parameters.max_time_in_seconds = tl
s.parameters.num_search_workers = workers
s.parameters.log_search_progress = True
st = s.Solve(m)
print("case", case, "window", (lo, hi), "status:", s.StatusName(st), "wall", s.WallTime())
if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
    bb = np.array([s.Value(x) for x in b])
    v = np.concatenate([[1], 1 - 2 * bb])
    W = A @ v
    print("max|W| =", int(np.abs(W).max()), "bits:", " ".join(map(str, bb)))
