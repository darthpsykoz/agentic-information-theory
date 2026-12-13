# Sparse exact model for the (89,23) class (Claim 3(e) of the attempt file).
# eta = -1 + 8 t with t in {-1,0,1}, 33 nonzeros.  With f(0) = 0 (s_0' = 1),
#   W_i = 1 - sigma + 8 R_i,   R_i = sum_j t_{i+j} s_j   (33 terms, odd).
# case u0 (sigma = +1): nl = 996  <=>  all |W_i| <= 56  <=>  R_i in [-7, 7]
# case u2 (sigma = -1): nl >= 997 <=>  all |W_i| <= 54  <=>  R_i in [-7, 5]
#                       nl >= 995 <=>  all W_i in [-54,58] <=> R_i in [-7, 7]
# usage:
#   python3 sparse_model.py cpsat {u0|u2} Rlo Rhi time_limit workers
#   python3 sparse_model.py highs {u0|u2} Rlo Rhi time_limit
import sys
import numpy as np
from gf import gauss_matrix

solver, case = sys.argv[1], sys.argv[2]
Rlo, Rhi, tl = int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5])
S = gauss_matrix(23)
eta = S[0]
assert all(S[i, j] == eta[(i + j) % 89] for i in range(89) for j in range(89))
t = (eta + 1) // 8
assert set(t.tolist()) <= {-1, 0, 1} and np.count_nonzero(t) == 33
n = 89
ones = {"u0": 44, "u2": 45}[case]
rows = [[(j, int(t[(i + j) % n])) for j in range(n) if t[(i + j) % n] != 0] for i in range(n)]
# R_i = sum t (1 - 2 b_j) = sum t - 2 sum t b_j
if solver == "cpsat":
    from ortools.sat.python import cp_model
    workers = int(sys.argv[6])
    m = cp_model.CpModel()
    b = [m.NewBoolVar(f"b{j}") for j in range(n)]
    m.Add(b[0] == 1)
    m.Add(sum(b) == ones)
    for row in rows:
        tot = sum(c for _, c in row)
        expr = tot - 2 * sum(c * b[j] for j, c in row)
        m.Add(expr >= Rlo)
        m.Add(expr <= Rhi)
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = tl
    s.parameters.num_search_workers = workers
    st = s.Solve(m)
    status = s.StatusName(st)
    sol = [s.Value(x) for x in b] if st in (cp_model.OPTIMAL, cp_model.FEASIBLE) else None
    print("cpsat", case, (Rlo, Rhi), "status:", status, "wall", round(s.WallTime(), 1))
else:
    import highspy
    h = highspy.Highs()
    h.setOptionValue("time_limit", tl)
    for j in range(n):
        h.addVar(1 if j == 0 else 0, 1)
    h.changeColsIntegrality(n, np.arange(n, dtype=np.int32),
                            np.array([highspy.HighsVarType.kInteger] * n))
    h.addRow(ones, ones, n, np.arange(n, dtype=np.int32), np.ones(n))
    for row in rows:
        tot = sum(c for _, c in row)
        idx = np.array([j for j, _ in row], dtype=np.int32)
        coef = np.array([-2.0 * c for _, c in row])
        h.addRow(Rlo - tot, Rhi - tot, len(row), idx, coef)
    h.run()
    st = h.getModelStatus()
    status = h.modelStatusToString(st)
    sol = (np.round(h.getSolution().col_value[:n]).astype(int).tolist()
           if st == highspy.HighsModelStatus.kOptimal else None)
    print("highs", case, (Rlo, Rhi), "status:", status)
if sol is not None:
    v = np.concatenate([[1], 1 - 2 * np.array(sol)])
    W0 = 1 + 23 * v[1:].sum()
    W = 1 + S @ v[1:]
    mx = max(abs(int(W0)), int(np.abs(W).max()))
    print("max|W| =", mx, "nl =", 1024 - mx // 2, "bits:", "".join(map(str, sol)))
