"""Referee: for each of the binary-K4 wiretapper row spaces where the linear rate is below the
partition bound d - max_P beta_P, also compute the linear-intrinsic bound
min over all linear J = f(Z) of CN(X|J) (exact ranks), to confirm the gap persists against it.
Usage: python3 -I referee_k4_gaps.py"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from referee_check import *
A, N = k4_source()
parts = [P for P in setparts([0, 1, 2, 3]) if len(P) >= 2]
Tparts = [partition_T(P, 4) for P in parts]
rows = []
for Wsp in all_subspaces(6):
    d, bvals, Nk, D = fls_quantities(A, Wsp, N)
    lin = d - max(Fraction(b, k) for (b, k) in bvals.values())
    pr = d - max(Fraction(b, k) for T, (b, k) in bvals.items() if any(same_space(list(T), Tp) for Tp in Tparts))
    if pr != lin:
        lint = min(cn_given(A, R, N, parts) for R in subspaces_of_span(Wsp))
        rows.append((len(Wsp), lin, pr, lint))
for r in sorted(rows):
    print("dimW=%d linear=%s partition=%s linear-intrinsic=%s" % (r[0], r[1], r[2], r[3]))
print("all gaps persist vs linear-intrinsic bound:", all(r[3] > r[1] for r in rows), " count", len(rows))
