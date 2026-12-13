"""Binary K4 PIN, Eve sees the three perfect-matching sums.
 - affine capacity and partition bound (exact);
 - Gohari-Anantharam-type bound  min_J [ CN(X|J) + I(U;J|Z) ] over ALL linear J = V U
   (all 2825 subspaces V of GF(2)^6), CN(X|J) = min_P (sum_C H(X_C|J) - H(U|J))/(|P|-1).
All quantities are exact rationals (entropies of uniform cosets are ranks)."""
import numpy as np, itertools
from fractions import Fraction
from gfla import rank, all_subspaces
from linear_wsk import analyze, pin_source, setparts
E = list(itertools.combinations(range(4), 2))
A, N = pin_source(4, E)
idx = {e: k for k, e in enumerate(E)}
def vec(*es):
    v = np.zeros(N, dtype=np.int64)
    for e in es: v[idx[e]] = 1
    return v
W = np.array([vec((0,1),(2,3)), vec((0,2),(1,3)), vec((0,3),(1,2))])
d, ba, bp = analyze(A, W, 2)
print("d =", d, " C_aff =", d - ba[0], " partition bound =", d - bp[0], bp[1])
parts = [P for P in setparts(list(range(4))) if len(P) >= 2]
def cn_given(V):
    # H(X_C|J) = rank([A_C;V]) - rank(V);  H(U|J) = N - rank(V)
    rV = rank(V, 2) if V.shape[0] else 0
    best = None
    for P in parts:
        s = -(N - rV)
        for C in P:
            MC = np.vstack([A[i] for i in C] + ([V] if V.shape[0] else []))
            s += rank(MC, 2) - rV
        val = Fraction(s, len(P) - 1)
        best = val if best is None or val < best else best
    return best
rW = rank(W, 2)
best = (cn_given(np.zeros((0, N), dtype=np.int64)), 'J const')
for V in all_subspaces(N, 2):
    cost = rank(np.vstack([V, W]), 2) - rW
    val = cn_given(V) + cost
    if val < best[0]: best = (val, V.tolist())
print("min over linear J of CN(X|J) + I(U;J|Z) =", best[0], best[1])
# linear-intrinsic: J = function of Z only
bestZ = min(cn_given(V) for V in [np.zeros((0, N), dtype=np.int64)] + [(S @ W) % 2 for S in all_subspaces(3, 2)])
print("min over linear J = f(Z) of CN(X|J) =", bestZ)
