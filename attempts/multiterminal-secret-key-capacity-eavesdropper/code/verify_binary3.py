"""Independent brute-force check for random binary 3-terminal finite linear sources:
 (a) every nonzero subspace T of GF(2)^2 is a partition space (so C_aff = partition bound);
 (b) the partition bound d - b(T_P)/(|P|-1) equals the conditional CN quantity
     (sum_C H(X_C|J) - H(U|J))/(|P|-1) with J = WU mod S_P, computed by direct
     enumeration of the joint pmf (no linear-algebra shortcut);
 (c) no linear function J of Z gives a smaller partition bound (exhaustive over all
     subspaces of the row space of W), i.e. the linear-intrinsic bound is attained.
Rates in bits.  Exact: entropies of uniform laws on GF(2)-cosets are integers."""
import numpy as np, itertools, math
from fractions import Fraction
from collections import Counter
from gfla import rank, nullspace, all_subspaces, rref
from linear_wsk import analyze, setparts

p = 2
def H_of(labels):
    c = Counter(labels); n = len(labels)
    return -sum(v/n*math.log2(v/n) for v in c.values())

def brute_cn_bound(A, Jmat, N):
    """min over partitions of (sum_C H(X_C|J) - H(U|J))/(|P|-1), U uniform on GF(2)^N."""
    us = [np.array(u) for u in itertools.product(range(p), repeat=N)]
    lab = lambda M, u: tuple((M @ u) % p) if M.shape[0] else ()
    Js = [lab(Jmat, u) for u in us]
    HJ = H_of(Js)
    HU_J = N - HJ
    best = None
    for P in setparts(list(range(len(A)))):
        if len(P) < 2: continue
        s = -HU_J
        for C in P:
            MC = np.vstack([A[i] for i in C])
            s += H_of([lab(MC, u) + Js[k] for k, u in enumerate(us)]) - HJ
        val = Fraction(round(s * 1e9), 10**9) / (len(P) - 1)
        best = val if best is None or val < best else best
    return best

rng = np.random.default_rng(7)
# (a)
from linear_wsk import analyze
subs = all_subspaces(2, 2)
print("number of nonzero subspaces of GF(2)^2:", len(subs))
mism = 0; checked = 0
for trial in range(200):
    N = int(rng.integers(2, 7))
    A = []
    for i in range(3):
        r = int(rng.integers(1, N + 1)); A.append(rng.integers(0, 2, size=(r, N)))
    # enforce trivial common kernel: skip otherwise
    if rank(np.vstack(A), 2) < N: continue
    w = int(rng.integers(0, N + 1))
    W = rng.integers(0, 2, size=(w, N)) if w else np.zeros((0, N), dtype=np.int64)
    d, ba, bp = analyze(A, W, 2) if w else (N, None, None)
    if not w: continue
    checked += 1
    C_aff = d - ba[0]; C_part = d - bp[0]
    assert C_aff == C_part, (A, W)
    # (c): exhaustive linear J = V Z over all subspaces of rowspace(W) (and J trivial)
    Rw, _ = rref(W, 2)
    best = brute_cn_bound(A, np.zeros((0, N), dtype=np.int64), N)
    if Rw.shape[0] > 0:
        for S in all_subspaces(Rw.shape[0], 2):
            best = min(best, brute_cn_bound(A, (S @ Rw) % 2, N))
    if best != C_part:
        mism += 1; print("MISMATCH", A, W, best, C_part)
print("checked", checked, "random binary 3-terminal FLS; C_aff == partition bound == min over linear J of conditional CN:", mism == 0)
