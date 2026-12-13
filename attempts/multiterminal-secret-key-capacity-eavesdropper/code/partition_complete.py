"""Count nonzero subspaces of GF(q)^m/<1> (= GF(q)^{m-1}) versus partition subspaces,
for small (q, m).  Equality only for (q, m) = (2, 3) (Proposition 2)."""
import numpy as np
from gfla import all_subspaces, rref
from linear_wsk import setparts
for q, m in [(2, 3), (3, 3), (2, 4), (5, 3), (2, 5)]:
    subs = all_subspaces(m - 1, q)
    keys = set()
    for P in setparts(list(range(m))):
        if len(P) < 2: continue
        vecs = []
        for blk in P:
            t = np.zeros(m, dtype=np.int64); t[blk] = 1; vecs.append((t[:m-1] - t[m-1]) % q)
        R, _ = rref(np.array(vecs), q); keys.add(R.tobytes() + bytes([R.shape[0]]))
    print(q, m, "subspaces", len(subs), "partition subspaces", len(keys))
