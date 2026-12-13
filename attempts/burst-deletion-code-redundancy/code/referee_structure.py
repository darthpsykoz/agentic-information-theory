"""Referee: independent brute-force of the structural Claims 1-3 of
2026-12-13-claude-opus-5-5-perfect-burst-codes.md (no canonical-form shortcut is used).
 Claim 1: |I_b(y)| = 2^{b-1}(m+2) (binary) and q^b + m(q-1)q^{b-1} (q-ary).
 Claim 2: pi(x) = (P_r xor P_0)_{r=1..b-1} splits I_b(y) into 2^{b-1} fibres of size m+2.
 Claim 3: residue-indexed content d of an insertion is the same for every representation of x;
          inside a fibre, the elements of type e, sorted by their rightmost representation p,
          have T_e = sum_i i*(x_i xor e_{i mod b}) dropping by exactly b each step.
Usage: python3 referee_structure.py BMAX NMAX"""
import sys
from itertools import product
def reps(y, b, q=2):
    """map x -> list of (p, c) with x = y[:p] + c + y[p:]"""
    R = {}
    for p in range(len(y) + 1):
        for c in product(range(q), repeat=b):
            R.setdefault(y[:p] + c + y[p:], []).append((p, c))
    return R
def main(BMAX, NMAX):
    for q in (2, 3):
        for b in range(1, (BMAX if q == 2 else 3) + 1):
            for m in range(0, (NMAX - b if q == 2 else 5 - b) + 1):
                for y in product(range(q), repeat=m):
                    R = reps(y, b, q)
                    assert len(R) == q ** b + m * (q - 1) * q ** (b - 1), (q, b, y)
                    if q != 2: continue
                    fib = {}
                    for x, lst in R.items():
                        par = [sum(x[r::b]) % 2 for r in range(b)]
                        key = tuple(par[r] ^ par[0] for r in range(1, b))
                        ds = {tuple(c[(r - p) % b] for r in range(b)) for p, c in lst}
                        assert len(ds) == 1                   # type well defined
                        d = ds.pop(); pc = max(p for p, c in lst)
                        fib.setdefault(key, []).append((pc, d, x))
                    assert len(fib) == 2 ** (b - 1)
                    for key, v in fib.items():
                        assert len(v) == m + 2, (b, y, key, len(v))
                        types = {}
                        for pc, d, x in v: types.setdefault(d, []).append((pc, x))
                        assert len(types) == 2 and set(types) == {tuple(types and list(types)[0]), tuple(1 - t for t in list(types)[0])}
                        for e, lst in types.items():
                            lst.sort()
                            assert len({pc for pc, _ in lst}) == len(lst)
                            T = [sum(i * (x[i] ^ e[i % b]) for i in range(len(x))) for _, x in lst]
                            assert all(T[k] - T[k + 1] == b for k in range(len(T) - 1))
            print("q=%d b=%d: all y up to length %d OK" % (q, b, (NMAX - b if q == 2 else 5 - b)), flush=True)
if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]))
