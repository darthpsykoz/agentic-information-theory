"""Exact optimal expected number of adaptive OR tests for n iid Bern(p) items (zero error).

State after any history = (k alive coordinates, antichain of positive OR constraints of size>=2);
known zeros and forced ones are removed, coordinates relabelled, canonicalised under permutations.
Usage: python3 exact_small_n.py NMAX p1 p2 ...
"""
import sys, itertools
from math import log2


def solve(n, p):
    q = 1 - p
    memo = {}
    wt = [None]

    def canon(m, cons):
        best = None
        for perm in itertools.permutations(range(m)):
            cc = []
            for c in cons:
                nc = 0
                for i in range(m):
                    if c >> i & 1:
                        nc |= 1 << perm[i]
                cc.append(nc)
            key = tuple(sorted(cc))
            if best is None or key < best:
                best = key
        return (m, best if best is not None else ())

    def simplify(k, cons, zeros):
        cons = [c & ~zeros for c in cons]
        alive = ((1 << k) - 1) & ~zeros
        while True:
            ones = 0
            for c in cons:
                assert c != 0
                if c & (c - 1) == 0:
                    ones |= c
            if not ones:
                break
            cons = [c for c in cons if not (c & ones)]
            alive &= ~ones
        idx = [i for i in range(k) if alive >> i & 1]
        newc = set()
        for c in cons:
            nc = 0
            for j, i in enumerate(idx):
                if c >> i & 1:
                    nc |= 1 << j
            newc.add(nc)
        newc = [c for c in newc if not any(d != c and (d & c) == d for d in newc)]
        return canon(len(idx), newc)

    def V(state):
        if state in memo:
            return memo[state]
        k, cons = state
        if k == 0:
            return 0.0
        feas = [x for x in range(1 << k) if all(x & c for c in cons)]
        w = {x: p ** bin(x).count('1') * q ** (k - bin(x).count('1')) for x in feas}
        W = sum(w.values())
        best = float('inf')
        for S in range(1, 1 << k):
            if any((c & S) == c for c in cons):
                continue
            Wn = sum(w[x] for x in feas if x & S == 0)
            pn = Wn / W
            if pn <= 0 or pn >= 1:
                continue
            val = 1 + pn * V(simplify(k, list(cons), S)) + (1 - pn) * V(simplify(k, list(cons) + [S], 0))
            if val < best:
                best = val
        memo[state] = best
        return best

    return V((n, ())), len(memo)


def h(p):
    return -p * log2(p) - (1 - p) * log2(1 - p)


if __name__ == '__main__':
    N = int(sys.argv[1])
    for p in [float(a) for a in sys.argv[2:]]:
        q = 1 - p
        c = (2 - q * q) / (1 + q)
        for n in range(1, N + 1):
            v, s = solve(n, p)
            print(f"p={p:.4f} n={n} T*={v:.6f} T*/n={v/n:.6f} n*c={n*c:.6f} "
                  f"T*-nc={v-n*c:+.6f} h={h(p):.5f} states={s}", flush=True)
