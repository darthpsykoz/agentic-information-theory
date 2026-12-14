#!/usr/bin/env python3
"""Exhaustive minimum group orders for admissible (2-asymmetric-error) syndrome labels.

For each n, find
  m_n        = least |G| over ALL finite abelian G carrying n admissible labels,
  m_n^cyc    = least m such that Z_m carries n admissible labels,
  m_n^{|2G|>1} = least |G| over abelian G that are NOT elementary abelian 2-groups,
and list every group of order m_n that works.  Labels a_1..a_n are admissible when
0, a_i, a_i + a_j (i<j) are 1 + n + n(n-1)/2 distinct elements.

The search is a complete backtracking search (labels in increasing element order),
so a "not found" answer for a group is a proof of non-existence for that group.
Also checks the referee bound  |G| (1 + 1/|2G|) >= n^2 - 3n + 2  on every hit.
"""

from itertools import product
import sys
import time


def factor(m):
    f, p = {}, 2
    while p * p <= m:
        while m % p == 0:
            f[p] = f.get(p, 0) + 1
            m //= p
        p += 1
    if m > 1:
        f[m] = f.get(m, 0) + 1
    return f


def partitions(e, maxpart=None):
    if maxpart is None:
        maxpart = e
    if e == 0:
        yield ()
        return
    for k in range(min(e, maxpart), 0, -1):
        for rest in partitions(e - k, k):
            yield (k,) + rest


def abelian_groups(m):
    """All abelian groups of order m, as tuples of cyclic orders (prime-power form)."""
    f = factor(m)
    per_prime = [[tuple(p ** k for k in part) for part in partitions(e)] for p, e in f.items()]
    for choice in product(*per_prime):
        yield tuple(x for c in choice for x in c) or (1,)


def table(moduli):
    elems = list(product(*(range(q) for q in moduli)))
    idx = {e: i for i, e in enumerate(elems)}
    add = [[idx[tuple((x + y) % q for x, y, q in zip(a, b, moduli))] for b in elems] for a in elems]
    return elems, add


def find_admissible(moduli, n):
    elems, add = table(moduli)
    order = len(elems)
    zero = 0
    labels = []

    def rec(start, used):
        if len(labels) == n:
            return True
        for a in range(start, order):
            if used >> a & 1:
                continue
            row = add[a]
            new = 1 << a
            ok = True
            for b in labels:
                s = row[b]
                bit = 1 << s
                if (used | new) & bit:
                    ok = False
                    break
                new |= bit
            if not ok:
                continue
            labels.append(a)
            if rec(a + 1, used | new):
                return True
            labels.pop()
        return False

    if rec(1, 1 << zero):
        return [elems[a] for a in labels]
    return None


def two_torsion(moduli):
    t = 1
    for q in moduli:
        t *= 2 if q % 2 == 0 else 1
    return t


def doubled_size(moduli):
    s = 1
    for q in moduli:
        s *= q // 2 if q % 2 == 0 else q
    return s


def main(nmax):
    print("n  lower=1+n+C(n,2)  m_n  groups attaining m_n         m_n^cyc  m_n(not exp 2)  "
          "n^2/m_n")
    for n in range(2, nmax + 1):
        t0 = time.time()
        lower = 1 + n + n * (n - 1) // 2
        m_all = m_cyc = m_ne2 = None
        winners = []
        m = lower
        while m_cyc is None or m_ne2 is None or m_all is None:
            for g in abelian_groups(m):
                exp2 = all(q == 2 for q in g)
                cyc = len(g) == 1 or all(
                    __import__("math").gcd(a, b) == 1 for i, a in enumerate(g) for b in g[i + 1:])
                need = (m_all is None or m_all == m) or (cyc and m_cyc is None) or (not exp2 and m_ne2 is None)
                if not need:
                    continue
                sol = find_admissible(g, n)
                if sol is None:
                    continue
                # referee bound S1 (on the full group, which here is generated or larger)
                assert m * (1 + 1 / doubled_size(g)) >= n * n - 3 * n + 2 - 1e-9
                assert m + two_torsion(g) >= n * n - 3 * n + 2
                if m_all is None or m_all == m:
                    m_all = m
                    winners.append((g, sol))
                if cyc and m_cyc is None:
                    m_cyc = m
                if not exp2 and m_ne2 is None:
                    m_ne2 = m
            m += 1
        gs = ", ".join("x".join(f"Z{q}" for q in g) for g, _ in winners)
        print(f"{n}  {lower:4d}  {m_all:4d}  {gs:28s} {m_cyc:5d}  {m_ne2:5d}   "
              f"{n * n / m_all:.4f}   ({time.time() - t0:.1f}s)")
        sys.stdout.flush()


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
