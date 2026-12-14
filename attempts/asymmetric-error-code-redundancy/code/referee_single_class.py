#!/usr/bin/env python3
"""Scope probe: single 2-AEC syndrome classes with NON-admissible labels.

The audited attempt restricts to admissible labels (every class corrects two
asymmetric errors).  A group-theoretic (Constantin-Rao style) code only needs the
ONE class used to be 2-AEC.  For small n we compare
   best_adm(n)    = max class size over admissible labels in Z_m, m <= M,
   best_single(n) = max size of a 2-AEC class over ALL labels in Z_m, m <= M,
by exhaustive enumeration of label multisets (zero and repeats allowed).
This is finite evidence about the scope restriction only.
"""

from itertools import combinations, combinations_with_replacement
import sys


def is_2aec(words):
    for x, y in combinations(words, 2):
        if max(bin(x & ~y).count("1"), bin(y & ~x).count("1")) <= 2:
            return False
    return True


def run(n, M):
    best_adm = best_single = 0
    witness = None
    for m in range(1, M + 1):
        for labels in combinations_with_replacement(range(m), n):
            sums = [0] + list(labels) + [(a + b) % m for a, b in combinations(labels, 2)]
            adm = len(set(sums)) == len(sums)
            cls = {}
            for x in range(1 << n):
                s = 0
                for i in range(n):
                    if x >> i & 1:
                        s += labels[i]
                cls.setdefault(s % m, []).append(x)
            sizes = sorted(((len(w), w) for w in cls.values()), key=lambda t: -t[0])
            if adm:
                best_adm = max(best_adm, sizes[0][0])
            for size, words in sizes:
                if size <= best_single:
                    break
                if is_2aec(words):
                    best_single = size
                    witness = (m, labels)
                    break
    return best_adm, best_single, witness


if __name__ == "__main__":
    limits = {4: 30, 5: 24, 6: 18, 7: 14}
    for n, M in limits.items():
        a, s, w = run(n, M)
        print(f"n={n}: best admissible-class size {a}, best single 2-AEC class size {s} "
              f"(cyclic groups Z_m, m <= {M}; witness m, labels = {w})")
        sys.stdout.flush()
