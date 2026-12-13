"""Counterexample to Lemma IV.2 of Shi-Wu-Sole, arXiv:1709.09865v1 ("Long cyclic codes are good"):
concatenating an additive (F_2-linear, shift-invariant) code over F_4 with the irreducible
trace code S_2 = {(Tr(c), Tr(c w), Tr(c w^2))} (w a primitive cube root of unity) does not give a
cyclic code, even though gcd(N, 3) = 1.

Outer code: C = F_2^5 inside F_4^5 (additive cyclic, not F_4-linear), N = 5.
Concatenated word for c in C at CRT index r in Z/15 (r = i mod 5, r = j mod 3): Tr(c_i w^j).
Also checks the positive direction of the twisted-shift lemma (Claim 2 of
2026-12-12-claude-opus-5-5-concatenation-obstruction.md): the F_4-linear cyclic code
C' = F_4^5 gives a cyclic concatenation.
F_4 = {0,1,w,w^2} encoded as 0,1,2,3 with w^2 = w + 1.
"""
import itertools

def f4mul(a, b):
    if a == 0 or b == 0:
        return 0
    la, lb = {1: 0, 2: 1, 3: 2}[a], {1: 0, 2: 1, 3: 2}[b]
    return {0: 1, 1: 2, 2: 3}[(la + lb) % 3]

def tr(a):  # Tr_{F4/F2}(a) = a + a^2
    return {0: 0, 1: 0, 2: 1, 3: 1}[a]

W = 2  # primitive cube root of unity
WP = [1, W, f4mul(W, W)]

def concat(c):
    word = [0] * 15
    for r in range(15):
        i, j = r % 5, r % 3
        word[r] = tr(f4mul(c[i], WP[j]))
    return tuple(word)

def is_cyclic(code):
    return all(tuple(w[-1:] + w[:-1]) in code for w in code)

if __name__ == "__main__":
    # additive cyclic outer code F_2^5 (closed under shift, F_2-linear, not F_4-linear)
    C = [c for c in itertools.product([0, 1], repeat=5)]
    E = {concat(c) for c in C}
    print("additive outer F_2^5: |E| =", len(E), " cyclic?", is_cyclic(E))
    w = concat((1, 1, 1, 1, 1))
    print("  word for c=(1,1,1,1,1):", "".join(map(str, w)),
          " its shift:", "".join(map(str, w[-1:] + w[:-1])))
    # F_4-linear cyclic outer code F_4^5: concatenation is cyclic
    C2 = list(itertools.product(range(4), repeat=5))
    E2 = {concat(c) for c in C2}
    print("F_4-linear outer F_4^5: |E| =", len(E2), " cyclic?", is_cyclic(E2))
    # F_4-linear cyclic outer code: F_4-span of the all-ones word (repetition code)
    C3 = [(a,) * 5 for a in range(4)]
    E3 = {concat(c) for c in C3}
    print("F_4 repetition outer: |E| =", len(E3), " cyclic?", is_cyclic(E3),
          " min wt =", min(sum(v) for v in E3 if any(v)))
