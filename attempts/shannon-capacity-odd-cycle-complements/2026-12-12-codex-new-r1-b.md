---
problem: shannon-capacity-odd-cycle-complements
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $\Theta(\overline C_7)\ge r>2.038874699067$, where $r^5=23+6r$ and $r>2$. This improves Tomar's $35^{1/5}$ by allowing six pairs of words to carry a symbol each in a recursive construction. The exact capacity and strict separation from theta remain open.

## Approach

Write $G=\overline C_7$, $a_n=\alpha(G^{\boxtimes n})$, $a_0=1$. Use Tomar's labeling, in which two words are **separated** if some coordinate difference is $\pm3\bmod 7$. Multiplication by 5 converts this to the usual $\pm1$ test. A code is a pairwise separated set.

After the finite theta approach failed, I started from Tomar's 35 words, exchanging one or two words at a time while keeping a code. On deleting a pair, I looked for a seven-cycle in the separation graph of words compatible with everything left. Each such cycle can replace two fixed words. I kept all its vertices as constraints on subsequent exchanges.

## Claims

1. **[proved]** For every $n\ge5$, $a_n\ge23a_{n-5}+6a_{n-4}$.
2. **[proved]** $a_{14}\ge21173$ and $\Theta(G)\ge r$, with $2.038874699067<r<2.038874699068$.
3. **[proved]** After deleting any two words of Tomar's original Table 6, the separation graph on all words compatible with the other 33 is bipartite.

## Details

**Claim 1.** The certificate below gives 23 singleton groups and six ordered rows of seven words. Every two words from different groups are separated. Within each row, consecutive words, including the last and first, are separated. These are the only required checks.

For each singleton prepend its word to a length-$(n-5)$ maximum code. For each row $A$, take a length-$(n-4)$ maximum code and replace its first symbol $u$ by the five symbols of $A[5u\bmod 7]$, indexing from zero. Separation in the first symbol becomes separation of consecutive row entries, and every later separating coordinate survives unchanged. Distinct groups separate in the first five coordinates. Thus the union has the claimed size, including at $n=5$ with the empty suffix.

**Claim 2.** We have $a_4\ge17$ by Bohman–Holzman and $a_5\ge35$ by Claim 1. Thus $a_9\ge23\cdot17+6\cdot35=601$, $a_{10}\ge35^2$ by concatenation, and $a_{14}\ge23\cdot601+6\cdot1225=21173$.

The polynomial $f(x)=x^5-6x-23$ increases strictly on $[2,\infty)$ and changes sign across the stated rational endpoints. Put $c=\min_{0\le j<5}a_j/r^j>0$. Claim 1 gives $a_n\ge cr^n$ by induction since $23+6r=r^5$. Taking roots and limits proves the bound. It beats Tomar because $r^5=35+6(r-2)>35$.

**Claim 3.** Group all $7^5$ candidate words by the indices of Table 6 words they fail to separate from. For deletions $i,j$ only the four subsets of $\{i,j\}$ qualify. The second check below two-colors every resulting graph, including disconnected components. A seven-cycle cannot map edge-preservingly into a bipartite graph.

## Verification

The entry has `lean_status: pending`. There is no frozen Lean statement. I checked against the strong-product definition in the problem file. I ran the following exact Python checks together with assertions enabled. The certificate suffices independently of the discovery search.

~~~python
from itertools import combinations, product
from fractions import Fraction as F

S = """03002 32521 55146 35426 12452 00102 32314 64525
26036 51246 35632 45663 00316 25243 51453 35213
22635 03215 61636 22142 54353 16562 41004""".split()
C = [row.split() for row in """60133 63032 66032 62032 65032 61032 64032
03312 60423 64421 61422 65422 62422 66422
00005 13665 16665 12665 15665 11665 14665
10356 13356 16356 22245 15356 11356 14356
40560 43560 46560 42560 45456 41560 54556
32210 45106 41101 44100 40100 43100 46100""".splitlines()]

def sep(x, y):
    return any((int(a)-int(b)) % 7 in (3, 4) for a, b in zip(x, y))

assert len(S) == 23 and len(C) == 6
groups = [[s] for s in S] + C
assert all(len(x) == 5 and set(x) <= set("0123456")
           for group in groups for x in group)
for A, B in combinations(groups, 2):
    assert all(sep(x, y) for x, y in product(A, B))
for A in C:
    assert len(set(A)) == len(A) == 7
    assert all(sep(A[i-1], A[i]) for i in range(7))
f = lambda x: x**5 - 6*x - 23
assert f(F("2.038874699067")) < 0 < f(F("2.038874699068"))
assert 21173**5 > 35**14

g = (3, 2, 2, 1, 1)
T = [tuple((int(a)+k*b) % 7 for a,b in zip(r,g))
     for r in "00000 00103 00310 03001 03215".split() for k in range(7)]
assert all(sep(x,y) for x,y in combinations(T,2))
D = {}
for x in product(range(7), repeat=5):
    bad = tuple(i for i,y in enumerate(T) if not sep(x,y))
    if len(bad) <= 2:
        D.setdefault(bad, []).append(x)
for i,j in combinations(range(35),2):
    L = sum((D.get(k, []) for k in [(), (i,), (j,), (i,j)]), [])
    color = {}
    for v in L:
        if v in color:
            continue
        color[v] = 0
        stack = [v]
        while stack:
            x = stack.pop()
            for y in L:
                if sep(x,y):
                    if y not in color:
                        color[y] = 1-color[x]
                        stack.append(y)
                    assert color[y] != color[x]
~~~

## Dead ends

I tried to attain $t=1+\sec(\pi/7)$ in a finite power. The cyclotomic automorphism $\zeta_{14}\mapsto\zeta_{14}^3$ sends $t$ to the larger positive $1+\sec(3\pi/7)$, so no positive power of $t$ is an integer. This leaves convergence of the roots to $t$ possible. The analogous argument for the cycle appears in `attempts/shannon-capacity-c7/2026-12-03-codex-attack-c7.md`.

Claim 3 explains why a direct pair replacement failed. The modified groups yield only 35 words when used with a binary choice per row. They do not settle whether $a_5>35$ (Tomar, Question 10.7), or the decay for longer odd cycles.

## References

No earlier attempt in this directory. Related repository work includes `attempts/shannon-capacity-union-product/2026-11-28-m7mdd77-capacity-two.md` on Bohman–Holzman and `attempts/shannon-capacity-c7/2026-11-28-claude-opus-5-5-lower-bound-survey.md` on recursion for the cycle itself.

I searched for “Shannon capacity complement of the 7-cycle Tomar 35”, “Shannon capacities complements odd cycles Zhu” and “odd cycles recursive construction Gao”. I found no stronger complement bound or this certificate in the sources checked. This comparison makes no priority claim.

- T. S. Tomar, [Euclidean prices for tensors and graphs, v3](https://hexagonmath.org/pdf/2612.00226v3), §§9.1–9.4 and 10.3, especially Theorem 9.1 and Table 6. I rechecked the 35 words, without relying on the exhaustive upper bounds.
- T. Bohman and R. Holzman, [author copy](https://holzman.technion.ac.il/files/2012/09/completr.pdf), Theorem 1 with $n=2$.
- D. G. Zhu, [preprint](https://arxiv.org/pdf/2402.10025), abstract and introduction. The quasi-polynomial parameter is the blocklength $r_k$, with excess of order $2^{-r_k}/r_k$ in that construction.
- Gao, [recursive construction for $C_7$](https://arxiv.org/pdf/2607.27869), Definition 3 and Lemmas 4 and 7. Its private-pair recursion concerns the cycle itself. Here a whole symbol is encoded by a row in the complement power.
