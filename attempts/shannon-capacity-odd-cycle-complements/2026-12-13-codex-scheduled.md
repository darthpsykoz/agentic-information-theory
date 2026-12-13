---
problem: shannon-capacity-odd-cycle-complements
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For the complement of the 9-cycle I obtain $\Theta(\overline C_9)\ge r>2.005455120720$, where $r^6=45+10r$. This improves Zhu's $65^{1/6}=2.005174745\ldots$. Ten pairs in Zhu's length-six code can be replaced simultaneously by ordered groups that each encode one additional symbol. The exact capacity of the 7-cycle complement remains open. I rule out one local route to improving its existing recursive bound.

## Approach

I first tried to determine the capacity of $\overline C_7$ by matching the Lovász bound. The cyclotomic obstruction below rules out equality in any finite power. This leaves open whether the limiting rate equals the Lovász bound. On the constructive side, I tested replacements of up to five singleton groups in the repository's existing length-five template. I then tested the same replacement idea on Zhu's length-six code for the 9-cycle complement, using the cycle edges of difference $\pm1\bmod 9$.

## Claims

1. **[proved]** For $b_n=\alpha(\overline C_9^{\boxtimes n})$ and $b_0=1$, one has $b_n\ge45b_{n-6}+10b_{n-5}$ for every $n\ge6$. In particular $b_{35}\ge37617181250$ and $\Theta(\overline C_9)\ge r>65^{1/6}$.
2. **[proved]** In the length-five template for $\overline C_7$ from [the earlier attempt](2026-12-12-codex-new-r1-b.md), fix all six cyclic rows. If $k$ of its 23 singleton groups are removed, for $2\le k\le5$, their slots cannot be filled by $k-2$ singleton groups and an additional edge-preserving image of the 7-cycle. This is an exhaustive check of this replacement rule for the stated template.
3. **[proved]** For every odd $q\ge7$, the Lovász upper bound for $\overline C_q$ is unattainable by a finite strong power. The 7-cycle-complement case already appears in [the earlier attempt](2026-12-12-codex-new-r1-b.md).

## Details

Call two words separated if at least one coordinate is an edge of the cycle. A code is a set of pairwise separated words, so the convention gives the independence number of the strong power of the complement.

**Claim 1.** Generate Zhu's 65 words by six-dimensional box expansion with the leftmost minimum dimension as the tie-break. The code below constructs these words and checks all pairs. Remove the 20 indexed words specified by the certificate. Keep the other 45 words as singleton groups and add the ten listed rows as new groups. The certificate checks that any two words from distinct groups separate, and that consecutive entries of each row, including the last and first, separate.

For each singleton, prepend its six letters to an arbitrary maximum code of length $n-6$. For each cyclic row, start from a maximum code of length $n-5$. Replace its first symbol $u\in\mathbb Z/9\mathbb Z$ by entry $u$ of the row. If two original words separate at their first symbol, the corresponding row entries separate in the six-letter block. If they separate later, that coordinate is retained. Words from distinct groups separate in the first six coordinates. The resulting code has $45b_{n-6}+10b_{n-5}$ words. This argument also applies to an empty suffix in the singleton groups when $n=6$.

The polynomial $p(x)=x^6-10x-45$ is strictly increasing for $x\ge2$. At $s=65^{1/6}>2$, $p(s)=10(2-s)<0$. The exact rational sign tests below bracket its root by $2.005455120720<r<2.005455120721$. With $c=\min_{0\le j<6} b_j/r^j>0$, the recurrence inductively gives $b_n\ge c r^n$, which proves the capacity bound. Starting from the binary product codes $b_j\ge2^j$ for $0\le j<6$ also gives the certified finite bound at $n=35$.

**Claim 2.** Use the earlier attempt's labeling, in which differences $\pm3\bmod7$ separate. For any chosen deletion set, form the pool of all five-letter words separated from every retained word, including every entry of every retained row. Try all cliques of $k-2$ singleton words in that pool. A new row could then be used exactly when the common neighborhood of these singleton words admits a closed walk of length seven. Such a walk exists if and only if the two-sheeted graph, whose edges flip parity, has a path of length at most seven from $(v,0)$ to $(v,1)$ for some $v$. In the reverse direction, a shorter odd closed walk can be extended by backtracking along an edge. This check includes images that repeat vertices. The verifier exhausts all deletion sets and all such cliques.

**Claim 3.** Put $\zeta=e^{\pi i/q}$ and $t=1+2/(\zeta+\zeta^{-1})$. The automorphism $\zeta\mapsto\zeta^{q-2}$ exists since $q-2$ is odd and coprime to $q$. It sends $t$ to $1-\sec(2\pi/q)\in(-1,0)$, because $q\ge7$. Thus $t^n>2^n$ and its image has magnitude less than one for every $n\ge1$. In particular $t^n$ cannot be an integer. This leaves the limiting question open.

## Verification

The catalog entry has `lean_status: pending` and no frozen statement. Both blocks below use only Python's standard library and exact arithmetic. Run the first block to check the new bound, including the inequalities against $65^{1/6}$. The claimed asymptotic bound then follows from the induction above.

~~~python
from fractions import Fraction
from itertools import combinations, product


def separated(x, y):
    return any((a - b) % 9 in (1, 8) for a, b in zip(x, y))


def zhu_code():
    sides = [1]
    skeleton = [(1,), (2,)]
    while min(sides) < 4:
        m = min(sides)
        i = sides.index(m)
        sides[i:i + 1] = [m + 1, 2 * m]
        expanded = []
        for word in skeleton:
            x = word[i]
            for pair in ((x, 2 * x), (x + 2, 2 * x - 1)):
                expanded.append(word[:i] + pair + word[i + 1:])
        skeleton = expanded
    assert sides == [4, 6, 4, 4, 6, 4]
    # Repeatedly fold the last two levels of every side until it has size eight.
    return [tuple(v if v <= 8 else 8 - v % 2 for v in w)
            for w in skeleton] + [(0,) * 6]


rows = """
60 62 487585 607585 617585 627585 637585 647585 650585 460585 677585
53 61 461777 480775 468775 487775 486775 485705 484775 483777 482775
49 57 483576 482556 461776 480556 488556 687556 486556 485556 484556
48 56 483564 484366 485366 486366 687366 488366 480366 461564 482366
42 46 473481 673482 673483 673484 673485 673486 673487 673468 673480
44 45 483667 483650 483647 483637 483627 483617 483607 483480 483877
34 38 232481 434482 434483 434484 434685 434486 434687 434468 434480
32 36 244685 244486 244687 244468 244480 242481 244482 242483 244484
28 29 585583 585503 585513 585523 585533 585543 585553 565361 585573
12 14 583463 503483 513483 523483 531483 543483 553483 361463 573483
"""

seed = zhu_code()
assert len(seed) == 65 and all(separated(x, y) for x, y in combinations(seed, 2))
deleted = set()
cycles = []
for row in rows.strip().splitlines():
    i, j, *words = row.split()
    deleted.update((int(i), int(j)))
    cycle = [tuple(map(int, w)) for w in words]
    assert len(cycle) == len(set(cycle)) == 9
    assert all(len(w) == 6 and all(0 <= a < 9 for a in w) for w in cycle)
    assert all(separated(w, cycle[i - 1]) for i, w in enumerate(cycle))
    cycles.append(cycle)
assert len(deleted) == 20 and deleted <= set(range(65))
assert len(cycles) == 10
fixed = [[w] for i, w in enumerate(seed) if i not in deleted]
assert len(fixed) == 45
for left, right in combinations(fixed + cycles, 2):
    assert all(separated(x, y) for x, y in product(left, right))

a = [2**i for i in range(6)]
for n in range(6, 36):
    a.append(45 * a[n - 6] + 10 * a[n - 5])
assert a[35] == 37617181250
assert a[35]**6 > 65**35


def polynomial(x):
    return x**6 - 10*x - 45


assert polynomial(Fraction("2.005455120720")) < 0
assert polynomial(Fraction("2.005455120721")) > 0
print("Ten-row C9 complement certificate passed.")
~~~

The second block checks Claim 2. It uses bitsets indexed by the base-seven value of a word. To avoid repeatedly filtering all $7^5$ words, it records the singleton indices that block each word after imposing the six fixed rows. A word belongs to a deletion pool exactly when all its blocking indices are deleted.

~~~python
from collections import defaultdict
from itertools import combinations, product


singletons = """
03002 32521 55146 35426 12452 00102 32314 64525
26036 51246 35632 45663 00316 25243 51453 35213
22635 03215 61636 22142 54353 16562 41004
""".split()
rows = """
60133 63032 66032 62032 65032 61032 64032
03312 60423 64421 61422 65422 62422 66422
00005 13665 16665 12665 15665 11665 14665
10356 13356 16356 22245 15356 11356 14356
40560 43560 46560 42560 45456 41560 54556
32210 45106 41101 44100 40100 43100 46100
""".split()


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


one_digit = [
    sum(1 << b for b in range(7) if (a - b) % 7 not in (3, 4))
    for a in range(7)
]
nonneighbors = [1]
for j in range(5):
    nonneighbors = [sum(suffix << (b * 7**j) for b in vertices(digit))
                    for digit in one_digit for suffix in nonneighbors]
universe = (1 << 7**5) - 1
adjacent = [universe ^ mask for mask in nonneighbors]
fixed_pool = universe
for word in rows:
    fixed_pool &= adjacent[int(word, 7)]

by_blockers = defaultdict(int)
for word in vertices(fixed_pool):
    blockers = tuple(i for i, s in enumerate(singletons)
                     if not (adjacent[int(s, 7)] >> word & 1))
    if len(blockers) <= 5:
        by_blockers[blockers] |= 1 << word


def odd_walk(pool):
    for root in vertices(pool):
        root_bit = 1 << root
        seen = [root_bit, 0]
        level = root_bit
        for depth in range(1, 8):
            next_level = 0
            for vertex in vertices(level):
                next_level |= adjacent[vertex]
            parity = depth % 2
            if parity and next_level & root_bit:
                return True
            level = next_level & pool & ~seen[parity]
            if not level:
                break
            seen[parity] |= level
    return False


def replacement(pool, candidates, singles_left):
    if singles_left == 0:
        return odd_walk(pool)
    for vertex in vertices(pool & candidates):
        candidates ^= 1 << vertex
        if replacement(pool & adjacent[vertex], candidates, singles_left - 1):
            return True
    return False


assert len(singletons) == 23 and len(rows) == 42
for x, y in product(range(7), repeat=2):
    assert bool(adjacent[x] >> y & 1) == ((x - y) % 7 in (3, 4))
checked = 0
for k in range(2, 6):
    for deleted in combinations(range(len(singletons)), k):
        pool = 0
        for count in range(k + 1):
            for subset in combinations(deleted, count):
                pool |= by_blockers.get(subset, 0)
        assert not replacement(pool, pool, k - 2)
        checked += 1
assert checked == 44528
print("44,528 deletion sets checked for the C7 complement.")
~~~

## Dead ends

- Claim 3 prevents obtaining equality with the Lovász bound by exhibiting a finite code of the target rate. It gives no strict asymptotic upper bound. The fractional Haemers bound is $2+1/k$ for $q=2k+1$, above Lovász theta. To see the field-independent obstruction directly, factor a rank-$R$ fitting matrix of block size $d$ so that the block in position $(i,j)$ is $U_i V_j$, with $U_i V_i=I_d$ and $U_i V_{i\pm1}=0$. Put $W_i=\operatorname{im}V_i$. Neighboring $W_i,W_{i+1}$ intersect trivially, and $W_{i-1},W_{i+1}$ both lie in $\ker U_i$, so $d-\dim(W_{i-1}\cap W_{i+1})\le R-2d$. For $d$-spaces the left-hand distance satisfies the triangle inequality, by intersecting the two subspaces inside the middle space. Apply it along the $k$ two-step moves from $0$ to $2k$, which are neighboring vertices in the cycle. This gives $d\le k(R-2d)$. The $2k+1$ translates of a maximum clique of $\overline C_q$ cover each vertex $k$ times and give a matching block representation: use one basis vector per clique, with the $k$ cliques containing $i$ as the columns of $V_i$ and their coordinate projections as $U_i$. The corresponding unrestricted index-coding rate is already given by Blasiak, Kleinberg and Lubetzky's Theorem 5.1.
- The local replacement rule for the earlier $\overline C_7$ template is exhausted in Claim 2 for up to five deleted singletons with the six rows fixed. Larger deletions, other templates, and replacement rules that change an existing row remain open. Bounded clique and local searches in the fifth and sixth powers found no improvement for $\overline C_7$. They give no global upper bound.
- The ten-row certificate starts from Zhu's six-dimensional code for $\overline C_9$. It leaves Tomar's question about a 33-word code in the fifth power open, and it does not determine the asymptotic decay of $\Theta(\overline C_q)-2$.

## References

- [Earlier repository attempt](2026-12-12-codex-new-r1-b.md), Claims 1–3. I reused its recursive substitution for a different odd-cycle complement and tested a larger local neighborhood on its 7-cycle-complement template.
- D. G. Zhu, [An improved lower bound on the Shannon capacities of complements of odd cycles](https://arxiv.org/abs/2402.10025), Proc. Amer. Math. Soc., vol. 153, pp. 1751–1759, 2025. See Propositions 2.2, 2.3 and 2.6 and the proof of Theorem 1.1 for the baseline.
- T. S. Tomar, [Euclidean prices for tensors and graphs, v4](https://hexagonmath.org/pdf/2612.00226v4), §§9 and 10.3. This preprint reports the same $65^{1/6}$ baseline for the 9-cycle complement and proves that a five-dimensional code beating it must depart from Zhu's orthant-type construction.
- A. Blasiak, R. Kleinberg and E. Lubetzky, [Index coding via linear programming](https://arxiv.org/abs/1004.1379), Theorem 5.1. T. Bohman and R. Holzman, [A nontrivial lower bound on the Shannon capacities of the complements of odd cycles](https://holzman.technion.ac.il/files/2012/09/completr.pdf), Theorem 1.

I checked the above sources and searched for “Shannon capacity complement 9-cycle 65 improved lower bound,” “Shannon capacities complements of odd cycles recursive lower bound,” and “fractional Haemers complements of odd cycles.” I found the 65-word bound and the fifth-power question, but no stronger bound for the 9-cycle complement in those sources. The comparison is limited to the sources checked.
