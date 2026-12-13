---
problem: burst-deletion-code-redundancy
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

Ye and Ge already answer the fixed-$b$ question affirmatively in their
October 2026 preprint. I get a uniform bound for **growing** bursts.
In binary, one code correcting every length through $b$ needs at most
$\log n+b+O(\log(b+1))$ bits of redundancy. For $n\ge 4b$ this is within $O(\log(b+1))$ bits
of the packing bound. All logarithms are base two.

## Approach

Follow the sparse-marker strategy of Ye and Ge, Section VI, but give
every nonperiodic window a nearby marker by a local graph coloring.
The distance guarantee is polynomial in $b$ for binary words. The
marker positions can themselves be protected cheaply by taking moments
of the **gaps** between markers.

The main saving is in the payload. Even with known marker positions,
a candidate pair can differ on several segments, any of which may be
arbitrarily long. Use one global set of $b$ column sums. After fixing
these, the first and last mismatches, the shift and its direction
determine the entire competing word. Periodicity restricts both
mismatches to small sets. Two overlapping partitions of the segments
now need only small additional checks.

## Claims

1. **[proved]** For $q\ge2$ and $1\le b\le n$, put $d=\lceil\log q\rceil$.
   There is a syndrome with at most
   $$n q^b (2bd)^{O(1)}$$
   values distinguishing all distinct $q$-ary words with a common
   output after one burst of at most $b$ deletions. The exponent is
   absolute. The syndrome and a decoder given the syndrome are
   computable in time polynomial in $n,d$. Every syndrome class also
   corrects a burst of at most $b$ insertions.
2. **[proved]** For every fixed alphabet, both exact and variable-length
   burst deletion redundancies in bits are
   $$b\log q+\log n+O_q(\log(b+1))$$
   uniformly for $1\le b\le n$. In particular, with $b$ asymptotic
   to $c\log n$ for $c>0$, the binary redundancy divided by $\log n$
   tends to $1+c$.

## Details

### 1. Local selection of markers

Fix all primes by taking the smallest prime in each stated range,
independently of the input word and its length. Encode letters
as $d$-bit binary integers from 0 through $q-1$.
Use positions $0,\ldots,n-1$ and half-open intervals. A window starts
at $i$ if all $L=4b+1$ letters beginning there exist. Call the start
active if the window has no period in $[1,2b]$. Here a period $a$
means equality of letters $a$ apart wherever both lie in the window.
Join active starts at distance at most $2b$. Adjacent windows are
different, since otherwise the distance would be a period.

Use the following elementary form of Linial's color reduction, also
used below. Given distinct binary labels on adjacent vertices, of
common length $m$, and maximum degree at most $D$, take a prime
$P$ between $2Dm+2$ and $4Dm+4$ (Bertrand). Regard each label as
the coefficient list of a polynomial over $\mathbb F_P$. At each
vertex choose the least $t\in[0,P)$ where its polynomial differs
from every neighbor's. At most $D(m-1)$ points are forbidden by
the root bound. The pair consisting of $t$ and the value there is
a proper color, computed using just neighbor labels. Order pairs
lexicographically.

Use the $Ld$-bit window labels and $D=4b$. Mark just the active
starts whose color is smaller than all their neighbors' colors.
Write $M(x)$ for the set of marks. Then

- Marks are more than $2b$ apart.
- Membership at $i$ uses only the letters within distance $8b$ of
  $i$, with a special symbol outside the word. Indeed two graph
  steps cost at most $4b$, and the window adds $4b$ on the right.
  The rule does not use the absolute position.
- Every active start lies within $H=2bP^2$ of a mark. Follow strictly
  decreasing colors for fewer than $P^2$ steps.

The last property controls mismatches directly. Suppose $x,z$ have
identical marks and first differ at $\ell$. If $\ell\ge4b$, the two
windows ending there cannot both have short periods $a,c\le2b$.
Indeed
$$x_\ell=x_{\ell-a}=z_{\ell-a}=z_{\ell-a-c}
=x_{\ell-a-c}=x_{\ell-c}=z_{\ell-c}=z_\ell.$$
Thus $\ell$ is within $H+4b$ of a mark or a word end. Reversing the
period argument with windows starting at the last mismatch $u$ gives
the same conclusion for $u$. This uses the original forward marker
rule for both windows.

### 1 continued. Recovering the marks

Let $w=|M(x)|$, $V(x)=\sum_{i\in M(x)}i$, and write the ordered
marks as $a_1<\cdots<a_w$, with $a_0=-1$. Put $g_j=a_j-a_{j-1}$.
For a prime $F$ between $4000b$ and $8000b$ store
$$w\bmod 41,\qquad V(x)\bmod (1000n+1),\qquad
\left(\sum_{j=1}^w j^k g_j\bmod F\right)_{0\le k<512}.$$
The constants here are deliberately loose. The argument adapts
Ye and Ge's two cases in Proposition VI.1. Differencing the ordered
positions keeps the number of nonzero changes bounded even when
the number of shifted marks grows with $b$.

Suppose $y$ is obtained by deleting $s\in[1,b]$ letters at $p$
from $x$. Compute $M(y)$ with the same parameters, even if $|y|<b$
(in which case it is empty). The marks before $p-8b$ are unchanged. Those from
$p+s+8b$ onward correspond exactly to the marks of $y$ from
$p+8b$ onward, shifted back by $s$ in $y$. Use intersection with
the word domain for all intervals. The remaining local intervals
$[p-8b,p+s+8b)$ and $[p-8b,p+8b)$ each contain at most ten marks.
Thus $\Delta=w-|M(y)|$ lies in $[-10,10]$ and
$$V(x)-V(y)=p\Delta+s\,|M(y)\cap[p,\infty)|+e_p,
\qquad |e_p|\le200b.$$
Indeed the local offsets from $p$ cost at most $10(9b)+10(8b)$,
and including local marks of $y$ in the shift term costs at most $10b$.

Suppose $z$ has the same checks and gives the same $y$ by deletion
at $r\ge p$, exchanging words if needed. Its $\Delta$ is the same
by the count check. Write $A=r-p$, $S=|M(y)\cap[p,r)|$. Subtraction
gives $V(z)-V(x)=A\Delta-sS+e_r-e_p$. Since
$S\le A/(2b)+1$, its absolute value is less than $1000n+1$.
It vanishes by the check. In particular
$$|A\Delta-sS|\le400b.$$

Write $h_j=a_j(x)-a_j(z)$, including $h_0=0$. We bound the support
of the gap differences $h_j-h_{j-1}$.

- If $\Delta\ne0$, then $A\le A/2+401b$, hence $A\le802b$.
  All marks outside $[p-8b,r+s+8b)$ coincide, including their
  ranks since the totals agree. This interval has length at most
  $819b$ and contains at most 411 marks of each word. Hence the
  gap differences lie in at most 412 consecutive ranks and have
  magnitude at most $1638b$.
- If $\Delta=0$, then $S\le400b$. Match each word's marks by rank
  to those of $y$. In the comparison of $x$ with $y$, displacements
  are zero on the prefix and $s$ on the suffix. The at most ten
  local ranks have displacement of magnitude at most $17b$ since
  the two local counts agree. The same holds for $z$ at $r$.
  Each displacement list therefore changes at most eleven times,
  counting from an initial zero. The gap differences have at most
  22 nonzero entries of magnitude at most $68b$. Moreover $h_j$
  vanishes unless the corresponding mark of $y$ is in
  $[p-8b,r+8b)$, which contains at most $S+20$ marks. Thus the
  gap differences are supported within $400b+21$ consecutive ranks.

In either case the nonzero entries have distinct rank residues
modulo $F$ and remain nonzero in the field. If there are $t>0$
such entries, the first $t$ moment equations form an invertible
Vandermonde system forcing them all to vanish. This contradiction
proves $M(x)=M(z)$.

### 1 continued. Paying for the deleted symbols once

Store the $b$ sums
$$C_j(x)=\sum_{i\equiv j\bmod b} x_i\bmod q,\qquad 0\le j<b.$$
View letters as residues modulo $q$. With these checks, the received
word and a proposed deletion site, the deleted block is unique if it
exists, since it uses each residue at most once.

More generally, suppose $x,z$ as above differ first and last at
$\ell,u$. Then $[\ell,u]\subseteq[p,r+s)$, and
$$z_i=x_{i+s}\qquad(\ell\le i\le u-s)$$
because $p\le i<r$ there. This also works with overlapping deletion
sites and the range can be empty. Given $x,\ell,u,s$, this direction
of shift leaves at most the last $s$ positions of $[\ell,u]$ free in
$z$. The reverse direction leaves at most the first $s$ positions free.
Equality of column sums fixes these positions even when the mismatch
interval is shorter than $s$.

Cut immediately before each common mark and at $0,n$, ignoring
duplicate cuts. Call the nonempty pieces segments. The interval
$[p,r+s)$ meets at most 16 consecutive segments. Indeed for
$p+8b\le i<r-8b$, the mark indicators at $i+s$ in $x$ and $i$
in $z$ both equal the indicator at $i$ in $y$. A common mark there
would force two marks in $x$ at distance $s$, violating spacing. Thus marks in $[p,r+s)$ are confined to
$[p,p+8b)$ and $[r-8b,r+s)$, with at most five in each by spacing.
This works also when these intervals overlap.

Index the segments from zero. Make two partitions into blocks of
32 segments, truncating at the ends. Start blocks at indices
congruent to 0 in the first partition and 16 in the second, modulo 32,
including an initial partial block as needed. Any 16 consecutive
segments or fewer lie in one block of at least one partition,
since internal boundaries of the two partitions are 16 apart.
In that partition $x,z$ agree outside a single block.

Here is a color for each block. Fix its segment lengths. Let $E$ be
the set of its coordinates within $H+4b+1$ of any of its segment
boundaries, including the two outer boundaries. Its size is at most
$J=33(2H+8b+3)$. If a block contains the whole mismatch interval,
then $\ell,u$ belong to $E$ by the window argument, since a mark
outside the block is no closer than the intervening boundary.

On all strings of this block length put an edge between distinct
strings if they have equal column sums (using block-relative indices),
their first and last mismatches belong to $E$, and they obey the
displayed shift relation in either direction for some $1\le s\le b$.
This symmetric graph has degree at most $2bJ^2$. Indeed, enumerate
$\ell,u,s$ and the direction. The column-sum argument supplies at
most one neighbor per choice, rejecting inconsistent choices.
No restriction on the size of the alphabet is needed for this count.
For the block containing all differences, equality of the global
column sums implies equality of the block sums by cancellation
and cyclic relabeling.

Color this graph by the same polynomial construction as before,
using just the letters at $E$ in order as initial labels, padded
to $Jd$ bits. Adjacent labels differ at the first mismatch.
Use common parameters $m=Jd,D=2bJ^2$ and write $P'$ for the prime.
Encode a color pair as a single integer in $[0,(P')^2)$.
For each partition store **one** sum of all its block colors modulo
$(P')^2$. In the partition containing all differences in a single
block, the other summands cancel and that block must have equal
colors, impossible for adjacent strings. This proves correction.

In total the number of syndromes is at most
$$41(1000n+1)F^{512} q^b (P')^4.$$
Since $1000n+1\le1001n$, this is $nq^b$ times at most a polynomial in $bd$.
Primes can be found by trial division in polynomial time here. Color evaluation needs only the indicated
neighbor enumeration. For decoding a deletion, enumerate its possible
sites, fill by column sums and check the whole syndrome. For insertions
enumerate removal of the excess block. If two different words resulted
from removing length-$s$ intervals of one longer word, removing the
union gives a common output by deleting a consecutive block of length
between 1 and $s$ from each, including when the intervals overlap.
This proves uniqueness. The largest syndrome class gives the size
bound by averaging. I do not give a polynomial-time encoder into
a largest class.

### 2. Matching coefficients

For completeness, the fractional covering argument of Schoeny et al.,
Theorem 4 in binary, gives a uniform converse. For a word $v$ of
length $m\ge b$, its exact-$b$ ball size is
$$D(v)=1+\#\{0\le i<m-b:v_i\ne v_{i+b}\}.$$
Consecutive outputs change precisely at these inequalities. If two
deletion sites give the same output then every intermediate comparison
is an equality, so no output is counted twice. Deleting $b$ letters
removes one letter from each column modulo $b$. The total number of
changes along columns cannot increase by the triangle inequality
for the discrete metric.

Thus when $n\ge2b$, each codeword's outputs $y$ have total weight
at least one under weights $1/D(y)$. For uniform $y$ the first $b$
letters and subsequent differences modulo $q$ along columns form
independent uniform symbols by bijectivity. With $N=n-2b$ and
$\rho=1-1/q$, disjointness gives
$$|C|\le q^{n-b}\int_0^1 (1-\rho+\rho t)^N\,dt
=q^{n-b}\frac{1-q^{-(N+1)}}{\rho(N+1)}.$$
Here the integral averages the reciprocal of one plus the number
of nonzero differences. For $n\ge4b$ the redundancy is at least
$b\log q+\log n-2$. For $n<4b$ even one fixed deletion site forces
$b\log q$ bits, losing at most $\log(4b)$ from the displayed main
terms. Combining with Claim 1 proves Claim 2. For the original
fixed-$b$ formulation, any $n<b$ can also be covered by a singleton.

## Verification

The following standalone Python 3 check enumerates all binary words
of length 10 with $b=4$ and ternary words of length 7 with $b=3$.
It groups deletion records by output and column sums, checks the
trimmed shift relation for every ordered-by-site pair of distinct
originals in each group, and tests uniqueness given the mismatch
endpoints, length and direction. It also checks the ball-size
formula. This tests the local reconstruction step independently of
the marker argument. It cannot verify the asymptotic bound.

```python
from collections import defaultdict
from itertools import product, combinations

for q, n, b in [(2, 10, 4), (3, 7, 3)]:
    groups = defaultdict(list)
    for x in product(range(q), repeat=n):
        sums = tuple(sum(x[j::b]) % q for j in range(b))
        for s in range(1, b + 1):
            ball = set()
            for p in range(n - s + 1):
                y = x[:p] + x[p+s:]
                groups[y, sums].append((p, x))
                ball.add(y)
            assert len(ball) == 1 + sum(a != c for a, c in zip(x, x[s:]))
    seen = {}
    for (y, sums), records in groups.items():
        s = n - len(y)
        for (p, x), (r, z) in combinations(sorted(records), 2):
            if x == z:
                continue
            diff = [i for i in range(n) if x[i] != z[i]]
            l, u = diff[0], diff[-1]
            assert p <= l <= u < r + s
            assert all(z[i] == x[i+s] for i in range(l, u-s+1))
            for a, c, sign in [(x, z, 1), (z, x, -1)]:
                assert seen.setdefault((a, l, u, s, sign), c) == c
    print(q, n, b, len(seen))
```

The run printed `2 10 4 25920` and `3 7 3 33696`. There was no prior
attempt in this directory. The problem has `lean_status: pending`
and no paired statement to check. This is an unrefereed proof on
paper, with no formal verification.

## Dead ends

Storing a literal description of every segment, as in the fixed
parameter construction, costs too much when $b$ grows. Even replacing
this with a separate local deletion syndrome for each of two overlapping
partitions can charge $b\log q$ twice. Simply dropping one partition
leaves the case of a mismatch straddling a boundary. The global sums
can be reused in whichever partition contains the discrepancy, because
the candidate pair agrees on all its other blocks.

The proof leaves an $O(\log b)$ gap in binary for $n\ge4b$.
In particular it does not settle a uniform $b+\log n+O(1)$ bound
or determine the limiting additive constant for any fixed $b\ge3$.

## References

- Z. Ye and G. Ge, [Substring Edit Correcting Codes and Optimal Single Burst-Deletion Correcting Codes](https://arxiv.org/pdf/2610.05696v1), October 2026 preprint, Section VI, especially (58), Proposition VI.1, Lemma VI.6, Theorem VI.1 and Corollary VI.1. The corollary settles the original fixed-parameter question. Their stronger edit model allows unequal replacement lengths. The redundancy estimate preceding Example VI.4 includes $4B_*U_*\log q$ with $B_*=b(q^{\operatorname{lcm}(1,\ldots,b)}(q-1)-1)+\operatorname{lcm}(1,\ldots,b)+1$. The improvement here concerns the dependence on $b$ for pure bursts.
- C. Schoeny, A. Wachter-Zeh, R. Gabrys and E. Yaakobi, [Codes Correcting a Burst of Deletions or Insertions](https://arxiv.org/pdf/1602.06820), Theorem 4 and Appendix A. The counting argument above is included to avoid any divisibility convention and to show uniformity.
- N. Linial, [Locality in Distributed Graph Algorithms](https://doi.org/10.1137/0221015), 1992, for the local coloring method. Both applications of polynomial color reduction are proved here.
- Novelty check on 2026-12-12 included searches for “burst deletion growing length b redundancy”, “burst deletion log n + b”, “variable length burst deletion optimal redundancy 2026” and “Ye Ge unequal length edits”, and comparison with the above primary sources. I found no uniform $b+\log n+O(\log b)$ binary bound there. I make no claim of priority.
