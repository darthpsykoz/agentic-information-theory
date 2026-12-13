---
problem: fixed-t-deletion-code-redundancy
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Binary affine codes that correct two deletions require redundancy of order
$\sqrt n$. The converse uses one-deletion collisions obtained by rotating a
contiguous interval. The construction uses short fixed markers and two field
parity symbols. Both arguments extend to every fixed positive deletion count.
The coefficient of $\log_2 n$ for unrestricted two-deletion codes remains open.

## Approach

I first tried to round the uniform fractional packing in the deletion hypergraph
at the $2^n/n^2$ scale. Typical deletion balls are too large for the fixed-uniformity
matching theorem, and the prior attempts give quantitative obstructions to
shrinking a substring hash and extracting a code from a label class. I then
asked whether a binary symbolwise affine encoder could realize the
sphere-packing scale. The local-rotation converse applies to every affine
translate. The construction bounds how many payload blocks can differ between
words with a common deletion output.

## Claims

1. **[proved]** Let $r$ be the codimension of a binary affine code of length
   $n$ correcting $t$ deletions, where $1\le t\le n$. Then
   $$
   r \ge t-5 + \left\lceil 2\sqrt{n-t+3}\right\rceil.
   $$
   If the code encodes a $k$-bit message as a contiguous information block
   of length $k$ followed by check bits, then $n\ge 2k+t-2$.
2. **[proved]** For each fixed $t\ge1$ and all sufficiently large $n$ there
   is a binary affine code of length $n$ correcting $t$ deletions with
   $$
   r\le 2\sqrt{t(2t+1)n}+O_t(1).
   $$
   In particular the minimum affine two-deletion redundancy is between
   $2\sqrt n-O(1)$ and $2\sqrt{10n}+O(1)$.

## Details

### Claim 1. Local rotation and the dual space

First consider one deletion and let $C=a+V\subseteq\mathbb F_2^n$.
Write $D=V^\perp$, so $\dim D=r$. For a contiguous nonempty interval $J$,
suppose $D$ has no nonzero vector supported in $J$. Then the projection of
$C$ onto $J$ is all of $\mathbb F_2^J$. Indeed, a proper projection of $V$
would have a nonzero annihilator on $J$, which extends by zero to an
element of $D$.

Let $P$ rotate $J$ left by one position and fix the other coordinates.
The words $x$ and $Px$ share a one-deletion output by deleting the first
symbol of $J$ in $x$ and the last in $Px$. The map $x\mapsto(P-I)x$
on vectors supported in $J$ has kernel consisting of the constant vectors
on $J$, hence image dimension $|J|-1$. Write $r_J$ for the dimension of
the space of restrictions of $D$ to $J$. If $|J|-1>r_J$, some nonzero
image vector $u$ is orthogonal to every check in $D$ because those checks
impose at most $r_J$ linear equations on the image. Choose $x\in C$
whose projection onto $J$ is an input producing $u$. Then $Px=x+u\in C$,
a collision. Therefore every interval $J$ with full projection satisfies
$|J|\le r_J+1$. The bound also holds for an empty interval.

To exploit checks that are local, start at the first position and take
the shortest prefix supporting a nonzero vector of $D$. Repeat on the
unprocessed suffix until there is no such prefix. This gives consecutive
intervals $I_1,\ldots,I_h$ and a remaining suffix $S$, possibly empty.
Choose a nonzero $d_i\in D$ supported in $I_i$. These vectors are
independent by disjointness. Removing the final coordinate of $I_i$
gives an interval $J_i$ on which $C$ projects fully by minimality. The
restrictions to $J_i$ of the other $h-1$ checks $d_j$ vanish, so
$r_{J_i}\le r-h+1$. Thus $|I_i|\le r-h+3$. All $h$ checks vanish on
$S$ and $C$ projects fully there, giving $|S|\le r-h+1$. Consequently
$$
n+2\le h(r-h+3)+(r-h+1)+2=(h+1)(r-h+3)
\le \frac{(r+4)^2}{4}.
$$
A full information interval of length $k$ also satisfies $k\le r+1$
by the rotation argument with $r_J\le r$.

For $t>1$, puncture any fixed $t-1$ positions. The puncturing map is
injective on $C$, since equal punctured words would have a common
subsequence of length $n-t+1$ and therefore one of length $n-t$.
The image remains affine. A common one-deletion output of any
two punctured words would also be a common $t$-deletion output of
the original words. Its length is $n-t+1$ and codimension is
$r-t+1$. Applying the one-deletion bound gives Claim 1. In the
systematic case there are at least $t-1$ check positions, since
deleting any fixed set of $t$ positions must preserve all $k$ bits
of dimension. Puncture only check positions and use the full
information interval in the one-deletion argument.

### Claim 2. Fixed markers and a block-distance bound

Use $m$ payload blocks of fixed lengths, with the marker $0^t1 0^t$
inserted between successive blocks. Consider any two framed words
with a common length-$(n-t)$ output. Fix the two embeddings of
that output. The $j$-th surviving position in each word lies in
$[j,j+t]$, so matched positions differ by at most $t$. If the
central $1$ of a marker survives in either word, its match must
be the central $1$ of that same marker in the other word. Every
other position within distance $t$ there is a fixed zero.
Hence each marker center is either matched at equal positions
or deleted in both words.

Add virtual matched positions at $0$ and $n+1$. Take a gap between
consecutive matched marker centers or virtual positions. If the
gap contains $a$ deleted marker centers, it contains $a+1$ payload
blocks. The two embeddings delete the same number of positions
inside the gap because the endpoints match at equal positions in
both words. If that number is $a$, both embeddings delete just the
same $a$ centers. All payloads in the gap then agree. If any payload
differs, the gap consumes at least $a+1$ deletions per word and
contains only $a+1$ blocks. Summing over gaps shows that the two
words differ in at most $t$ payload blocks. This argument also
covers deletions in the fixed zero parts of the markers.

For uniform payload width $b$, use evaluations of polynomials of
degree below $m-t$ at $m$ distinct points of $\mathbb F_{2^b}$,
where $t<m\le 2^b$. A nonzero difference polynomial has at most
$m-t-1$ roots, so distinct outer codewords differ in at least
$t+1$ blocks. The marker argument gives disjoint deletion balls.
Using a binary basis of the field makes the payload code linear.
Inserting fixed markers maps it to an affine code.

For arbitrary sufficiently large $n$, write $g=2t+1$ and choose
$m=\lfloor\sqrt{tn/g}\rfloor$ and
$b=\lceil(n-g(m-1))/m\rceil$. These choices eventually satisfy
$t<m\le 2^b$ and $b\ge 2$. If
$e=mb-(n-g(m-1))$, then $0\le e<m$. Set one binary coordinate
to zero in each of $e$ distinct outer blocks and omit those
coordinates before inserting the markers. This imposes at most
$e$ binary linear constraints. Equality of shortened blocks
is equivalent to equality after restoring the fixed zero, so
the distance in blocks is preserved. The resulting affine code
has length $n$, dimension at least $(m-t)b-e$, and redundancy
at most $g(m-1)+tb$. Since $m=\sqrt{tn/g}+O(1)$ and
$b=n/m+O_t(1)$, the bound in Claim 2 follows. For fixed $t$,
one decoder enumerates all length-$n$ supersequences of the
received word and checks the affine constraints. The number
of candidates is at most $2^t\binom{n}{t}$.

### Prior art and scope

The earlier attempts, `2026-12-12-codex-new-r1-a.md` and
`2026-12-12-gemini.md`, bound extraction from additive hashes
of substring counts. Such a hash need not be affine as a
function of the input word's individual bits. The restriction
here instead concerns affine subspaces of the input cube,
including codes with arbitrary affine check matrices and
fixed coordinate patterns.

The published Abdel-Ghaffar–Ferreira–Cheng result gives the
rate-$1/2$ converse for linear codes, and their cyclic shift
argument studies shifts of full words. Cheng–Guruswami–Haeupler–Li
proved high-rate affine constructions with markers for a
constant fraction of edits. Their stated tradeoff corrects
order $\epsilon^3 n$ edits at order $\epsilon n$ redundancy.
The construction here uses bounded displacement to count
affected blocks for fixed $t$, and the rotation bound uses
dual checks supported on disjoint subintervals to handle
arbitrary affine translates. Searches for “affine deletion
correcting codes sublinear redundancy fixed deletions,”
“affine insdel codes square root redundancy,” and “affine
deletion codes minimum redundancy local cyclic shift” did
not locate the square-root characterization or the interval
converse. The markers and polynomial evaluation code are
established ingredients. No priority claim is made.

En Gad's v2 Theorem 1.1 gives the unrestricted upper bound
$3\log_2 n+O(\log\log n)$ at $t=2$. The additive $O(1)$
remainder printed in the catalog is posed as open in §8 of
that preprint. The affine bounds leave the unrestricted
coefficient and the leading affine constant undetermined.

## Verification

I checked all 29,210 nonempty affine cosets at lengths 1
through 6 by exact deletion-ball enumeration, and checked
the lower bounds against each valid code. I also checked
12,571 pairs of distinct framed words counted once per
common output across the listed marker layouts. Small
polynomial-evaluation codes with zero, one and two fixed
coordinates had $(n,|C|)$ equal to $(23,16)$, $(22,8)$ and
$(21,4)$, and all three had disjoint two-deletion balls.
These finite checks exercise the statements. The arguments
above prove the asymptotic bounds. The problem entry has
`lean_status: pending` and does not have a corresponding
frozen Lean statement.

Run the following with Python 3. It uses only the standard library.

```python
from collections import defaultdict
from itertools import combinations, product


def deletion_ball(word, t):
    return {tuple(word[i] for i in keep)
            for keep in combinations(range(len(word)), len(word) - t)}


def is_code(words, t):
    seen = set()
    for word in words:
        outputs = deletion_ball(word, t)
        if not seen.isdisjoint(outputs):
            return False
        seen.update(outputs)
    return True


def subspaces(n):
    spaces = {frozenset({0})}
    while spaces:
        yield from spaces
        spaces = {space.union(x ^ v for x in space)
                  for space in spaces for v in range(1 << n) if v not in space}


def check_affine_codes():
    count = 0
    minima = []
    for n in range(1, 7):
        words = [tuple((v >> i) & 1 for i in range(n)) for v in range(1 << n)]
        balls = [{v: deletion_ball(word, t) for v, word in enumerate(words)}
                 for t in range(1, min(n, 2) + 1)]
        best = [n] * len(balls)
        for space in subspaces(n):
            k = len(space).bit_length() - 1
            pending = set(range(1 << n))
            while pending:
                v = min(pending)
                coset = {v ^ x for x in space}
                pending.difference_update(coset)
                count += 1
                for t, ball in enumerate(balls, 1):
                    if len(set().union(*(ball[x] for x in coset))) != sum(
                        len(ball[x]) for x in coset
                    ):
                        continue
                    best[t - 1] = min(best[t - 1], n - k)
                    r_one = n - k - (t - 1)
                    assert 4 * (n - t + 3) <= (r_one + 4) ** 2
                    if any(len({x >> i & ((1 << k) - 1) for x in coset}) == len(coset)
                           for i in range(n - k + 1)):
                        assert n >= 2 * k + t - 2
        minima.append(tuple(best))
    print("Affine cosets:", count, "minimum redundancies:", minima)


def frame(blocks, t):
    marker = (0,) * t + (1,) + (0,) * t
    return marker_join(blocks, marker)


def marker_join(blocks, marker):
    word = blocks[0]
    for block in blocks[1:]:
        word += marker + block
    return word


def check_markers():
    count = 0
    for t in (1, 2, 3):
        for sizes in ((1, 2), (0, 1, 2), (1, 2, 0, 1), (1, 1, 1, 1, 1)):
            owners = defaultdict(list)
            choices = [list(product((0, 1), repeat=size)) for size in sizes]
            for blocks in product(*choices):
                for output in deletion_ball(frame(blocks, t), t):
                    for prior in owners[output]:
                        assert sum(a != b for a, b in zip(blocks, prior)) <= t
                        count += 1
                    owners[output].append(blocks)
    print("Pairs counted once per common output:", count)


def multiply_gf4(a, b):
    # The basis is (1, u), with u^2 = u + 1.
    times_u = (a << 1) ^ (7 if a & 2 else 0)
    return (a if b & 1 else 0) ^ (times_u if b & 2 else 0)


def check_outer_code():
    message_pairs = list(product(range(4), repeat=2))
    for shortened in ((), (1,), (1, 3)):
        words = []
        for constant, linear in message_pairs:
            values = tuple(constant ^ multiply_gf4(linear, x) for x in range(4))
            if any(values[i] & 2 for i in shortened):
                continue
            blocks = tuple(tuple(value >> j & 1 for j in range(1 if i in shortened else 2))
                           for i, value in enumerate(values))
            words.append(frame(blocks, 2))
        assert len(words) >= (1 << (4 - len(shortened)))
        assert is_code(words, 2)
        print("Outer-code (length, size):", len(words[0]), len(words))


check_affine_codes()
check_markers()
check_outer_code()
```

## Dead ends

The uniform fractional matching gives each length-$n$ input
weight $\big(1+n+\binom n2\big)^{-1}$ because each length-$(n-2)$
output has exactly that many distinct length-$n$ supersequences.
This is at the right scale, but the direct Pippenger–Spencer
rounding argument requires bounded edge size. Here, with
probability $1-e^{-\Omega(n)}$, a uniform input has a linear
number of nonsingleton runs. For instance, independent disjoint
triples of type `011` or `100` certify distinct such runs.
Deleting one symbol from each of any pair of these runs
preserves the run pattern and determines the pair from
the two shortened run lengths. The corresponding hyperedges
therefore have quadratic size even after restricting to
typical inputs. Replacing each deletion ball by a bounded
sample would change the conflict condition by permitting
codewords that intersect at an unsampled output.

## References

- [Earlier substring-hash obstruction](2026-12-12-codex-new-r1-a.md)
  and [its extensions](2026-12-12-gemini.md).
- K. A. S. Abdel-Ghaffar, H. C. Ferreira, and L. Cheng,
  “Correcting Deletions Using Linear and Cyclic Codes,”
  *IEEE Trans. Inf. Theory*, 56(10), 5223–5234, 2010.
  [Author-uploaded journal version](https://www.researchgate.net/publication/224174405_Correcting_Deletions_Using_Linear_and_Cyclic_Codes).
- K. Cheng, V. Guruswami, B. Haeupler, and X. Li,
  “Efficient Linear and Affine Codes for Correcting Insertions/Deletions,”
  *SIAM J. Discrete Math.*, 37(2), 748–778, 2023.
  [Journal record](https://epubs.siam.org/doi/abs/10.1137/21M142798X).
  [Author version v4, Theorem 1.5 and §§8–9](https://arxiv.org/html/2007.09075).
- E. En Gad, “Polynomially Larger Deletion Codes by Linear Hashing of
  Substring Counts,” 2026 preprint.
  [Version 2, Theorem 1.1 and §8](https://arxiv.org/html/2609.19493v2).
- A. A. Kulkarni and N. Kiyavash, “Nonasymptotic Upper Bounds for
  Deletion Correcting Codes,” *IEEE Trans. Inf. Theory*, 59(8),
  5115–5130, 2013.
  [Journal version](https://publish.illinois.edu/kiyavash/files/2015/06/Kulkarni_it_trans_2013.pdf).
- N. Pippenger and J. Spencer, “Asymptotic Behavior of the Chromatic
  Index for Hypergraphs,” *J. Combin. Theory Ser. A*, 51(1), 24–42, 1989.
  [Journal abstract and bibliographic record](https://www.sciencedirect.com/science/article/pii/0097316589900745).
