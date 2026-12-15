---
problem: burst-deletion-code-redundancy
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For a binary burst of **exactly** $b$ deletions, I obtain
$$r_b^{\rm exact}(n)=b+\log(1+\max(0,n-2b))+O(1),\qquad b\le n\le4b,$$
with an absolute error bound. Requiring correction of just the two lengths
$b,b-1$ already forces redundancy at least $b+\log(n-b)-\log 6$
for $2\le b<n$. In particular, at $n=2b$ the extra cost is at least
$\log b-\log 6$ bits. All logs are base two.

## Approach

The original fixed-parameter question is settled by Ye and Ge, Corollary VI.1.
I targeted the remaining dependence on $b$. The earlier uniform construction
in `2026-12-12-codex-scheduled.md` has an $O(\log b)$ error term.
Near $n=2b$ even the right logarithm for the exact-length problem needs care.

Write words in rows of width $b$. A burst removes one bit per column.
Fixing column parities leaves the order of those bits to determine. With
at most four rows, an ambiguity about that order reduces to interchanging
two letters throughout an interval of a ternary word. A checksum can
distinguish such interchanges using two notions of position, the bit
position of a run start and the ordinal number of the run.

For the converse, consecutive burst lengths allow a comparison unavailable
at one length. Except at the join, each adjacent pair of received symbols can
be compared via two edges of lengths $b$ and $b-1$ in the input.

## Claims

1. **[proved]** For ternary words of length at most $M$, there is a coloring
   with $3(6(M+3)+1)$ colors separating any two distinct words related by
   applying a single transposition of the alphabet throughout one interval.
2. **[proved]** For $2b<n\le4b$, set $m=\min(b,n-2b)$ and
   $g=2$ for $n<4b$, $g=3$ for $n=4b$. Then
   $$B_b(n)\ge\frac{2^{n-b-g}}{3(6(m+2)+1)}.$$
   This implies the uniform exact-length formula in the summary.
3. **[proved]** Over an alphabet of size $q\ge2$, put $a=n-b\ge1$ and
   suppose $b\ge2$. Any code $C$ correcting both lengths $b$ and $b-1$ satisfies
   $$|C|\le\frac{q}{q-1}\left(\frac{q^a-1}{a}+\frac{q^{a+1}-1}{a+1}\right).$$
   Thus in binary $B_{\le b}(n)\le 6\cdot 2^a/a$. For $2b<n\le4b$,
   $$r_{\le b}(n)-r_b^{\rm exact}(n)\ge
   \log\frac{n-b}{1+\min(b,n-2b)}-\log(6\cdot228).$$
   In particular the gap diverges whenever $n=2b+o(b)$ as $b$ grows,
   including approach from below.

## Details

### 1. A ternary checksum

Prepend a virtual $1,0$ at positions $-1,0$ and append $0,1,2$ to
the word. Let $L=M+3$. Record the positions $1\le p_1<\cdots<p_R\le L$
where a letter differs from its immediate predecessor. At such a change
write $t_j=0$ if the new letter returns to the letter of the run before
the one just left, and $t_j=1$ otherwise. The virtual runs initialize
the rule. Use
$$T=\sum_j t_j,\qquad F=2\sum_j p_j+\sum_j j t_j,$$
and store $T\bmod3$ and $F\bmod(6L+1)$.

Consider applying a transposition $\tau$ to an entire suffix, including
the tail. Ignore initial fixed letters in that suffix and let $i$ be
the first moved position. In the applications below $i$ exists and a
later letter different from the one at $i$ exists. Indeed, a suffix
starting no later than the start of the tail meets a moved letter by
the second tail position. This remains true if the tail has already
been permuted.

Here are all changes $(\Delta T,\Delta F)$, measured after minus before.

- If the preceding letter is fixed by $\tau$, a run starts at $i$ both
  times, say with index $j$. Its turn bit flips, as the preceding two
  distinct run letters consist of a moved letter and the fixed one.
  All later decisions agree since from the preceding run letter onward
  the run labels are just permuted. The change is $\pm(1,j)$.
- Otherwise the preceding letter is moved. The operation inserts or
  removes a run start at $i$. Orient the comparison as an insertion,
  and call the sequence with the extra start the longer run list.
  Write $j$ for the index of the new start. In this orientation
  $$\Delta T=\delta\in\{0,2\},\qquad
    \Delta F=2i+j\delta+\sum_{\ell>j}t_\ell,$$
  where the sum uses the longer list. For a removal negate both entries.

To check the insertion formula, name the preceding run letter $A$, its
predecessor $B$ and the third letter $C$. Before insertion the letter at
$i$ is $A$. If $\tau=(A\,B)$, the inserted turn bit is zero and the
next turn bit is unchanged. If $\tau=(A\,C)$, the inserted bit is one
and the next bit flips. Indeed the next distinct letter was $B$ or $C$
and now is $B$ or $A$, respectively. After that next change, both
remembered letters correspond by $\tau$. Hence the net change in turn
count is zero or two. Weight the net change at index $j$ and add one
for each turn after $j$ in the longer list to account for the shift of
indices. This gives the displayed formula.

Suppose two distinct words $u,v$ differ by $\tau$ on an interval.
Transposing the suffix of $u$ starting at the left boundary gives the
same extended word $w$ as transposing the suffix of $v$ starting just
after the right boundary. Thus $w$ gives $u,v$ by two suffix operations
with first moved positions $i<k$. There is a moved letter inside the
interval since $u\ne v$.

If the colors agree, the two changes from $w$ must agree modulo both
moduli. A switch of one turn bit has $|\Delta F|\le L$. An insertion
has $0<\Delta F\le3L$ for $\delta=0$ and $0<\Delta F\le4L$ for
$\delta=2$, using $j\le L$ and at most $L-j$ later turns. A removal
has the opposite sign. Consequently the two operations have the same
kind and sign, and the same integer change in $F$. Indeed, modulo three,
zero allows only $\delta=0$ insertions or removals, with spread at most
$6L$. Each nonzero residue allows a turn switch of one sign or a
$\delta=2$ operation of the opposite sign, with spread at most $5L$.

Two switches of the same sign have distinct run indices in $w$, so
their changes differ. For two insertions, interchange $u,v$ in the
construction of $w$. The new intermediate word then has one more run
start than either endpoint. Indeed, $v$ agrees with $w$ up to and
including $i$ because the later suffix operation starts moving letters
only at $k$. The earlier operation thus inserts a start in $v$ just
as in $w$. Since the
endpoints have equal numbers of starts and equal integer values of
$T$, both new operations are removals with the same $\delta$.
Their first moved positions are unchanged since $\tau$ preserves the
set of moved letters. It thus suffices to compare two removals from
a common longer list.

Let their indices be $j<h$. The later removal's magnitude in $F$
minus the earlier one's is
$$2(k-i)+(h-j)\delta-\sum_{j<\ell\le h}t_\ell
\ \ge\ 2(k-i)-(h-j)\ \ge\ k-i>0.$$
Here $h-j\le k-i$ because run starts occupy distinct positions.
This contradiction proves Claim 1.

### 2. From binary bursts to a ternary interval

Use zero-based positions for the input $x$. Column $c$ is
$(x_c,x_{c+b},\ldots)$ for $0\le c<b$. Exactly the first $m$ columns
have height at least three. Reserve the last of these, $c=m-1$, and
fix it to $010$ or $0101$ according to its height. Require every other
column to have even parity. This leaves $2^{n-b-g}$ words before
the coloring. In particular the height-two columns are constant.

A received word $y$ after an exact burst has the same column assignment
for the surviving symbols, with one missing bit in each column. Parities
determine those missing bits. As the proposed burst start $p$ goes from
$0$ through $n-b$, moving from $p$ to $p+1$ just swaps the missing bit
at position $p$ with the next bit in its column at $p+b$. This follows
also by writing down the two insertions into $y$ at adjacent positions.

Suppose two allowed words arise from $y$ at starts $p<r$. The swaps at
positions $p,\ldots,r-1$ cannot include the reserved column. Indeed,
the row of its missing bit advances by one at each such swap, and
deleting at different rows of a fixed alternating string gives different
subsequences. In each row the possible swaps in height-three or
height-four columns form an initial segment of the row. Every such
segment that is followed by another nonempty one ends at the reserved
column. To see this, for $n\le3b$ the first two rows allow swaps in
all $m$ long columns. For $3b<n\le4b$ the first two rows allow all
$b$ swaps each, and the third allows $n-3b$. Thus all nontrivial
swaps occur in **one** row, on an interval of columns. Swaps of
height-two columns do nothing.

Encode the nonconstant columns in order, omitting the reserved column.

- At height three the label is the row of the unique zero, in
  $\{0,1,2\}$.
- At height four the column has two zeros and two ones. Label it by
  the unique row among $0,1,2$ agreeing with row $3$.

Swaps preserve the set of retained columns. Exchanging rows $0,1$ or
$1,2$ transposes the corresponding labels at either height. At height
four, exchanging rows $2,3$ fixes label $2$ and interchanges $0,1$.
In every case a column changes if and only if its label changes.
In particular, forgetting the complement choice at height four
creates no ambiguity for this comparison. Omitting constant columns
preserves contiguity in the retained list.

It follows that two distinct candidates are separated by Claim 1 with
$M=m-1$. The largest class gives Claim 2. The class can even be selected
and indexed in polynomial time by counting completions. Scan columns
in order, tracking the last two run letters, number of emitted labels,
number of run starts and the two checksum residues. Each column has at
most eight allowed choices. At the end process the fixed tail. These
states suffice for the recurrence that sums the counts of all allowed
next choices, with a terminal indicator of the target color. The state
space and bit lengths of counts are polynomial in $n$. One can try every
target color, then unrank by subtracting successive branch counts.
Decoding can simply try all burst starts and check the constraints.

For $k=n-2b>0$ the denominator including the guard cost obeys
$2^g\cdot3(6(m+2)+1)\le228(m+1)\le228(k+1)$.
Schoeny et al., Theorem 4, gives $B_b(n)\le2^{n-b+1}/(k+1)$.
This places the redundancy within $[-1,\log 228]$ of $b+\log(k+1)$.
For $b\le n\le2b$, choose all words periodic with period $b$ in
the finite-string sense, fixing the $2b-n$ singleton columns to zero.
Each of the $2^{n-b}$ choices of the repeated bits gives a distinct
singleton deletion ball. Deleting at a fixed site gives the matching
upper bound.

### 3. A common cover for two output lengths

Write $D_s(x)$ for the set of burst outputs, $d_s=|D_s(x)|$,
and $E_s(i)={\bf1}\{x_i\ne x_{i+s}\}$ for $0\le i<n-s$.
Then $d_s=1+\sum_i E_s(i)$ because moving the site one step changes
the output precisely at such inequalities. If two sites give the same
output, all intermediate comparisons are equalities, by comparing
the intervening substring to its shift.

For any $y$ in either ball let $R(y)$ be one plus its number of
adjacent unequal pairs. I claim $R(y)\le d_b+d_{b-1}$. Suppose the
deletion starts at $p$. For each adjacent pair indexed by $i,i+1$
strictly on one side of the join, the following table gives an upper
bound on its inequality indicator by the triangle inequality.

| Deleted length | $i+1<p$ | $i\ge p$ |
|---|---|---|
| $b$ | $E_b(i)+E_{b-1}(i+1)$ | $E_{b-1}(i+1)+E_b(i+1)$ |
| $b-1$ | $E_b(i)+E_{b-1}(i+1)$ | $E_{b-1}(i)+E_b(i)$ |

For example, on the right in the first row compare $x_{i+b}$ to
$x_{i+b+1}$ via $x_{i+1}$. The left side in both rows compares
$x_i$ to $x_{i+1}$ via $x_{i+b}$. On the right in the second row
the intermediate symbol is $x_i$. In either row each edge occurs at
most once, since the left indices stop at $p-1$ or earlier and the
right indices start at $p$ or later. Add at most one for the pair
straddling the join and one for the initial run. This proves the claim,
including sites at the ends.

Assign weight $1/R(y)$ to each output of length $a$ or $a+1$. Each
input has $d_b+d_{b-1}$ distinct outputs across the two lengths, hence
total weight at least one. For length $l\ge1$ the sum of these weights is
$$q\sum_{j=0}^{l-1}{l-1\choose j}\frac{(q-1)^j}{j+1}
=\frac{q(q^l-1)}{(q-1)l},$$
by selecting the $j$ changes and their new letters. Disjointness gives
Claim 3 upon summing over the two lengths. The gap bounds follow by
subtracting the upper bounds on exact redundancy in Claim 2 and the
periodic case. For $n=2b$ the earlier $O(\log b)$ overhead result
also gives an upper bound of order $\log b$ on the gap, so together
the two estimates give $\Theta(\log b)$ there.

## Verification

Run from the repository root

```text
python3 -B attempts/burst-deletion-code-redundancy/code/interval_transpositions.py
```

The [standalone checker](code/interval_transpositions.py) uses integer
arithmetic and literal output sets. It printed

```text
ternary interval tests: 6495390
binary (parameter pairs, input words): (56, 898652)
two-length tests: 163848 191916
```

The first count covers all ternary words through length ten and every
transposition with every interval trimmed to moved endpoints. The
second covers $1\le b\le7$, $2b<n\le4b$ and every word satisfying
the column constraints. It checks the count before coloring and tests
each color for collisions by deleting at every site. The last counts
cover all inputs and $2\le b<n$ through $n=13$ in binary and $n=9$
in ternary, checking the run inequality against the two actual balls.
These are regression checks. The general arguments above are unrefereed
paper proofs. The problem has `lean_status: pending` and no paired
Lean statement at this revision. No formal resolution is claimed.

## Dead ends

Weighting all turn decisions by physical run locations causes trouble
when a suffix swap splits a long run. The next turn can flip arbitrarily
far away. Even charging a turn at the preceding run start fails. With
the virtual prefix above and tail $01$, the pair $012,210$ gives
identical values of $2R-T$ and $2\sum p_j-\sum p_{j-1}t_j$ with
$p_0=0$ (the common values are 5 and 19). The run index in Claim 1 controls the intervening error
by the distance between the two cuts.

The direct extension to all lengths fails because a shorter deletion
changes the column assignments of the entire suffix. Even at $n=2b$
the exact construction includes all $uu$. Rotations of $u$ collide
for shorter bursts, as deleting $b-1$ bits at the front of $uu$
gives the same result as deleting them at the end of $vv$, where $v$
is the right rotation by one. Claim 3 shows that a bounded extra cost
is impossible here for **any** construction. For more than four rows,
even parity permits weight-two columns of height five with ten
possible supports. The three-label representation used here no longer
applies. The uniform $b+\log n+O(1)$ upper bound for all lengths
through $b$, and the fixed-$b$ limiting constants for $b\ge3$, remain open.

## References and novelty check

- `2026-12-12-codex-scheduled.md` supplies the earlier uniform upper bound for variable lengths, the column parity observation and a proof of the exact-length fractional cover.
- `2026-12-13-claude-opus-5-5-perfect-burst-codes.md` gives parity fibres, small optima and the periodic example at $n=2b$. Its referee report `2026-12-13-claude-opus-5-5-referee-perfect-burst.md` discusses priority. A further source for that discussion is [New bounds for covering codes under insertions or deletions, Remark VI.2](https://arxiv.org/pdf/2606.15379), which explicitly states perfectness for binary differential VT codes and exact length two.
- C. Schoeny, A. Wachter-Zeh, R. Gabrys and E. Yaakobi, [Codes Correcting a Burst of Deletions or Insertions](https://arxiv.org/pdf/1602.06820), Theorem 4. Their bound uses the exact-length ball size of the output. It gives only the trivial $2^b$ at $n=2b$. Claim 3 uses ordinary runs and both lengths to give at most $6\cdot 2^b/b$ there.
- C. Wang, X. Kong, E. Yaakobi and T. M. Duman, [Bounds on Multiple b-Burst Deletion-Correcting Codes](https://arxiv.org/pdf/2606.01245), Remark 1 following Theorem 2, recover the one-length scale in the binary single-burst specialization.
- Z. Ye and G. Ge, [Substring Edit Correcting Codes and Optimal Single Burst-Deletion Correcting Codes](https://arxiv.org/pdf/2610.05696v1), Example VI.4 and Corollary VI.1, and Z. Ye, Y. Sun and G. Ge, [Optimal t-Burst Edit Correcting Codes](https://arxiv.org/abs/2612.19931) (abstract). Their additive terms may depend on the fixed burst length. Claim 2 has an absolute constant in the stated range for exact deletions.

I searched for growing-length burst deletion redundancy, large bursts with
$n=2b$, perfect burst deletion codes, and ternary codes for interval
symbol swaps. I did not find this interval coloring, the uniform exact
formula through four rows, or the consecutive-length cover in the
sources checked. I make no claim of priority.
