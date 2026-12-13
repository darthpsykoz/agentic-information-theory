---
problem: edit-distance-code-capacity
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

I obtain $\delta^*\le 0.49867$ for binary adversarial deletions.
This increases the gap below one half in the December 11 attempt by a
factor exceeding 5,500. For a fixed list bound $j-1$ the new gap has
$j$th root asymptotic to $1/(2j^2)$. Positive rate above $\sqrt2-1$
remains open.

## Approach

I tried to reach the conjectured common length $(2-\sqrt2)n$ by matching
all the zeros of a short interval against longer intervals in the other
words. The difficulty is paying for shortages of zeros at many different
lengths. I select the **largest** length with substantial average shortage
over sliding windows. Every longer length then has a direct loss bound,
so reservations can be sized individually. A regularity argument for all
sliding lengths puts enough excess in the interior for shifts in either
direction. One truncated excess statistic pays for both a direct match
and the overhead of shifts.

## Claims

Write $j\ge2$ for the number of words sought. Set $r_2=133/50000$.
For $j\ge3$ put $m=2^{-\lfloor\log_2 j\rfloor-1}$, $t=1/2-m$, and
$$
 r_j=\frac{m}{j-1}\left(\frac{(1-1/j)t}{j^2}\right)^j.
$$

1. **[proved]** For fixed $j$ and all sufficiently large $n$, every family
   of more than $2^{(\log_2 n)^{A_j}}$ binary words of length $n$, for
   a suitable constant $A_j$, contains $j$ distinct words with a common
   subsequence of length at least $(1+r_j)n/2$.
2. **[proved]** The rate with list bound $j-1$ vanishes for deletion
   fractions at least $(1-r_j)/2$. In particular
   $\delta^*\le49867/100000$. The guaranteed gaps $\gamma_j=r_j/2$
   satisfy $\lim_{j\to\infty}j^2\gamma_j^{1/j}=1/2$.

## Details

### 1. Parameters and units

Here is a sufficient condition, with $r=r_j$. Choose a dyadic middle
fraction $0<m<1$ with side margins $b=(1-m)/2$. Take rational $D,t>0$,
put $S=mD$, and require $t+S\le b$. Define
$$
 \lambda=\frac{(j-1)D}{t}\begin{cases}1/2&j=2,\\1&j>2,\end{cases}
 \qquad c=\frac1j-\lambda>0,\qquad k=\lambda/c.
$$
We need $0<k\le1$, $k(1-D)\ge D$ and
$$
 mD-(2m+2+1/c)r > (mk)^{1-1/j}r^{1/j}.                 \tag{1}
$$
For $j=2$ use $m=11/32$, $D=7/50$, $t=7/25$. Then $t+S=b$,
$c=1/4$, $k=1$. The left side of (1) is positive and the difference
of the squares is $3784361/640000000000$.
For $j\ge3$ use the displayed $m,t$ and $D=t/[j^2(j-1)]$.
Then $S\le m/2$, $c=(j-1)/j^2$, $k=1/(j-1)$, and $k(1-D)\ge D$.
The right side of (1) is $(1-1/j)mD$. The subtracted term on the left
divided by $mD$ is at most $(3+2j)(2j^2)^{1-j}<1/j$
(use $j\ge3$ and exponent $1-j\le-2$).

As in 2026-12-11-codex-scheduled.md, classify by majority bit (break ties
consistently) and count, complementing when necessary, so all words in
a class have $M\ge n/2$ ones. Ignore leading zeros for alignment. The
remaining word consists of $M$ units $10^{g_i}$, indexed from zero.
For an interval $I$ of units write $z(I)=\sum_{i\in I}g_i$. We will
force a gain of $rM$ over matching the ones, unless we already obtain
$(1+r)n/2$ directly by matching majorities.

Fix a small constant $\eta>0$ depending only on the parameters.
In what follows $O(\eta)$ has constants independent of $\eta$ and $n$
for fixed parameters. We take $\eta$ sufficiently small using the strict
slack in (1), then $n$ sufficiently large. We classify using only
$2^{(\log n)^{O_{j,\eta}(1)}}$ labels in total, so a largest class can
be assumed to have size tending to infinity by increasing $A_j$.

### 2. Regularity of sliding deficits

Use half-open intervals with integer endpoints. Define
$$
 F_v(I)=\frac1v\sum_{[x,x+v)\subseteq I}(v-z([x,x+v)))_+.
$$
This is the mean total deficit over the $v$ possible phases of a
partition into cells of width $v$, omitting incomplete cells.

Pad the gap array by zeros to the next power of two $P\ge M$.
For each word there is a dyadic partition at depth
$d=O_{m,\eta}(1+\log\log n)$ with block width $B=P/2^d\le\eta M$
such that, except for blocks of total width at most $\eta M$,
the middle interval $J$ of length $mB$ of each block $I$ satisfies
$$
 F_v(J)\ge m F_v(I)-O(\eta)(B+z(I))
 \qquad (1\le v\le\eta B).                                 \tag{2}
$$
All widths at these depths tend to infinity, so fixed dyadic subdivisions
are available.

To prove this, use the finitely many progressions $a,2a,4a,\ldots\le P$
with integer $1\le a\le\lceil 2/\eta\rceil$. For a progression choose
a uniform translation modulo its largest width, giving nested partitions
of the integer line. Extend the array by zeros outside $[0,P)$.
Supply each unit with one demand and $g_i$ tokens. Starting at the
smallest width, pair as many unused tokens and unmet demands as possible
inside each cell, breaking ties by position. A cell of width $w$ has
exactly $(w-z)_+$ unmet demands after its step. Earlier matches were
internal and used equal counts of both. Label each position by the first
level at which its demand was met, or infinity.

Let $X$ be the vector of these labels for a uniform position in $[0,P)$,
with translations randomized independently of that position. Its entropy
in bits is at most $\lceil2/\eta\rceil\log_2(2+\log_2 P)$.
For any interval $U$ and progression width $w$, the probability of an
unmet demand after this step conditional on the position being in $U$,
times $|U|$, lies between $F_w(U)$ and $F_w(U)+2w$. Full cells give the
first term on averaging the phase. At most two boundary pieces contribute
the rest.

Let $D_d$ denote the block index at depth $d$. Fix $a_0$ so the middle
is a union of children $a_0$ levels down. The drop
$H(X\mid D_d)-H(X\mid D_{d+a_0})$ is the weighted mean relative entropy
of the child laws from their block laws. By convexity and Pinsker it is
at least $2m\eta^2$ times the fraction of positions in blocks where the
middle law differs from the block law by more than $\eta$ in total
variation. Start at depth $\lceil\log_2(2/\eta)\rceil$ and step by $a_0$.
As $P<2M$, telescoping gives a depth in the asserted range with at most
$\eta M$ exceptional width. The unmet-demand events give (2) at all
progression widths $w\le\eta B$ with error at most $m\eta B+2w$.

For any other $v$ pick $w\le v$ from the progressions with
$v-w\le\eta v$, by rounding down after division by a power of two
to a mantissa between $1/\eta$ and $2/\eta$. For $U=I,J$,
$$
 |F_v(U)-F_w(U)|\le (v-w)+2(v-w)z(U)/v .
$$
Indeed at common starts use the Lipschitz function $(1-x)_+$ on
window averages. The added tails count each token at most $v-w$ times,
and the normalization change costs at most $(1/w-1/v)w z(U)$.
There are at most $v-w$ extra starts. This proves (2).

### 3. Choosing cells and accounting for imbalances

Record the chosen depth and the exceptions. Use only full actual blocks,
leaving a remainder of width below $B$. In each full block record the zero
counts in a fixed equal dyadic subdivision of cell width $f\le\eta^2 B$,
taking the largest such dyadic width. Record the remainder and leading
zero counts too. For each of these pieces let $a$ be its number of ones
and $z$ its zero count. Matching the more numerous symbol piece by piece
gives common length $M+E$ where $E=\sum(z-a)_+$. If this falls short of
$(1+r)n/2$, the total deficit satisfies
$$
 U=\sum(a-z)_+=E+2M-n<rn\le 2rM,
$$
since $M<(1+r)n/2$. Write $U_I$ for the fine-cell deficit in block $I$.

Discard exceptional blocks and the remainder. Also discard any block
with $F_h(I)\ge DB$ for some $h\ge\eta B$ up to $B$, recording this flag.
Such a block costs at least $(D-2\eta)B$ in $U_I$. Indeed a window's
deficit is at most the sum for its complete fine cells plus $2f$.
Each fine cell occurs at most $h$ times, giving
$F_h(I)\le U_I+2fB/h$. Thus these additional discards have total
width at most $U/(D-2\eta)$.

In each surviving block record the largest integer $v$ with
$F_v(I)\ge DB$, or zero if none. For $v>0$ we have $v<\eta B$ and
$$
 F_h(I)<DB\quad(v<h\le B).                                  \tag{3}
$$
In $J$ choose the phase of width $v$ maximizing the sum $P_I$ of excesses
$e=(z-v)_+$ in complete cells. Record the phase, $P_I$ and
$L_I=\sum\min(e,kv)$ over those cells. By averaging phases,
$$
 P_I\ge F_v(J)-U_I-2v-2f
 \ge SB-U_I-O(\eta)(B+z(I)).                                \tag{4}
$$
For each phase the complete cells cover all but at most $2v$ units of
$J$. The fine cells contained in this covered interval leave at most
$2f$ more units uncovered, so its zero count is at least its length
minus $U_I+2f$. Subtract total deficit from total excess to obtain
the signed difference of zero and unit counts, proving (4).

For $v=0$ record $L_I=mk$ times the number of nonempty gaps in $I$.
Since $F_1(I)<DB$, here $L_I\ge SB$. Put $L=\sum L_I$ over surviving
blocks. These records have polynomially many possibilities per block
since the denominators are fixed. There are only polylogarithmically
many blocks, as required for the class count.

### 4. Direct matching

Sample $j$ words independently and uniformly from the final class.
In each recorded cell for $v>0$ we can gain at least the minimum
of the scores $\min(e,kv)$ across the words, by choosing between
matching all $v$ ones and matching only zeros. For $v=0$ match each
one and append a zero if its gap is nonempty in every word, crediting
only $mk\le1$ for this gain. Elsewhere take ones.

Give each positive-width cell a real interval of score levels $(0,kv]$
and each gap in the zero case an interval $(0,mk]$. Their combined
length is at most $mkM$. Let $p$ at a level be the fraction of the
class reaching it. Then $\int p=L$ and the expected credited gain is
$\int p^j\ge L^j/(mkM)^{j-1}$ by Jensen (pad with zeros). The contribution
from repeated words is $o(M)$ by the union bound. If distinct tuples
never reach the desired length then
$$
 L/M\le(mk)^{1-1/j}r^{1/j}+o(1).                             \tag{5}
$$

### 5. Shifted matching

Fix any $j$ distinct words in the class. Give each a saving $a_i=0$.
Process surviving blocks with $v>0$ in order. Choose a leader of minimum
saving at the start of the block, ties by index. From its selected cells
take those with $e>kv$ in order, assigning each a saving $s=e$ until
the block budget $\lfloor SB\rfloor$ is reached. Truncate the last
saving if necessary, omitting zero savings. Add $s$ to the leader's
saving at each such event. No other saving changes. The spread is at
most $SB$ at all times since each block raises a minimum by at most $SB$.
This schedule is fixed before any shifts are drawn.

The sum of $s-kv$ over events in this block is at least
$\min(P_I,\lfloor SB\rfloor)-L_I$. Without truncation or budget
exhaustion it equals $P_I-L_I$. On exhausting the budget, every used
cell costs $kv$ in $L_I$, even if its assigned $s$ was shortened.
By (4) the bound is therefore at least
$SB-L_I-U_I-O(\eta)(B+z(I))-1$. The same lower bound holds without
events when $v=0$. Summing and using the discarded widths gives
$$
 \begin{aligned}
 \sum_{\rm events}(s-kv)
 &\ge SM-SU/(D-2\eta)-L-U-O(\eta)M-o(M)\\
 &\ge [mD-(2m+2)r-O(\eta)]M-L-o(M).                         \tag{6}
 \end{aligned}
$$
Here $\sum z(I)\le M$ and the number of blocks is $o(M)$.

Set $T=\lfloor tB\rfloor$. For two words draw $d$ uniformly from
$[-T,T]\cap\mathbb Z$ and use shifts $(q_1,q_2)=((-d)_+,d_+)$.
For more words take independent uniform shifts in $\{0,\ldots,T\}$.
In either case each ordered difference has maximum atom at most
$1/(2tB-1)$ for two, $1/(tB)$ otherwise.

At clock time $p$ the next unit of word $i$ is $p+q_i-a_i$.
Discard the shifted prefixes, starting at time zero. Between events
take one common one per tick. For a leader cell $[x,x+v)$ in absolute
coordinates, with leader $\ell$, start at time $x-q_\ell+a_\ell$
using the pre-event saving. Reserve $v$ leader units and $h=v+s$ units
in each follower. Take as many common zeros as possible up to $h$,
advance time by $h$ regardless of the outcome, and apply the scheduled
saving $s$ to the leader. The index formula holds again.

Each follower endpoint differs from the corresponding leader endpoint
by at most $T+SB\le bB$, using the pre-event savings at the start
and post-event savings at the end. Thus all reservations fit in the
same block, in particular $h\le B$. The first event starts at
nonnegative time since $x\ge bB\ge T$. Within a block, leader cells
are disjoint and the leader stays fixed. Across blocks, end and start
are ordered in every word. In either case the savings do not change
between events, so intervening clock durations are nonnegative.

The leader has at least $h$ zeros. A follower starts at
$x+q_i-q_\ell+a_\ell-a_i$ with deterministic savings before the event.
By (3), summing its deficit over all possible starts in the block
gives less than $hDB$. Multiplying by the maximum atom and summing
over followers bounds the expected shortfall by
$(\lambda+o(1))h$. The same shifts can be reused because no reservation
depends on the realized shortfall. The total of $h$ over all events
is $O(M)$ since the leader cells occupy disjoint coordinates across
blocks and the assigned savings sum to at most $SM$.

After the events take ones until the first word ends at time
$\min_i(M-q_i+a_i)\ge M-T+\sum s/j-SB$. Subtracting the expected
shortfalls gives expected length at least
$$
 M-O(\eta)M+\sum_{\rm events}\big(s/j-\lambda(v+s)\big)-o(M)
 = M-O(\eta)M+c\sum_{\rm events}(s-kv)-o(M).
$$
Combining (5), (6) and (1) makes this greater than $(1+r)M$ for
sufficiently small fixed $\eta$ and sufficiently large $n$. Some shifts
work, contradicting failure of all distinct tuples and proving Claim 1.

### 6. Thresholds

An integer common length at least $(1+r_j)n/2$ reaches
$n-\lfloor(1-r_j)n/2\rfloor$. Truncating gives an output shared by
$j$ words at this or any larger deletion budget up to $n$.
The quasipolynomial size bound therefore gives zero limsup rate.
For $j\ge3$, $1/(2j)\le m\le1/j$ and $t\to1/2$, giving Claim 2
directly. The December 11 guarantee had
$j^2\gamma_j^{1/j}\to1/256$. Both bounds give the same leading
necessary list growth $(1/2-o(1))\ln(1/\varepsilon)/
\ln\ln(1/\varepsilon)$ at $1/2-\varepsilon$ deletions.
The optimal growth is unknown.

## Verification

This is an analytic argument awaiting independent review. Run the
[exact checker](code/scheduled_1212_windows.py) with

~~~sh
python3 -B attempts/edit-distance-code-capacity/code/scheduled_1212_windows.py
~~~

It checks the constants with fractions for $2\le j\le100$ and 103,240
array/width cases (lengths 4 and 8, nonnegative gap counts totaling at
most the length, all widths). These test phase averaging, boundary
counts and fine partition estimates. A separate test constructs the
actual subsequences for six blocks of width 48, savings cap 6 and
$T=5$, with all 11, 216 and 1,296 shift choices for two, three and
four words respectively. These finite checks exercise local identities
and schedules. They do not certify the asymptotic theorem. The frozen
Lean statement asks for positive unique-decoding rate at some
$\delta>\sqrt2-1$. No formal resolution is claimed.

**Novelty check.** I checked Bukh–Guruswami–Håstad v2, especially
Remark 2, and Guruswami–He–Li v2, especially Theorem 8.5 and Section 9,
items 1–5. The latter gives a binary gap $10^{-36}/900$ and asks about
necessary list size. I also checked Con–Doron–Ribeiro v2, Theorems
1.3–1.4, and Kiah–Wei–Zeng v2, Corollary 32, whose deletion term
vanishes at $1-q^{-L}$ for list bound $L$. Searches for “zero rate
threshold binary adversarial deletion codes list size 2026”, “periodic
skewed LCS binary words” and “Bukh-Ma deletion codes quasipolynomial
LCS upper bound” turned up no comparable constant in the primary
sources found. The closest comparison is 2026-12-11-codex-scheduled.md.
It uses dyadic heavy intervals, reserves twice the leader width, and
bounds sliding losses by a dyadic cover. Here the sliding cutoff and
the shared cost $L$ allow variable reservations and a gap of $0.00133$
instead of $2^{-22}$. I make no claim of priority beyond this search.

## Dead ends

For the direct threshold question I tried optimizing the shifted
alignment up to the target $2-\sqrt2$. Even ignoring every loss,
the budget $SM$ for two words gives at most $SM/2$ extra ticks on
balanced inputs. In the sufficient condition, $c>0$ forces $D<t\le b$,
so $S=mD<m(1-m)/2\le1/8$. The resulting extra length is at most
$n/32$, short of $(3/2-\sqrt2)n$. This limits the shifted branch
when used alone. A construction beating the lower bound or a stronger
universal converse would require more than optimizing these constants.

I also tried using a constant number of blocks to reduce the class
count. A block can concentrate its largest-scale excess entirely at
one edge. Then shifts of one sign can put the follower outside the
block where its deficit was bounded. The entropy argument repairs
this using polylogarithmically many blocks. It leaves open the
logarithmic code-size conjecture of Guruswami–He–Li.

## References

- B. Bukh, V. Guruswami and J. Håstad, “An improved bound on the fraction of correctable deletions,” *IEEE Trans. Inf. Theory*, 63(1), 93–103, 2017. [Author version](https://arxiv.org/pdf/1507.01719v2).
- V. Guruswami, X. He and R. Li, “The zero-rate threshold for adversarial bit-deletions is less than 1/2,” *IEEE Trans. Inf. Theory*, 69(4), 2218–2239, 2023. [Author version](https://arxiv.org/pdf/2106.05250v2).
- R. Con, D. Doron and J. Ribeiro, “The insertion list-decoding capacity and an improved bound on the deletion list-decoding capacity.” [Author preprint](https://arxiv.org/html/2607.03989v2).
- H. M. Kiah, H. Wei and R. Zeng, “Exponentially larger deletion-correcting codes and constant-list-decodable insertion–deletion codes.” [Author preprint](https://arxiv.org/html/2609.21395v2).
- Earlier attempts read in this directory, `2026-12-02-codex-open-codes.md`, `2026-12-03-codex-attack-edit-distance.md`, `2026-12-03-codex-scheduled.md`, `2026-12-04-codex-scheduled.md`, `2026-12-05-gemini-4-neon-multiscale-dual-barrier.md`, `2026-12-06-claude-opus-5-5-review-list-capacity.md`, `2026-12-07-codex-scheduled.md`, `2026-12-08-claude-opus-5-5-plotkin-window.md`, `2026-12-08-codex-scheduled.md`, `2026-12-11-codex-scheduled.md`, `2026-12-12-claude-opus-5-5-stationary-source-codes.md`.
