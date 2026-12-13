---
problem: fix-free-codes-three-quarters
date: 2026-12-12
attempter: codex-parallel-r1-b
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain an unrestricted binary sufficient Kraft sum of $5/8+1/8192$. The surplus over Yekhanin's $5/8$ is $256/9$ times the surplus in the December 5 three-box attempt. The full $3/4$ remains open.

## Approach

I tried to maintain enough prefix-suffix overlap for every later length. A fixed early code can obstruct even a very late pair (December 7, Claim 6). Instead I choose between two placements of the same initial light levels according to their total mass. One forces overlap in a box with borders 010. The other keeps three-zero borders free for a large layer and leaves room at the next length in a different box.

## Claims

1. **[proved]** Every finite binary length list with Kraft sum at most $5121/8192$ has a fix-free realization in the prescribed order.

## Details

Measure mass and density throughout in **units of $1/64$**. Thus a length-$j$ word weighs $64/2^j$, the whole level has density 64, and the target is $40+g/2$ where $g=1/64$. Zero lengths are excluded. The empty list is immediate. If length one occurs, take 0 and greedily put the rest in $Q_{11}$, where $Q_{ab}$ denotes words starting in $a$ and ending in $b$. Indeed each quadrant has density 16 at lengths at least two, and each shorter word there blocks at most its weight there, half in each orientation.

**Completion rule.** In increasing length order seek mass $P=16+g$ in $Q_{00}$. We may also have placed masses $b,c\le16$ in $Q_{01},Q_{10}$ at or before the largest selected $Q_{00}$ length. If the $Q_{00}$ mass is $0<x\le32$, and all remaining lengths are at least that largest length, we can finish up to total
$$
 x+16+\tfrac12(\max(b,D)+\max(c,D)),\qquad D=16-x/2.
$$
This is the December 3 attack's §1. Fill each side quadrant to at least $D$ unless exhausted. Its available density after charging $Q_{00}$ is at least $D$, and its own words cost at most their weight. The side quadrants do not interact. At any current length the number of free slots is integral, hence covers the ceiling of the positive residual quota in word counts, even when some current slots are already used. Stop at the first crossing. Each side stays at most 16 by rounding up to a word quantum dividing 16. For resulting masses $u,v$, greedily use $Q_{11}$ up to $16-(u+v)/2$. This proves the rule, which guarantees at least $32+x/2$.

Likewise, if every subsequent requested length has free density at least $P-x$ in $Q_{00}$, continue there until exhausted or first reaching $P$. Each new word costs at most its own mass, and the same ceiling argument applies. The crossing length is at least three, so $x$ stays below 32. In particular an overlap of density at least $g$ between the two shadows of the initial $Q_{00}$ code at every future length suffices, since the two shadow densities sum to its mass.

Call a level light if its requested mass is less than 1. Nonempty light levels have length at least seven. Consider the light levels preceding the first nonlight level, or all levels if none is nonlight. In box descriptions the dots represent arbitrary intervening bits. Shadow charges count both orientations with multiplicity, as fractions of the shorter word's mass.

**Initial light mass at least $17/2$.** Stream the first $17/2$ units through three disjoint boxes in order:
$$
 T=010\ldots010,\quad
 U=\{010\ldots0\}\setminus T,\quad V=\operatorname{reverse}(U),
 \qquad (1,\ 15/4,\ 15/4).
$$
The numbers are quotas. The first is divisible by all light word quanta. By the time the second quota ends the lengths exceed seven, so the fractional boundaries are exact too. The densities are $1,3,3$. The charge into $U$ from $T$ or $U$ is at most $1/2$, and $V$ contributes zero. Indeed at gap one only appending 0 can contribute, at gap two appending 00 and prepending 01 are the only possibilities, and at larger gaps the rates are at most $3/8+1/8$. Reverse for $V$. Thus including the current portion of mass $z<1$, the cost in a wing is at most $(1+15/4+z)/2<3$. The first quota fits by density alone.

Finish the last light level $m$ touched by these quotas anywhere free in $Q_{00}$, possible since cumulative mass is below $19/2$. At every length above $m$, each quota word at gap at least two charges $T$ at least $1/8$ per matching border, twice for a word in $T$. At gap two appending 10 or prepending 01 works because the old ends are zero. At larger gaps the three new border bits are free. All $T$ words have gap at least two since the wings consume more than one level. The gap-one loss is therefore less than $1/8$. Total charge exceeds
$$
 (17/2+1-1)/8=17/16.
$$
Since $T$ has density 1 and shadows within each orientation are disjoint, their overlap exceeds $1/16>g$. Apply completion.

**Initial light mass $p<17/2$.** Now stream those levels through
$$
 A=01\ldots10,\qquad B=01\ldots100,\qquad C=001\ldots10,
 \qquad (7,\ 3/4,\ 3/4).
$$
Stop when the light input ends. Again the fractional switches occur beyond length seven. The densities are $4,2,2$. The self-charge in $A$ is zero at gap one and $1/2$ thereafter, so the cost including the current portion $z<1$ is at most $(7+z)/2<4$. From $A$ into $B$ only prefix extensions contribute, at rates $1/2,0,1/8$ for gaps one, two, and larger. The total is at most $7/8+3/8=5/4$ since the preceding level has mass below 1. The self-charge of $B$ is at most one by the quadrant bound, and $C$ does not interact with it. Thus $5/4+3/4=2$ suffices. Reverse for $C$.

If a nonlight level $k$ exists, let $t$ be the free density there in $Q_{00}$, so $16-p\le t\le16$. If the request fits there, include a downward-closed seed of mass at least 1. For $k\ge6$ take all $000\ldots000$ of mass 1, untouched by $A,B,C$. For $k<6$ there are no earlier words and take the single all-zero word. Fill the balance arbitrarily. At each later length the seed's prefix and suffix events are decreasing in the independent uniform bits. Their intersection lies in $Q_{00}$ and has density at least $64(1/64)^2=g$ by Harris's inequality (induct on bits, using nonnegative covariance of the two conditional means on the last bit). Apply completion, directly if $x=p+\text{request}\ge P$.

**Overflow at $k$.** Fill all $t$ free slots in density units, giving $16\le x=p+t<25$. If $x\ge P$ use completion directly. Otherwise let $\beta$ be the excess request. If $\beta\ge8+g$, put $\min(\beta,16-p/2)$ in $Q_{01}$, leaving any excess unassigned. This is an exact count since earlier prefix shadows there have density $p/2$. The side mass is at least $8+g$, so completion gives at least $x+16+(8+g+D)/2\ge40+g/2$.

Suppose $0<\beta<8+g$. For $k\ge4$ put up to 4 units in $000\ldots1$ and then up to 4 in $1\ldots000$. These boxes are free by the light borders and each has exactly that capacity. Put any remainder below $g$ in other free $Q_{01}$ slots, plentiful since $16-p/2>11$. This remainder costs at most $g/2$ in $Q_{00}$ later.

At length $k+1$, use $A$. Its second and penultimate bits are 1, excluding all length-$k$ words just used except possibly the remainder. All light words have gap at least two. Their charge into $A$ is at most $(p+7)/4$ since the words in $A$ match twice and the others once. Free density is at least $4-(17/2+7)/4-g/2>g$.

At length $\ell\ge k+2$, require prefix 001, suffix 100 and bits $k,\ell-k+1$ equal to 1 (one-based). These prescriptions are consistent since both extra positions lie between 3 and $\ell-2$. They leave density at least $64/2^8=1/4$ and avoid the entire length-$k$ selection except possibly the remainder. Only $C$ can prefix-block and only $B$ can suffix-block among the light words. For a prefix blocker the bit at $k$ and the final two zeros are three distinct fresh bits, so it costs at most $1/8$ of its mass. Reverse for suffix blockers. This leaves at least
$$
 1/4-(3/4+3/4)/8-g/2>g.
$$
These bounds cover $P-x$, so greedy continuation and completion work.

At $k=2$ the small overflow is impossible. At $k=3$ it can only be 8, with no light words. Use 001 for the overflow and 000 for the quadrant. At every $\ell>3$, require endpoints zero and bits $2,3,\ell-2$ equal to 1. These compatible constraints exclude both words in both orientations and leave at least 2 units. This finishes the proof. Assign the distinct words at each length to the corresponding input positions to get the exact ordered list of the frozen statement.

## Verification

I checked the charges independently by counting extensions of all seven-bit words. Entries count prefix and suffix extensions with multiplicity before division by $2^d$. The table covers both orientations by reversal. The proof above handles all lengths and gaps. This is an unrefereed argument without Lean verification.

~~~python
from itertools import product

def words(n):
    return map(''.join, product('01', repeat=n))

def boxes(w):
    a, b = w.startswith('010'), w.endswith('010')
    return (a and b, a and not b and w.endswith('0'),
            b and not a and w.startswith('0'),
            w.startswith('01') and w.endswith('10'),
            w.startswith('01') and w.endswith('100'),
            w.startswith('001') and w.endswith('10'))

for d in range(1, 4):
    for x in words(7):
        for i, hit in enumerate(boxes(x)):
            if not hit:
                continue
            j = 3*(i//3)
            v = [sum(boxes(w)[s] for y in words(d) for w in (x+y, y+x))
                 for s in range(j, j+3)]
            if i%3 == 2:
                v[1], v[2] = v[2], v[1]
            assert v == [
                [[0,1,1], [0,1,0], [0,1,1], [0,0,0]],
                [[2,1,1], [1,2,0], [2,0,0], [1,1,0]],
                [[2,3,3], [1,4,0], [4,1,1], [2,3,0]]
            ][d-1][2*(i//3)+int(i%3 != 0)]
~~~

## Dead ends

The baseline completion guarantee $32+x/2$ would need $x=32$ to reach 48. A single initial level of mass 16 filling $Q_{00}$ followed by a level of mass 16 at twice its length leaves only 4 available there by independent ends. Thus even the first 32 units cannot always be put there. Also the 010 placement cannot itself reserve the three-zero seed, since its wings may end or begin with 000. Choosing the placement from the light total avoids needing both properties simultaneously. No disproof or full resolution follows.

## References

I searched for “fix-free codes 3/4 conjecture 2026 Gao Shan four distinct lengths”, “binary fix-free codes Kraft universal threshold 5/8 improvement 2026” and “fix-free 5/8 sufficient condition binary Kraft sum 3/4 border overlap 2026”. I found no external unrestricted bound matching this one. This is a limited search.

- S. Yekhanin, [Improved Upper Bound for the Redundancy of Fix-Free Codes](https://arxiv.org/html/cs/0408017), author version, §II, especially the four endpoint allocations in Case 3.
- W. Gao and Z. Shan, [The 3/4 Conjecture for q-Ary Fix-Free Codes With at Most Three Distinct Codeword Lengths](https://arxiv.org/html/2609.18237v2), 2026 preprint, abstract and §§II–III through Theorem 8's statement. Proposition 2 and Theorem 5 give the independent-end and overlap counts. The three-length scope leaves arbitrary profiles untreated.

All prior attempts read, grouped by method:

- Border packing and completion: 2026-11-30-gemini-4-neon-threshold-and-search.md, 2026-12-02-codex-open-codes.md, 2026-12-03-codex-attack-fix-free.md, 2026-12-05-gemini-4-neon-three-box-bifix-threshold.md. The last uses one placement and a seed threshold of $3/1024$ versus $1/64$ here.
- Windows and markers: 2026-12-02-codex-scheduled.md, 2026-12-03-codex-wave-fix-free.md, 2026-12-03-codex-next-fix-free.md.
- Random layers and extensions: 2026-12-04-codex-scheduled.md, 2026-12-05-codex-scheduled.md, 2026-12-06-codex-scheduled.md, 2026-12-07-codex-scheduled.md.
- Searches: 2026-12-06-claude-opus-5-5-independent-L9-verification.md, 2026-12-08-claude-opus-5-5-exhaustive-L10-L11.md.
