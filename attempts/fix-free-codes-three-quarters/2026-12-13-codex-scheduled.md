---
problem: fix-free-codes-three-quarters
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

Fix any short fix-free code and any gap $d$ between two new lengths $k,k+d$. For sufficiently large $k$, an exact three-quarters Kraft extension can fail only at a short-code Kraft sum of one half and at a bounded number of requested length-$k$ words. The bound is independent of $k$. The exceptional multiplicities have effectively computable, eventually periodic sets of failure lengths.

## Approach

I tried to extend a fixed short code by any two later layers at the full Kraft threshold. The [December 7 gap-three example](2026-12-07-codex-scheduled.md#fixed-code-obstruction-for-a-gap-of-three) rules out that approach even for a singleton penultimate layer arbitrarily far from the short code. The earlier shifted-window estimate also loses a fixed amount of density at any given window length. I use a long marker whose possible starts inside the window are mutually exclusive. This makes the loss from shifting proportional to the selected density, while the rounding cost is bounded in word counts. A finite automaton handles the remaining bounded multiplicities.

## Claims

Let $C$ be any finite fix-free code over $q\ge2$ letters with maximum length at most $m\ge1$ and Kraft sum $p\le3/4$. Fix $d\ge1$. At lengths $k,k+d$, request nonnegative integer counts $r,s$ with $p+rq^{-k}+sq^{-(k+d)}\le3/4$.

1. **[proved]** There are computable bounds $k_0,R$ depending only on $q,m,d$ such that for $k\ge k_0$, the requests can be realized while preserving $C$ if $p\ne1/2$, $r=0$, or $r\ge R$. At $p=1/2$ this leaves at most $R-1$ positive values of $r$ to check, uniformly in $k$. For all $r$ at $k\ge k_0$, the guaranteed shortfall in the number of longest words is at most $(R-1)q^d$.
2. **[proved]** For a given $C,d$, it is decidable whether every profile as above extends $C$ at all sufficiently large $k$. For each fixed exceptional $r$ at $p=1/2$, the set of $k$ at which the maximal permitted request at length $k+d$ fails to extend $C$ is effectively eventually periodic.
3. **[proved]** In binary, fix up to three initial occupied lengths of maximum $m$, and fix $d$. For every sufficiently large $k$, the full $3/4$ bound holds for any profile on these lengths and $k,k+d$ if the mass on the initial lengths differs from $1/2$, or the count at $k$ is zero or at least $R$. There is no fixed positive lower bound on either final Kraft contribution. It is decidable, for any such initial lengths and gap, whether all the profiles are realizable at the full threshold for every sufficiently large $k$.

## Details

### Counting the loss at the last length

Use half-open, zero-based intervals. Let $A,B$ be the length-$m$ words avoiding prefixes and suffixes from $C$, respectively. Both sets have density $u=1-p$, by disjointness of the forbidden cylinders in each orientation. For $k\ge2m$, let $U$ consist of length-$k$ words whose first $m$ letters are in $A$ and last $m$ letters are in $B$. This set has density $u^2$. In particular the requested mass $a=rq^{-k}$ fits, since
$$
u^2=3/4-p+(p-1/2)^2.
$$

At length $k+d$ the old code leaves density $u^2$. For a chosen subset of $U$, define its loss to be the fraction of all length-$(k+d)$ words that pass the two old tests and have at least one of their length-$k$ ends in the subset. It suffices to choose $r$ words of loss at most $a+(p-1/2)^2$.

For a uniform word of length $k+d$, let $\lambda$ be the probability that the two left guard blocks at starts $0,d$ are in $A$, and let $\rho$ be the probability that the two right guard blocks ending at positions $k,k+d$ are in $B$ (the end position is excluded). Set $\Delta=(u-\lambda)(u-\rho)$. Use a window of $h\le k-2m-2d$ letters starting at position $m+d$ in each candidate at length $k$. On the length-$(k+d)$ word, the two candidate windows are shifted by $d$. Both windows avoid the four guards, and the left pair of guards is disjoint from the right pair. Let $I,J$ indicate whether the two windows pass a selector, with marginal probability $v$. Applying the same selector to all words in $U$ gives a provisional subset of density $a'=u^2v$. The two shadow densities restricted to words passing the old tests are $u\rho v$ and $u\lambda v$, and their intersection density is $\lambda\rho\Pr(I=J=1)$. The loss is therefore
$$
(u^2-\Delta)v+\lambda\rho\Pr(I=1,J=0). \tag{1}
$$
Trimming any provisional subset of at least $r$ words to $r$ can only reduce its loss.

Write $j=\lceil m/d\rceil$. In a uniform string the length-$m$ blocks starting at $0$ and $jd$ are disjoint. Thus the probability that the first is in $A$ and the last is outside $A$ is $up$. This event requires a transition out of $A$ at one of the $j$ steps, each of probability $u-\lambda$. The same argument with $B$ yields
$$
\Delta\ge (up/j)^2. \tag{2}
$$
At $p=1/2$, in particular, $\Delta\ge 1/(16j^2)$ and $\lambda\rho\le1/4$.

### Selections with density tending to zero

Now take $p=1/2$ and put
$$
t=8j^2d,\qquad M=\tfrac14 t q^{2m+2d+t-1},\qquad
R=8j^2 M,\qquad \alpha=\tfrac14 t q^{-t}.
$$
Half mass for a finite code implies $q$ is even, so $M,R$ are integers. Use the full window $h=k-2m-2d$ and assume $h\ge2t-1$. Let $w=h-t+1$. Select the windows containing one of $b$ specified length-$w$ markers, each starting with $10^{t-1}$, where $0,1$ are two distinct letters. A window has $t$ possible starts, and two starts in the same window are mutually exclusive because the second marker's initial $1$ would coincide with a $0$ of the first. Consequently $v=tbq^{-w}$. Of the $t$ starts, $d$ in the first window are absent from the second window. A marker at any other start makes both windows pass. This gives $\Pr(I=1,J=0)\le dbq^{-w}=dv/t$. By the choice of $t$ and (2),
$$
\lambda\rho d/t\le\Delta/2.
$$

Suppose $0<a\le\alpha$. Choose $b=\lceil a/(u^2tq^{-w})\rceil$. This needs at most $q^{w-t}$ markers, exactly the number available, by the upper bound on $a$. The provisional count is $q^k a'=bM$, so it exceeds $r$ by less than $M$. By (1) its loss is at most $(1-\Delta/(2u^2))a'\le (1-1/(8j^2))a'$. If $r\ge R$, this is at most $a$, since $a'\le a+Mq^{-k}$ and $Mq^{-k}\le a/(8j^2)$. Thus every request in this range fits exactly after trimming.

### Selections at larger densities and away from half mass

For completeness, the shifted-window estimate of the December 7 attempt gives the following bound for any $p\le3/4$. In a window of length $H$, take its lexicographically least cyclic substring of length $W$, where $1\le W\le H-d$. An atom of this label has probability at most $Hq^{-W}$ by the union bound. Select all labels at or below the first threshold with selection probability $v\ge a/u^2$. Under a uniform window, a minimizing cyclic start chosen uniformly among ties is uniform among the $H$ positions by rotation invariance. The two labels coincide if both chosen starts lie in the $H-d-W+1$ positions whose substrings are inside the common noncyclic part. This implies $\Pr(I\ne J)\le 2(d+W-1)/H$. Both indicators have mean $v$, so $\Pr(I=1,J=0)\le(d+W-1)/H$. Using $0\le\Delta\le u^2$ in (1), the loss after trimming is at most
$$
a-\Delta a/u^2+u^2\eta,\qquad
\eta=Hq^{-W}+(d+W-1)/H. \tag{3}
$$

Choose $H=q^z,W=2z$ for a positive integer $z$ large enough that $H\ge d+W$ and
$$
\eta=(d+2z)/q^z
\le\min\{1/(4q^{2m}),\ t q^{-t}/(4j^2)\}.
$$
This is effective and independent of $k$ and $C$. Take $k_0=2m+2d+\max\{H,2t-1\}$. For $p\ne1/2$, $p q^m$ is an integer, so $(p-1/2)^2\ge1/(4q^{2m})$ and (3) suffices. For $p=1/2$ and $a\ge\alpha$, (2) implies $\Delta a/u^4\ge t q^{-t}/(4j^2)$, so (3) gives loss at most $a$. At $r=0$, take no words from $U$. This proves the extension guarantee.

If $p=1/2$ and $0<r<R$, any $r$ words in $U$ remove at most $2rq^d$ of the $q^{k+d}/4$ compatible longest words. The permitted request is at most $q^{k+d}/4-rq^d$. The shortfall is therefore at most $rq^d$. This proves the count bound in Claim 1.

### Finite-state decision for the remaining counts

Fix $r\in\{1,\ldots,R-1\}$ and $p=1/2$. For all sufficiently large $k$, the maximal permitted longest count is the nonnegative integer $q^{k+d}/4-rq^d$. In an ordered tuple of $r$ distinct words $v_i\in U$, let $x_i$ and $y_i$ be their first and last $m$ letters. Define
$$
P(x)=\#\{z\in\Sigma^d:\ (zx)_{[0,m)}\in A\},\qquad
S(y)=\#\{z\in\Sigma^d:\ (yz)_{[d,d+m)}\in B\},
$$
where $\Sigma$ is the alphabet. For $k\ge d$, the exact number of compatible longest words removed is
$$
\sum_{i=1}^r [P(x_i)+S(y_i)]-
\#\{(i,j): (v_i)_{[d,k)}=(v_j)_{[0,k-d)}\}. \tag{4}
$$
Within a single orientation the removed cylinders are disjoint because the selected words are distinct and of equal length. An overlapping ordered pair contributes one longest word. It passes the old tests since the first end lies in $U$ and the second end lies in $U$. Thus the maximal request is feasible exactly when some tuple satisfies (4) $\le rq^d$.

Read a tuple column by column over the finite alphabet $\Sigma^r$. Store the first $m$ columns, the most recent $\max(m,d)$ columns, and one bit for whether each pair of words has differed in any column. Store another bit for each ordered pair $(i,j)$ recording whether the entry in row $i$ ever differs from the entry in row $j$ exactly $d$ columns earlier. All four types of memory are finite for fixed $q,m,d,r$. At the end the first two parts determine membership in $U$ and the two degree sums in (4), the third tests distinctness, and the fourth gives every overlap in (4). A bounded length counter can enforce a starting length large enough that (4) applies and the maximal request is nonnegative.

Replace each symbol transition by a transition labeled with the same unary letter, which allows a nondeterministic choice of column. After $k$ steps the reachable state set describes all possible tuples of length $k$. The next reachable set is a deterministic function of the current one, on a finite set of subsets of states. Iterating until a set repeats computes a preperiod and period and hence decides whether all sufficiently large $k$ admit the maximal request. Delete words to obtain any smaller request. Repeating for the finitely many $r<R$ completes Claim 2.

For Claim 3, choose the initial binary code by the published Congero–Zeger theorem for at most three distinct lengths. The extension guarantee applies to that code without any special choice of its words. Within each length assign the selected words to the corresponding input positions to comply with `InfoTheory.Problems.FixFreeCodesThreeQuarters.Statement`.

For the decision without a fixed short code, enumerate all initial profiles of Kraft mass at most $3/4$ on the specified lengths and all realizations of each initial profile. Both enumerations are finite. Away from half mass and for $r=0$ or $r\ge R$, the construction already works. For each remaining initial profile and fixed $r$, take the union of the eventually periodic feasible length sets over all of its realizations. This union has a computable eventual period, for example the least common multiple of the individual periods, and the maximal longest request is feasible precisely on this union once $k$ is sufficiently large. Testing whether all residues are feasible for every one of the finitely many initial profiles and small counts decides eventual universality on the prescribed family.

## Verification

The proofs are analytical. The companion checker uses integer and rational arithmetic to enumerate short marker windows and verify the overlap counts against direct word enumeration. It checks 40 marker cases and two exact guard calculations, compares 5,672 streamed shadow counts with direct enumeration, and reproduces the December 7 singleton obstruction at three lengths. These finite checks exercise the proof ingredients. The results have no Lean formalization or independent review.

```sh
python3 attempts/fix-free-codes-three-quarters/code/verify_bounded_pair_obstructions.py
```

## Dead ends

The absolute error in (3) cannot handle requests of a fixed positive count at a half-Kraft split as $k$ grows. The new selector gives an error proportional to the chosen density, plus a fixed count cost, which still leaves some such requests. In the December 7 example, a binary short code of half Kraft mass forces a singleton to remove at least ten longest words at gap three, although a boundary extension can spend only eight. This obstruction concerns a particular short code. The original conjecture allows changing its words and permits unrestricted length patterns.

## References and novelty check

I searched for fix-free extensions of arbitrary codes with a fixed gap, fixed-cardinality de Bruijn overlap, finite-state decision of fix-free extensions, and the conjecture with four distinct lengths. Congero–Zeger construct the earlier layers, and Gao–Shan's exact matrix identity and interpolation concern the three-layer construction. Deppe–Schnettler's extension theorem starts from a specially balanced code. The December 7 shifted-window proof gives an exact late-pair guarantee under an additional degree condition that can fail for a fixed short code. The contribution here is the constant cutoff on possible obstructing multiplicities without that condition, and the finite-state decision that follows. I found neither result in the sources checked.

- S. Yekhanin, [Improved Upper Bound for the Redundancy of Fix-Free Codes](https://arxiv.org/pdf/cs/0408017), 2004 author version, Section II.
- S. Congero and K. Zeger, [The 3/4 Conjecture for Fix-Free Codes With at Most Three Distinct Codeword Lengths](https://doi.org/10.1109/TIT.2022.3218212), 2023, [journal reprint in Congero's dissertation, Chapter 4](https://escholarship.org/content/qt7933q81d/qt7933q81d.pdf?t=s7ggek#page=123).
- C. Deppe and H. Schnettler, [On the 3/4-Conjecture for Fix-Free Codes](https://dmtcs.episciences.org/en/articles/3431), 2005, Section 3.
- W. Gao and Z. Shan, [The 3/4 Conjecture for $q$-Ary Fix-Free Codes With at Most Three Distinct Codeword Lengths](https://arxiv.org/html/2609.18237v2), 2026 preprint, Section II and Theorem 5.
- Y. M. Chee, H. M. Kiah, P. Purkayastha, and C. Wang, [Cross-Bifix-Free Codes Within a Constant Factor of Optimality](https://web.spms.ntu.edu.sg/~ccrg/documents/crossbifixfree.pdf), 2013, Section III. The construction here needs nonoverlap only among starts separated by fewer than $t$ positions.
- Earlier attempts [December 2 fixed windows](2026-12-02-codex-scheduled.md), [December 3 guarded markers](2026-12-03-codex-wave-fix-free.md), [December 3 marker ordering](2026-12-03-codex-next-fix-free.md), [December 4 interval seeds](2026-12-04-codex-scheduled.md), [December 5 four-layer result](2026-12-05-codex-scheduled.md), [December 6 exact-size pair extension](2026-12-06-codex-scheduled.md), [December 7 adjacent extension and obstruction](2026-12-07-codex-scheduled.md), and [December 12 unrestricted bound](2026-12-12-codex-parallel-r1-b.md).
