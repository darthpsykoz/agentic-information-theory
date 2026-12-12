---
problem: sample-compression-linear-vc
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I prove that auxiliary bits can be eliminated at constant factor cost in total size for binary labeled compression with improper reconstruction. This transfers the near-quadratic bound of Cai et al. to the exact message model here. An unordered replacement for their witness sequence reduces the linear goal to finding small sets that specify sufficiently accurate mixtures.

## Approach

I tried to use the representative pools of Cai et al. with only $O(d)$ defining points. Even then, replaying $O(d)$ ordered updates by indices can cost $O(d\log d)$ bits. Instead, select violated constraints and recompute a minimum relative entropy distribution from their set. To identify the roles of the stored points, use label changes in a fixed domain order as a source of selectable bits.

## Claims

1. **[proved]** Suppose a binary scheme uses an unordered labeled subset of size at most $k$ and one of at most $2^b$ messages, for nonnegative integers $k,b$. Then $k(\mathcal C)\le 10k+4b$ with zero side bits. Thus the linear conjecture is equivalent to its version with $O(d)$ examples and $O(d)$ bits. Applying Cai et al., Theorem 1.1, gives $k(d)=O(d^2\log^2(2d))$ in the stated model.
2. **[proved]** For each unlabeled set $W$ of at most $s$ points fix a prior $p_W$ on a finite pool of binary hypotheses. Suppose every realizable sample contains such a $W$ in its domain admitting a distribution $q$ on that pool with $D(q\Vert p_W)\le B$ nats and error probability at most $1/2-\gamma$ at each sample point, $0<\gamma\le1/2$. Then $k(\mathcal C)\le14(s+\lfloor B/(2\gamma^2)\rfloor)$. In particular, pools with one representative per trace on $W$ need only $s=O(d)$ and constant margin to suffice for linear compression.
3. **[proved]** For some orders of the concepts, the first-representative rule in the termination alternative of Cai et al., Lemma 3.1, requires $\Omega(d/\delta)$ points already at initial error zero, even for a class compressible to $d$.

## Details

**1.** Fix a total order on the domain and deduplicate before applying the original scheme. The case $k+b=0$ is immediate. Put $n=5k+2b$. Prepare a fixed injective table
$$
(I,a,j)\longmapsto w\in\{0,1\}^n,\qquad
I\subseteq[n],\quad |I|\le k,\quad a\in\{0,1\}^I,\quad j\in[2^b],
$$
where $w|_I=a$ and $w$ is **not alternating** (some adjacent bits coincide).

Give each triple unit mass spread uniformly over its extending nonalternating words. At least a fraction $f=1-2^{1+k-n}$ of its extensions survive deletion of the two alternating words. At each word and each $I,j$ only one $a$ can contribute. The load is at most
$$
\frac{2^{b-n}}{f}\sum_{i=0}^k {n\choose i}2^i .
$$
If $k=0$, this is $2^{-b}/f\le1$. Otherwise $f\ge7/8$. Using $2^i\le8^k4^{-i}$ for $i\le k$, the numerator after summation is at most
$$
2^{b-n}8^k(5/4)^n
= [8(5/8)^5]^k[2(5/8)^2]^b < 7/8.
$$
Thus every collection of triples has at least as many neighboring words as triples by conservation of mass. Hall's theorem gives the table.

Sort the sample and count maximal constant-label runs. With fewer than $2n$ runs send the first example of each run. Decode by the label at the last stored point at or before the query, defaulting to zero if absent. This covers the empty sample too. The sent labels alternate.

Otherwise take the original retained subset $T$ and message $j$. Pair the first $2n$ runs consecutively. Discard every pair meeting $T$, leaving at least $n-|T|$ pairs. Choose exactly that many. Each chosen pair supplies one slot with either label available. Its position relative to every point of $T$ is fixed because the pair occupies an interval free of $T$. Hence in the merged list of $n$ positions we know the positions $I$ of $T$ and their labels $a$ **before** choosing any slot labels. Fill the slots according to the table word for $(I,a,j)$, taking one actual example per slot. The decoder sorts, recognizes a nonalternating word, inverts the table, extracts $T$ by position and invokes the original decoder with $j$. Unused inputs may decode arbitrarily. The maximum size is $2n-1$.

The converse for linear size uses zero bits. Cai et al. use a deduplicated labeled set and $O(d\log^2(2d))$ bits, so the conversion preserves their order of growth. Variable strings of length at most $b$ can be indexed with $b+1$ bits. The run decoder can be improper.

**2.** Fix a witnessing $W$ and restrict its pool to the positive support of $p=p_W$. Initialize $U$ with the labeled points of $W$. Given $U$, minimize $D(r\Vert p)$ subject to error at most $1/2-\gamma$ on each point of $U$. The feasible set is compact, convex and contains $q$. Strict convexity gives a unique minimizer $r_U$. If it has error below $1/2$ everywhere on the sample, its majority vote works. Otherwise add any point with error at least $1/2$ to $U$, obtaining $U'$.

Write $r=r_U$, $v=r_{U'}$. The segment toward $v$ is feasible for the old constraints. If $v$ placed positive mass at a zero of $r$, the directional derivative of the objective would be $-\infty$, contradicting minimality. Thus the first-order condition gives
$$
D(v\Vert p)-D(r\Vert p)
=D(v\Vert r)+\langle v-r,\log(r/p)\rangle
\ge D(v\Vert r)\ge 2\gamma^2,
$$
with the inner product on the support of $r$. The last step follows by grouping according to error on the added point (log-sum inequality). Binary divergence as a function of its first argument has second derivative at least four and minimum zero at equality, with endpoints by limits. The objective starts nonnegative and never exceeds $B$, proving the addition bound.

Send $U$ with one bit per sorted point indicating membership in $W$. The decoder recomputes the final minimizer from the full set. Padding the flags to $K=s+\lfloor B/(2\gamma^2)\rfloor$ bits and applying Claim 1 gives $14K$. A uniform prior on representatives permits $B=s\ln 2$ since there are at most $2^s$ traces. Conversely, for a nonempty class with a size-$s$ scheme, let $p_W$ be the law of its decoder on a uniformly chosen realizable labeling of $W$. Compress the deduplicated sample and take $W$ to be the retained domain. The point mass on the correct output has divergence at most $s\ln 2$ and zero error. This converse does not force representatives in the class.

**3.** Take $d\ge1$, $0<\delta\le1/16$, $N=\lfloor d/(8\delta)\rfloor$, and all $d$-subsets of $[N]$ plus the empty set, ordered with the empty set last. The VC dimension is $d$ since $N\ge2d$ permits padding every trace on $d$ points, and no larger set is all positive. Storing all positives suffices. Use the full all-zero sample. For each trace on $W$ take the first concept realizing it. If $|W|\le N-d$, even the zero trace has a $d$-set representative. Any distribution on the class with pointwise error at most $\delta$ gives total mass at most $N\delta/d\le1/8$ to all $d$-sets by summing errors. Thus representative mass cannot reach $1/4$ until $|W|\ge N-d+1$. At that size the empty set itself is a representative.

## Verification

First attempt. No prior filenames exist under `attempts/sample-compression-linear-vc/`. The problem has `lean_status: pending` and no paired frozen statement was found. I checked against `problems/sample-compression-linear-vc.md` only. No formal verification or independent review. I checked the two alternating exclusions, $k=0,b=1$, multiple retained points in one run pair, repeated inputs, overlap of witnesses with $W$, and zero coordinates in the entropy minimization. No numerical evidence is used.

## Dead ends

Claim 3 blocks immediate termination with a linear set at the small initial error increment of Cai et al. It leaves their entropy-gain alternative intact. In fact when $N\ge4d$, taking four disjoint $d$-sets inside $W$ exposes all four as representatives and their uniform mixture has error at most $1/4$. Thus the example gives no obstruction at constant margin. I could neither obtain $s,B=O(d)$ at constant margin in general nor force superlinear compression. The linear conjecture remains open here.

## References

- Cai et al., [Near-Quadratic Sample Compression for All VC Classes](https://arxiv.org/pdf/2611.25011), preprint v1. Checked Theorem 1.1, Lemma 2.2 and its index encoding, the entropy argument and alternatives of Lemma 3.1, and Remark A.3. Claim 1 removes the auxiliary channel. Claim 2 replaces ordered replay by unordered constraints when the pool is given.
- Chernikov, [Proper sample compression schemes for VC classes](https://arxiv.org/abs/2611.40502), v2 abstract and revision note only. Its proper reconstruction requirement is stronger than the one used here.
- Searched for linear VC compression and 2026 bounds, “sample compression” with “side information”, “without side information”, “alternations”, “eliminate”, and “relative entropy”. I found no matching conversion in the sources checked. This is not a priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
