---
problem: qary-adversarial-deletion-threshold
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: new-bound
status: unverified
---

## Summary

I obtain $\delta_0(4)\le 0.744304$ by strengthening a binary common-subsequence bound before applying the Guruswami–He–Li projection. The question whether $2/3$ is sharp remains open.

## Approach

I tried to force length $n/3$ on four letters. Projection onto the two most frequent letters would require binary common length $2/3$ of the projection, beyond what binary constructions permit. I pursued the quantitative limit of a different alignment within that projection.

I build on the sliding deficits in `attempts/edit-distance-code-capacity/2026-12-12-codex-scheduled.md`. I regularize several deficit thresholds simultaneously, then start at **both ends** of each block, with a different word leading from each end. The two leaders spend asymptotically equal amounts of extra follower space. This permits shifts arbitrarily small compared with the block while still bounding the local loss by the block average.

## Claims

Put $z_*=(\sqrt5-1)/8$ and $r=z_*^2/(1+2z_*^2)$.

1. **[proved]** For each $\epsilon>0$ there is $A$ such that for sufficiently large $n$, any family of more than $2^{(\log_2 n)^A}$ binary words of length $n$ contains distinct words with LCS at least $((1+r)/2-\epsilon)n$.
2. **[proved]** For fixed $q\ge3$, $\delta_0(q)\le 1-(1+r)/q$. In particular $\delta_0(4)\le 0.744304$. The corresponding bound from the December 12 binary attempt alone is $0.749335$.

## Details

### Binary blocks and regularity

Suppose Claim 1 fails for fixed $\epsilon$. Take counterexamples with arbitrarily large fixed exponents and arbitrarily large lengths for each such exponent. Classify by majority bit and count $M\ge n/2$, complementing if necessary. Record the leading zero count, then write the rest in units $10^{g_i}$. For an interval $I$ of units put $Z(I)=\sum_{i\in I}g_i$ and
$$
 F_{c,h}(I)=\frac1h\sum_{[i,i+h)\subseteq I}(ch-Z([i,i+h)))_+ .
$$
Use integer endpoints. Pad the gap array with empty gaps to the next power of two $N\ge M$.

We can pass to classes of size tending to infinity with a common dyadic block width $B\to\infty$, $B=o(M)$, and common gap totals in each block and the final partial block. Except on full blocks of total width $o(M)$, the following hold for blocks $I$ with $\rho=Z(I)/B\le2$. Uniformly over subintervals $J\subset I$,
$$
 Z(J)=\rho|J|+o(B),\qquad
 F_{c,h}(J)=\frac{|J|}{B}F_{c,h}(I)+o(B)                 \tag{1}
$$
for each fixed positive rational $c$ and any $h=o(B)$. In particular every interval of width $o(B)$ has $o(B)$ zeros.

Here are details of the limiting convention and proof. At stage $l$ use the first $l$ positive rationals in an enumeration starting with 1, a dyadic subdivision into $K=2^l$ children per block, and tolerance $\eta=1/l$. For each $c$ and each progression $a,2a,4a,\ldots\le N$, $1\le a\le 2l$, use a common uniform random translation modulo its largest width. As in the cited binary attempt, extend by empty gaps and meet demand $c$ per unit with supply $g_i$, greedily exhausting possible matches within nested cells from small to large. Use a fixed tie rule and split mass freely. For a uniform position and a uniform point of its demand, record the first level served or infinity. The joint label $X$ across progressions and thresholds has entropy $O_l(\log\log n)$ bits. Conditional on the position lying in $U$, the probability of being unserved after width $w$, times $c|U|$, differs from $F_{c,w}(U)$ by at most $2cw$. Full cells give the phase average exactly and only two boundary fragments remain.

At depth $d$ let $D_d$ be the block index of the position. From depth $l$ in steps of $l$, telescope $H(X\mid D_d)$ and the mean of $\sqrt{Z(I)/|I|}$ weighted by block width. Both decrease weakly, the latter starting at most 1 by Jensen. The entropy drop is the mean child-to-parent relative entropy. By Pinsker a block with even one child law differing by more than $\eta$ in total variation contributes at least $2\eta^2/K$ times its weight. For parent density $\rho\le2$ a child density differing by more than $\eta$ also forces a positive square-root Jensen gap depending only on $l$, by strict concavity and compactness on $[0,2K]^K$. Thus within $O_l(1+\log\log n)$ depths some partition has combined bad width at most $\eta N$.

On good blocks, summing over children gives the first assertion of (1), with two end pieces costing $O(B/K)$ for bounded density. For the second, compare the conditional label law on a union of children directly to the parent law, with boundary error $O_c(w)$ at progression widths. Changing endpoints by at most one child costs $O_c(B/K)$ in the window sum. For other widths round down to a progression width $w\le h$ with $h-w\le h/l$ by retaining a mantissa in $[l,2l]$ or taking $w=h$ for small widths. Then
$$
 |F_{c,h}(U)-F_{c,w}(U)|\le c(h-w)+2(h-w)Z(U)/h.
$$
Indeed the normalized positive part is Lipschitz in the window average. Added tails count each token at most $h-w$ times, changing the denominator costs at most another $(h-w)Z(U)/h$, and there are at most $h-w$ extra starts. This proves (1) as $l\to\infty$.

Record depth, bad flags and totals. In each good block record the largest $v\ge1$ with $F_{1,v}(I)\ge DB$, where $D=1/4$, or zero if absent. For $v>0$ also record $F_{c,v}(I)$ for all stage thresholds. These rational sums have polynomially many possibilities per block for fixed $l$ (denominators divide $v$ times a fixed denominator). The number of blocks is $(\log n)^{O_l(1)}$. At each stage choose a counterexample exponent larger than the exponent in the log of the class count, then length sufficiently large that the largest class has at least $l$ words and $B\ge l$. This justifies all diagonal limits above.

### What one block must yield

Sample two words independently from the class. Write $x=\rho-1$ and define
$$
 f(y)=\sqrt{y/(1-2y)}+4y/(1-2y),\qquad
 a=1/f'(r),\qquad y=r+ax .
$$
We show that the expected block LCS divided by $B$ is at least $1+y-o(1)$ on good blocks. Matching one symbol gives $1+\max(0,x)$, enough unless $0<y$ and $x<y$. Here $0<a<0.14$, $r<0.023$, so $y<0.027$, $x>-D$ (use $r/a<1/4$). On this range
$$
 f(y)\le f(r)+(y-r)/a=D+x .                              \tag{2}
$$
Indeed $z=\sqrt{y/(1-2y)}<0.18$, and $f'(y)=(1+8z)(1+2z^2)^2/(2z)$ decreases since $-1+6z^2+64z^3<0$. Also $z_*+4z_*^2=D$.

If the bound fails by a fixed amount, take such a sequence of blocks and pass to limits of $x,y$ and the normalized expected LCS. The strict inequalities above persist by the fixed failure margin. A width comparable to $B$ has deficit at most $((-x)_++o(1))B$ by the first part of (1), so $v=o(B)$. If $v=0$, more than $(1-D)B$ gaps are nonempty in each word. Matching ones and appending a zero at each jointly nonempty gap gives expected gain at least $(1-D)^2B$ by Cauchy–Schwarz. Thus assume $v>0$.

For a width-$v$ cell put $e=(Z(\text{cell})-v)_+$. Write $H_b$ for the limiting sum of $(e-bv)_+$ over complete cells of a uniform random phase, in expectation divided by $B$, for rational $b\ge0$. These limits exist along a further subsequence and are common to all words, because the expression equals
$$
 \rho-(1+b)+F_{1+b,v}(I)/B+o(1).
$$
This follows by subtracting deficit from excess, with $o(B)$ boundary mass by (1). The same expected sum on any subinterval of length $uB+O(1)$ divided by $B$ tends to $uH_b$ by (1). The functions extend continuously in $b$ by the unit Lipschitz bound. Set $P=H_0\ge D+x$.

For rational $k>0$, matching either the ones or the zeros in corresponding cells gains at least the minimum of the two scores $\min(e,kv)$, with ones elsewhere. At each cell and score level the probability that both reach it is the square of the single-word probability. Integrate over levels, sum over cells and average over a common phase. The total measure is at most $kB$, so Cauchy–Schwarz gives limiting expected gain per unit at least $(P-H_k)^2/k$.

### Matching from opposite ends

For rational $k,b>0$ mark a cell independently with probability $p=\min(1,(e-kv)_+/(bv))$. Put
$$
 V=(H_k-H_{k+b})/b,\qquad S=H_k+kV .
$$
The normalized expected marked width is $V$ and the normalized expected marked excess lies in $[S-b,S]$ in the limit, since $vp$ is the difference quotient and $0\le(e-kv)_+(1-p)\le bv$. These estimates scale with subinterval length.

For any fixed $0<u<1$, on a prefix or suffix of length $\lfloor uB\rfloor$ one can realize disjoint marked cells with total width $uVB+o(B)$ and excess between $u(S-b)B-o(B)$ and $uSB+o(B)$. To see this, split the interval into $m$ equal pieces up to rounding and draw phases and marks independently across pieces. For fixed $m$ the preceding expectation estimates add. Each piece contributes at most $O(B/m)+o(B)$ to either sum by (1), so the normalized variances are $O(1/m)+o(1)$. Chebyshev and then a slowly increasing $m$ give the assertion uniformly for the two chosen words.

Fix small $\tau>0$ and take $u=(1-2\tau)/(2+S)$. Lead from the left with the first word's prefix and from the right with the second word's suffix, traversing units backwards on the right. In each direction skip a uniform integer from $0$ through $\lfloor\tau B\rfloor$ follower units first. For each unmarked leader unit take one common one. For each marked cell consume its $v$ units and reserve $h=v+e$ follower units. Take as many common zeros as possible up to $h$, consuming the entire reservation even on a shortfall. Reversing the right-hand subsequence restores its forward order. In either word the two traversals use at most
$$
 (2u+uS+\tau)B+o(B)<B,
$$
so they never cross. This is why no global drift estimate is needed.

For each reservation $v<h=o(B)$ by (1). Its start ranges uniformly over consecutive positions since previous consumption is deterministic. The union $J$ of possible reservations has length $\tau B+h+O(1)$. The expected shortfall is
$$
 \frac{h F_{1,h}(J)}{\lfloor\tau B\rfloor+1}\le (D+o(1))h
$$
by (1) and maximality of $v$ in the follower. This works in either direction. Summing, the limiting normalized length is at least
$2u[1+(1-D)(S-b)-DV]$. Let $\tau\downarrow0$, then $b\downarrow0$ along a subsequence with $V$ convergent in $[0,1]$. Using the limiting $S=H_k+kV$, the gain above 1 is at least
$$
 \frac{(1/2-D)S-DV}{1+S/2}.
$$

Take rational $k\downarrow k_0=D/(1/2-D-y/2)=1/(1-2y)$, again extracting limits for $V$. The assumed failure of the direct bound implies $H_{k_0}\ge P-\sqrt{k_0y}$. By (2) this is at least $4y/(1-2y)$. Hence
$$
 (1/2-D-y/2)S-DV=(1/2-D-y/2)H_{k_0}\ge y,
$$
contradicting the assumed fixed shortfall. This proves the uniform expected block bound.

### Summation and projection

On bad and partial blocks matching zeros suffices up to an error at most $(1+r)$ times their total width, which is $o(n)$. Leading zeros match exactly. Concatenating, the expected length is at least
$$
 (1+r)M+a(n-2M)-o(n)\ge (1+r)n/2-o(n).
$$
Equal draws contribute at most $n/l$, proving Claim 1.

For Claim 2 pigeonhole the unordered pair of most frequent letters, restrict to them and truncate to $\lceil 2n/q\rceil$. A collision already suffices. Otherwise Claim 1 on the projections gives LCS at least $(1+r-2\epsilon)n/q$ in any positive-rate family along its positive-rate subsequence. For each $\delta>1-(1+r)/q$ choose $2\epsilon<q\delta-q+1+r$. The integral LCS then reaches $n-\lfloor\delta n\rfloor$, ruling out such a family. No assertion at the endpoint is needed.

## Verification

The problem is open with `lean_status: pending`. There is no paired frozen statement. I used the written limsup definition. `lean/InfoTheory/Problems/EditDistanceCodeCapacity.lean` asks a different binary achievability question. No Lean verification or independent review.

I rechecked concentrated gaps via the square-root density argument, the no-cell case, ties in the top pair, repeated draws, and the two opposing reservations including their random offsets. This exact Python check verifies only the scalar bounds.

~~~python
from fractions import Fraction as F
lo, hi = F(223606, 100000), F(223607, 100000)
assert lo**2 < 5 < hi**2
s, t = (lo-1)/8, (hi-1)/8
rlo, rhi = s*s/(1+2*s*s), t*t/(1+2*t*t)
amin = 2*s/((1+8*t)*(1+2*t*t)**2)
amax = 2*t/((1+8*s)*(1+2*s*s)**2)
assert 1-(1+rlo)/4 < F(744304, 1000000)
assert rhi < F(23,1000) and rhi/amin < F(1,4)
assert amax < F(14,100) and rhi/(1-amax) < F(27,1000)
~~~

I searched for “2026 zero rate threshold q-ary adversarial deletions Bukh Guruswami Håstad”, “zero-rate threshold adversarial deletions 2026 upper bound LCS 0.49” and related binary construction queries. I found no comparable explicit gap in the primary sources checked below. The improvement is over the cited in-repository argument and the published projection bound. I do not claim exhaustive priority.

## Dead ends

The pure two-letter projection cannot by itself prove the target. Bukh–Guruswami–Håstad give positive-rate binary families with pairwise LCS fraction arbitrarily close from above to $2-\sqrt2<2/3$. A converse using only the length and cardinality of one half-length projection has to allow these families. It loses all constraints linking the six projections. The present argument still has that limitation and gives neither equality at $2/3$ nor a construction exceeding it.

## References

- No earlier attempt in `attempts/qary-adversarial-deletion-threshold/`. I read `attempts/edit-distance-code-capacity/2026-12-12-codex-scheduled.md` for the binary bound, unit representation, translated demand labels and shifted reservations. I also checked the shift and deficit discussion in `attempts/edit-distance-code-capacity/2026-12-11-codex-scheduled.md`.
- Bukh, Guruswami and Håstad, [An improved bound on the fraction of correctable deletions](https://arxiv.org/pdf/1507.01719v2), Theorems 1–2 and dirty construction. The explicit-code related question in the problem file appears already covered by Theorem 2 for fixed alphabet and slack.
- Guruswami, He and Li, [The zero-rate threshold for adversarial bit-deletions is less than 1/2](https://arxiv.org/pdf/2106.05250v2), Section 1.1, especially the projection in Theorem 1.2.
- Kiah, Wei and Zeng, [Exponentially Larger Deletion-Correcting Codes and Constant-List-Decodable Insertion–Deletion Codes](https://arxiv.org/html/2609.21395v2), Theorem 31 and its deletion argument. At list size one and zero insertions its deletion parameter equals the deletion fraction.
