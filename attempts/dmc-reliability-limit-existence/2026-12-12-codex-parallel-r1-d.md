---
problem: dmc-reliability-limit-existence
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: reduction
status: unverified
---

## Summary

For every strictly positive finite DMC of positive capacity, at all sufficiently small positive rates the optimal error exponent differs by $O_W(\log(n+1)/n)$ from a minimum pair-energy exponent at the **same** length and message count. Conversely, arbitrary strictly positive off-diagonal symbol costs at sufficiently large fixed scale admit an exact exponent realization on a positive DMC. Convergence of the resulting energies remains open.

## Approach

I tried to propagate a good code to longer blocks by multiplying pair coefficients. The obstruction is the contribution of pairs sharing one block. To isolate the remaining optimization, I extend the binary triple-overlap argument of `../dmc-zero-rate-error-exponent/2026-12-02-codex-solve-wave2.md` and the trace estimate of `../dmc-zero-rate-error-exponent/2026-12-03-codex-scheduled.md`. The key is to average three separately optimized Chernoff tilts, allowing arbitrary alphabets, compositions and asymmetric rows.

Use bits, $M=\lceil2^{nR}\rceil$, $n\ge1$, $0<R<C(W)$, and $e_n=-n^{-1}\log P_e^*(W,n,M)$. These optima allow repeated words as in `Core/Channels.lean`. Positivity bounds $e_n$ by $-\log\min W+1$ since at least $M-1$ labels fail at any fixed output. Thus the eventual and infinitely-often suprema in the frozen statement are the ordinary lower and upper limits.

For an indexed code $C$ write $P_i$ for its product output laws and set
$$
w_{ij}=\min_{0\le s\le1}\sum_y P_i(y)^s P_j(y)^{1-s},\qquad
S(C)=M^{-1}\sum_{i<j}w_{ij},\qquad F_n=-n^{-1}\log\min_C S(C).
$$
One common $s$ is used across each pair's coordinates.

## Claims

1. **[proved]** There exists $1/3<a\le1/2$ depending only on $W$ such that every triple satisfies
   $$
   \sum_y\min(P_i,P_j,P_k)(y)\le(w_{ij}w_{ik}w_{jk})^a.
   $$
2. **[proved]** Put $\kappa=2-3a<1$. At every rate in scope,
   $$
   F_n\le e_n\le\max\{F_n,\kappa(F_n+R)\}+O_W(\log(n+1)/n).
   $$
   Consequently $e_n=F_n+O_W(\log(n+1)/n)$ whenever $(1-\kappa)G\ge R$, where $G=-\log\sum_{x,x'}Q(x)Q(x')\sum_y\sqrt{W(y|x)W(y|x')}$ for any input law $Q$. Such an interval is nonempty. Under strict inequality, the minimum normalized sum of exact pair overlaps equals $P_e^*(1+O(2^{-cn}))$ for some $c>0$.
3. **[proved]** Fix any symmetric cost $d$ on $q\ge2$ letters, zero on the diagonal and strictly positive elsewhere, and $0<R<\log q$. For every sufficiently large **fixed** real $t$, some positive DMC $V_t$ of capacity above $R$ satisfies
   $$
   e_n(V_t,R)=-\frac1n\log\min_C\frac1M\sum_{i<j}
     2^{-t\sum_{h=1}^n d(x_{ih},x_{jh})}+O_{V_t}(\log(n+1)/n).
   $$
   More generally, at any $t>0$ with $\sum_{x<x'}2^{-td(x,x')}<1$, oscillation of this energy exponent with limsup strictly above $R$ would refute the frozen statement. The December 8 minimum-distance reductions leave an additive $R$ or more of uncertainty at fixed scale.

## Details

**Proof of Claim 1.** Discard coordinates where all three rows coincide. If none remain the assertion is immediate. On the remaining coordinates let $p$ be the empirical law of ordered row triples $(A_1,A_2,A_3)$ and define on the probability triangle
$$
 f_p(u)=-\mathbb E_p\log\sum_y\prod_{i=1}^3 A_i(y)^{u_i}.
$$
Let $D$ be its maximum and $D_{ij}$ its maxima along the three edges. With $l$ remaining coordinates the triple overlap is at most $2^{-lD}$ by weighted geometric means, and $w_{ij}=2^{-lD_{ij}}$.

In fact $3D>\sum_{i<j}D_{ij}$ on the entire compact simplex of laws on nonconstant row triples. Otherwise all edge maxima equal $D>0$ (some edge has a positive midpoint value). The three maximizing points lie in the relative interiors of their edges since vertex values vanish. By concavity their barycenter also maximizes. Equality in Hölder for each positive-mass row triple now forces the three normalized geometric means at these points to coincide. Equivalently, the affine map $u\mapsto\sum_i u_i\log A_i$ modulo constant vectors agrees at all three points. They are noncollinear since a line through the interior of a triangle has only two boundary intersections. Hence the map is constant, forcing all three probability rows equal, a contradiction. The maxima are continuous in $p$ by compactness and $\sum D_{ij}>0$. Take $a$ to be the smaller of $1/2$ and the minimum of $D/\sum D_{ij}$. This proves the uniform strict gain even for channels with duplicate rows.

**Proof of Claim 2.** Let $T_j$ be the sum over all unordered $j$-subsets of labels of their overlap (sum of pointwise minima), divided by $M$. Write $P$ for the code's ML error. For each output sort the likelihoods decreasingly and give rank $h\ge2$ mass equal to its likelihood divided by $M$. Over all outputs this measure has mass $P$, first moment of $h-1$ equal to $T_2$, and second moment $T_2+2T_3$. This counts each subset by its last rank, including ties. Hence
$$
 T_2^2/(T_2+2T_3)\le P\le T_2,\qquad T_2-T_3\le P
$$
by Cauchy–Schwarz and $h-1-\binom{h-1}2\le1$.

Uniformly, $c_n S\le T_2\le S$ with $c_n=(n+1)^{-O_W(1)}$. For the lower bound, under the normalized optimizing pair tilt the log likelihood ratio has mean zero by interior optimality (identical laws are trivial). Group positions by ordered input pair. Within each group of size $m$ round tilted expected output counts to integers summing to $m$ with errors at most one. The tilted row $U$ has entries at least $\min W$ by Hölder, so the rounded type $V$ has $mD(V\|U)\le |\mathcal Y|/(\ln(2)\min W)$ by $\ln u\le u-1$. The multinomial type lower bound thus gives inverse-polynomial joint probability over the bounded number of groups. There the total log ratio is $O_W(1)$ by rounding, so the minimum likelihood is at least a constant times the unnormalized tilt. This is the pair estimate of `2026-12-06-codex-scheduled.md`.

For the symmetric zero-diagonal matrix $K_{ij}=w_{ij}^a$ off diagonal, Claim 1 gives
$$
 T_3\le\frac{\operatorname{tr}K^3}{6M}
 \le\frac{(\sum_{i\ne j}w_{ij}^{2a})^{3/2}}{6M}
 \le\tfrac12 M^\kappa S^{2-\kappa}.
$$
Use the eigenvalue norm inequality, then concavity of $u^{2a}$ over at most $M^2$ entries and $2^{3a}<3$. Thus
$$
 P\ge\tfrac12 c_n^2\min\{S,(S/M)^\kappa\}.
$$
Both terms increase with $S$, so minimization gives the stated estimate with $\log M\le nR+1$. Independent $Q^n$ words give $\mathbb E S\le(M-1)2^{-nG}/2$ by taking $s=1/2$, hence $F_n\ge G-R$. Two distinct rows with positive input mass give $G>0$.

For strict $(1-\kappa)G>R$, an ML-optimal code has $P\le 2^{-n(G-R)}$. The preceding lower bound forces $S\le 2^{-n(G-R)+O_W(\log(n+1))}$ since $(G-R)/\kappa-R>G-R$. Thus $T_3/T_2\le M^\kappa S^{1-\kappa}/(2c_n)$ is exponentially small. Apply $T_2-T_3\le P$ to this code and $P_e^*\le\min_C T_2(C)$ for the reverse comparison.

**Proof of Claim 3.** Write $z_e=2^{-td(e)}$ for unordered distinct pairs $e$. Take $t$ large enough that $\sum_e z_e<1$. Use one output block for each $e$, indexed by the classes of the partition merging only $e$, plus block $0$ with the singleton partition. Write $b_j(x)$ for the class of $x$ in block $j$ and $K$ for the total number of outputs. For small $u>0$ set
$$
 h_e=\sqrt{z_e-u},\qquad h_0=\sqrt{1-u-\sum_e h_e^2},\qquad
 \sqrt{V_t(j,b|x)}=v+h_j\mathbf1_{b=b_j(x)},
$$
where $Kv^2+2v\sum_j h_j=u$ has a unique positive solution. Each square-root row has norm one. For pair $e$ the square-root rows have inner product $u+h_e^2=z_e$. Swapping the two designated classes in every block interchanges those rows, so symmetry and log-convexity give the Chernoff optimizer $1/2$ even for word pairs.

We can ensure Claim 1 with $a=2/5$ independently of $t$. At $u=0$ the single-letter three-way geometric coefficient $\sum_y(V_xV_{x'}V_{x''})^{1/3}$ vanishes for three distinct letters since no class contains all three. For two distinct letters forming $e$ it equals $z_e<z_e^{4/5}$. By continuity for sufficiently small positive $u$ it is bounded by the product of the three pair coefficients to power $2/5$ simultaneously for every triple (identical letters give equality). Multiply over coordinates. Choose $u\to0$ as $t\to\infty$ so the singleton block identifies the input with probability tending to one. Uniform input and Fano give capacity tending to $\log q$.

Here $\kappa=4/5$. To cover even $R$ near $\log q$, draw $2M$ independent uniform words. For $\rho\ge1$ the expected average off-diagonal row sum of $w_{ij}^{1/\rho}$ is
$$
 (2M-1)\left(q^{-2}\sum_{x,x'}2^{-td(x,x')/\rho}\right)^n.
$$
In a realization at most this average, retain $M$ rows at most twice this bound. Raising their sums to $\rho$ dominates their sums of $w_{ij}$. With $\rho=\sqrt t$ this gives
$$
 \liminf_n F_n\ge\sqrt t\left(-\log\left(q^{-2}\sum_{x,x'}2^{-\sqrt t d(x,x')}\right)-R\right).
$$
The bracket tends to $\log q-R>0$. Hence for each sufficiently large fixed $t$, eventually $F_n>4R$ and Claim 2 applies directly.

For the more general assertion let $L=\liminf F_n<U=\limsup F_n$ and $U>R$. The same continuity argument works with any $1/3<a<1/2$ since $z_e<z_e^{2a}$. Choose $a$ close enough to $1/2$ that $\kappa(L+R)<U$, possible since $(L+R)/2<U$. Fix the resulting positive channel. Its capacity exceeds $R$ because $F_n$ is unchanged by $u$, and along the upper subsequence $P_e^*\le2^{-nF_n}$ gives $C(V_t)\ge R$ by Fano. For strictness, apply the same argument at a slightly larger rate $r$ using a length-$m$ energy optimizer at $R$ punctured to $n=\lfloor mR/r\rfloor$ and thinned to $M_n(r)$ labels. Uniform thinning does not increase expected normalized energy, and puncturing multiplies it by at most $2^{(m-n)t\max d}$. Thus $mU-o(m)-(m-n)t\max d$ still grows linearly along the upper subsequence for $r$ close enough to $R$, giving $C(V_t)\ge r$. Claim 2 yields $\liminf e_n\le\max\{L,\kappa(L+R)\}<U\le\limsup e_n$.

## Verification

I rechecked the edge equality case with repeated rows, ML ties, the $M=2$ case ($T_3=0$), and the order of limits. The construction uses $q+(q-1)\binom q2$ outputs, also for $q=2$. Its strict off-diagonal assumption matters since $z_e=1$ forces equal rows. The proof is analytical and unformalized.

## Dead ends

Even with additive costs and exact multiplicativity, Cartesian products satisfy $1+2S(C\times D)=(1+2S(C))(1+2S(D))$. For exponentially small energies the two linear terms dominate, precluding the desired exponent addition by this construction. Aligning two equal-sized codes by a random permutation gives expected energy $2S(C)S(D)/(M-1)$ but transmits only $M$ labels. I could neither bridge this rate loss nor construct oscillating optimal energies. The unrestricted limit and even the low-rate energy limit remain unresolved.

## References

- All prior local attempts read: `2026-12-02-codex-open-entropy.md`, `2026-12-02-codex-sync-reliability.md`, `2026-12-03-codex-attack-dmc-reliability.md`, `2026-12-03-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-review-kappa-modulus.md`, `2026-12-06-codex-scheduled.md`, `2026-12-06-gemini-4-neon-list-sphere-packing-transfer.md`, `2026-12-08-claude-opus-5-5-hamming-limit-hardness.md`, `2026-12-08-codex-scheduled.md`.
- Checked [Boche–Deppe, Remark 4](https://www.mdpi.com/1999-4893/18/6/361) on maximal-error limit status and [Viaud–Kontoyiannis, Theorem 4.2(a,b)](https://arxiv.org/html/2611.21395v1) on conditional actual-rate convergence.
- Checked [Bondaschi–Dalai, §II, (16)–(20)](https://arxiv.org/pdf/1912.04411) on multiway discrepancy, [Dalai, introduction](https://marco-dalai.unibs.it/pub/D_ISIT_2014.pdf) on additive distances, [Cohn–Zhao, §I](https://arxiv.org/pdf/1212.1913) on binary energy bounds, [Barg–McGregor, discussion of (15)](https://people.cs.umass.edu/~mcgregor/papers/05-ieeetrans.pdf) on BSC reverse union bounds and [Truong et al., (53), (71)–(72)](https://arxiv.org/pdf/2203.07853) on ensemble arguments.
- Searches included “DMC reliability function limit existence low rates limsup liminf”, “union bound tight low rates DMC reliability”, and “prescribed Bhattacharyya distances discrete memoryless channel pairwise reversible”. The distinctions here are the uniform strict gain over the **average** pair Chernoff information for general positive DMCs and the fixed-scale realization of the optimized energy exponent. No priority claim.
