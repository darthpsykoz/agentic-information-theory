---
problem: ising-channel-capacity
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

No fixed number of hidden Markov states suffices to attain nonfeedback Ising capacity. The exclusion extends to labels of infinite-memory path sources satisfying a bounded ratio condition. On the converse side every fixed output Markov order has a strictly positive gap, even after optimizing the test kernel. The exact value of capacity remains open.

## Approach

The two-stay edit in `2026-12-12-codex-new-r1-f.md` saves two bits of conditional entropy on a run of flips. That proof uses a contracting matrix product for a finite-order input. With hidden states there can be many disjoint flip cycles. With infinite memory there need not even be transition matrices.

I use a single word connecting all relevant pairs of cycles and randomize the edit over *groups* of sites. A bounded error in splitting a log likelihood across just one occurrence of the word suffices. No decay estimate on that error is needed. The same averaging argument applies to test distributions for a different reason, since their log likelihood is the objective itself.

Use bits, signs $X_t,Y_t\in\{-1,1\}$ and write $C=C_{\rm Ising}$. A flip is an edge with $X_t\ne X_{t-1}$, a stay one with equality.

## Claims

1. **[proved]** A stationary maximizing input exists. For every such input, every output word $w$ of length $r\ge1$ and every $L\ge1$,
   $$
   P(Y_1^r=w)\ge 2^{-(2r+3)2^r},\qquad
   p_L:=P(\text{the first } L\text{ edges are flips})
   \ge b_L:=2^{-(4L+3)2^{2L}}.
   $$
2. **[proved]** Let a stationary path on a finite strongly connected directed graph have positive probability for every allowed finite edge path. Label the vertices by input bits. Suppose some $K\ge1$ satisfies
   $$
   K^{-1}P(u)P(v)\le P(uv)\le K P(u)P(v)
   \tag{1}
   $$
   for all compatible nonempty edge paths $u,v$, with $P$ denoting cylinder probability. Then the label process has information rate strictly below $C$.
3. **[proved]** For each $d<\infty$ the limsup of the best normalized block information over homogeneous $d$-state hidden Markov generators is strictly below $C$. The initial law and generator may change with block length. This includes stochastic emission on transitions. Thus it also excludes every fixed ordinary Markov order.
4. **[proved]** For a full-support stationary test law $Q$ on output bits satisfying (1) on all word pairs, the liminf worst-input divergence per use exceeds $C$ by a positive amount uniform for fixed $K$. Moreover, for the optimized order-$m$ Markov test bound $U_m$ of `2026-12-12-claude-opus-5-5-debruijn-dual.md`,
   $$
   U_m\ge C+2b_L/L,\qquad
   L=2m+1+2(\lfloor m/2\rfloor+1),\qquad m\ge0.
   \tag{2}
   $$
   The bound is qualitative in practice. The slack is much too small to improve a capacity bracket.

## Details

### 1. A necessary supply of flips

For any input law including a possibly random preceding bit, put
$$
J_N=H(Y_1^N)-\mathbb E[\#\text{ flips in }1,\ldots,N]=I(X_0^N;Y_1^N).
$$
Changing just $X_0$ to the prescribed bit changes $J_N$ by at most two, since only the first output and first cost can change. For stationary inputs the rate is $h(Y)-P(X_1\ne X_0)$ and is at most $C$. To see attainment, take optimizing length-$N$ laws, extend the inputs to two-sided sequences arbitrarily, average their shifts over the $N$ edge origins and extract a weak limit by compactness. It is stationary by telescoping. For fixed $k$, subadditivity on disjoint $k$-blocks, averaged over the $k$ offsets, and concavity give
$$
N^{-1} H(Y_1^N)\le k^{-1}H_{\rm av}(Y_1^k)+2k/N
$$
where the right side uses the averaged input law passed through the channel. Indeed, every interior block start occurs once, and each offset omits at most $2k$ boundary bits. The average cost passes directly to the limit. Take $N\to\infty$ along the subsequence, then $k\to\infty$.

Now use a stationary optimizer. On disjoint blocks of $r+1$ edges, independently mark each block with probability $\lambda$. In a marked block force $r$ successive flips from its original left bit and keep the final bit unchanged. Conditional on the mask the unmarked outputs retain their original joint law, so output entropy loses at most $\lambda(r+1)$ per block before adding the information about the mask. The flip cost rises by at most the same amount. By independence of the marks and conditional subadditivity, the mask information is at least the sum of the mutual informations for individual marks from each block's first $r$ outputs. For $P_r$ the original word law and $V_r$ the uniform law, each is at least
$$
\lambda D(V_r\Vert (1-\lambda)P_r+\lambda V_r).
$$
The edited input has no access to outputs. Since no positive gain per block can persist as the number of blocks tends to infinity, division by $\lambda$ and passage to zero give $D(V_r\Vert P_r)\le 2(r+1)$. Project onto the event $w$ and use binary entropy at most one to obtain the first bound.

An alternating output has at most one stay on any producing input path. Two consecutive stays in the list, at $i<j$, would force output signs with ratio $(-1)^{j-i-1}$ instead of $(-1)^{j-i}$. Hence an alternating word of length $2L$ requires all flips in its first or last half. Its probability is at most $2^{1-2L}\cdot 2p_L$, by the likelihood of each compatible path and stationarity. This implies the stated $b_L$.

### 2. An averaging lemma for editing two flips

Here is the estimate used in both directions. Let $a$ tend to infinity through integers, $M=a^2$, and take $M$ ordered groups $G_t$ of $a$ even sites each, with gaps of at least $aB$ edges between successive groups, for a fixed positive integer $B$. Use a block of $n=O(a^3)$ edges, allowing bounded padding. Under the uniform law $V$ on its output signs, write $A_t=a^{-1}\sum_{i\in G_t}y_i$.

Select $t=1,\ldots,M-1$ with probabilities
$$
\alpha_t=\frac{6t(M-t)}{M(M^2-1)}.
$$
Pick one site uniformly and independently in each of $G_t,G_{t+1}$. On a block of flips change those two edges to stays and follow the resulting recursion. The end bit is restored. The first forced sign $s$ is fixed given the starting bit, and the second is $-s$ by even separation. All other outputs remain independent fair signs. Thus the randomized replacement has density $1+g$ relative to $V$, with
$$
g=\sum_t\alpha_t\left[s(A_t-A_{t+1})-A_tA_{t+1}\right],\qquad
-1\le g\le3,\quad \mathbb E_V g^2\le3.
\tag{3}
$$
The variance bound follows by convexity from a single pair, whose density is four on a quarter of the words and zero elsewhere.

Suppose $F$ on output words has $\|F\|_\infty=O(n)$ after subtracting a constant. In each gap suppose that, except for a set of gap strings of uniform probability at most $\theta^a$ with fixed $0\le\theta<1$, fixing the gap string gives
$$
F(y)=f(\text{left})+h(\text{right})+R(y),\qquad |R|\le D
\tag{4}
$$
with $D$ fixed. The functions may depend on the gap string. Then
$$
|\mathbb E_V[gF]|=o(1).
\tag{5}
$$
Indeed with $\alpha_0=\alpha_M=0$, the squared $L^2(V)$ norm of the linear term in (3) is $\sum_{t=1}^M(\alpha_t-\alpha_{t-1})^2/a=O(1/(aM^3))$, by independence and the explicit weights. Cauchy–Schwarz bounds its contribution by $O(a^{-1/2})$. For a good gap the two separated terms integrate to zero against $A_t A_{t+1}$ conditional on the gap. The remainder costs at most $D/a$ by Cauchy–Schwarz. Bad gaps cost $O(n\theta^a)$ after centering $F$. These bounds are uniform over the stated constants.

### 2 continued. Splitting the likelihood on a hidden graph

Suppose for contradiction that the path source in Claim 2 attains capacity. By Claim 1 the graph contains an all-flip cycle, since arbitrarily long flip paths repeat a vertex. Write $d$ for the period of the graph and condition on the cyclic class of the starting vertex. Classes then advance deterministically. We will average over the initial class at the end.

**Connecting word.** There exists a fixed output word $W$ of length $B$ divisible by $d$ such that, for each prescribed starting class, the pairs of vertices joined by a path capable of emitting $W$ form a nonempty rectangle $I\times J$. The sets may depend on the class.

To construct it, choose for every vertex on an all-flip cycle one such cycle through it. Take a common multiple $T$ of their lengths. Start and end $W$ with alternating words of length a multiple of $T$ greater than twice the vertex count plus two. Each of these portions forces a visit to a flip-cycle vertex, by the one-stay argument. Between them put one segment for each ordered pair of flip-cycle vertices in the same class, including pairs from every class. Choose a positive-length path between that pair of length divisible by $T$, and use any output it can emit. Such lengths exist since all sufficiently large multiples of $d$ are possible for two vertices in the same class. For example, the lengths of closed walks at the destination have gcd $d$ (transport cycles there and back and subtract the round trip). A finite subset has that gcd, and after division by $d$ its nonnegative sums contain all large integers, by taking representatives of every residue modulo one generator.

Every middle segment can be bypassed at any flip-cycle vertex by traversing its chosen cycle repeatedly. Keep any viable prefix up to its visit and continue on the cycle to the start of the middle. Likewise trace a viable suffix backwards along a cycle from its visit to the end of the middle. The resulting two vertices are in the same class and can use their designated segment, bypassing all others. This joins any viable starting row to any viable ending column. A flip cycle by itself can emit the entire word from any class.

**Successive edits.** Choose $B$ as above in the averaging lemma, take $n$ a multiple of $d$, and use a horizon of many consecutive $n$-blocks. In each phase fix one $n$-edge path along a flip cycle starting in that class. Let $E$ be occurrence of this path in the current block of the *original* process. Its phase-conditional probability $p$ is the same in every block and $-\log_2 p=O(n)$ by (1) applied to individual edges of positive minimum probability. Stationarity here is needed only under shifts by multiples of $d$ after conditioning.

Process blocks from left to right. On $E$ make the randomized edit (3) with probability $e=1/10$, independently of all earlier coins. Just before the current edit let $Z$ be all exterior outputs, including the effects of earlier edits. Put
$$
q_z(y)=P(Y_{\rm block}=y\mid Z=z),\quad w_z=P(E\mid Z=z),\quad
F(y)=\mathbb E[-\log_2 q_Z(y)\mid E].
$$
All these probabilities are within the fixed phase. The exterior is unaffected by this edit. Conditional on $E,Z$ the current output is uniform before editing. Hence $q_z\ge w_zV$ and
$$
0\le F(y)\le n+\mathbb E[-\log_2 w_Z\mid E]\le n-\log_2 p.
$$
The last inequality subtracts $D(P_{Z\mid E}\Vert P_Z)$ from $-\log_2 p$.

**Why (4) survives prior edits.** Fix a gap containing $W$ and cut the full horizon just before and after one such occurrence chosen by the gap alone. Write the original hidden edge path as $u v w$ at these cuts, with $v$ of length $B$. For any compatible concatenation starting in the prescribed phase its phase-conditioned weight is between $dK^{-2}$ and $dK^2$ times $P(u)P(v)P(w)$, since each phase has mass $1/d$. Given the path, the output likelihood factors across the three pieces. In particular every earlier edit and its occurrence test lie wholly to the left and preserve the end bit. The labels at shared vertices are fixed by the paths.

For each pair of endpoints the sum of $P(v)P(W\mid v)$ over compatible middle paths is positive exactly on $I\times J$. On this finite rectangle it lies between constants $c>0$ and $1$. Summing the preceding comparison thus sandwiches the entire joint word probability between $dK^{-2}c$ and $dK^2$ times the product of two sums. One sums the left weights times left likelihoods over paths starting in the prescribed initial class and ending in $I$, the other the right weights times right likelihoods over paths starting in $J$. The class at the cut is fixed by time. For $w_z>0$ all the required probabilities are positive. Dividing out the exterior probability and taking negative logarithms gives (4), since the remaining gap signs are fixed. Averaging over $Z\mid E$ keeps the bound. Each gap admits $a$ disjoint trials for $W$ under $V$, so $\theta=1-2^{-B}$ suffices. This argument uses no conditional independence of the hidden past and future given a vertex.

The new conditional distribution is $q'_z=q_z+e w_z Vg$. The exact entropy difference is the cross-entropy change minus $D(q'_z\Vert q_z)$. The latter is at most $3e^2 w_z/\ln 2$ by $\ln x\le x-1$, the domination by $w_zV$ and (3), with zero contribution for $w_z=0$. The mean cost decreases by $2ep$. Thus
$$
\Delta J_N\ge ep\big(2+\mathbb E_V[gF]-3e/\ln 2\big)\ge ep
$$
for sufficiently large fixed $a$, uniformly in the horizon, block number and phase by (5). Telescope over all blocks. Averaging the gains over phases loses at most $\log_2 d$ bits in the whole horizon because the original entropy can exceed the phase-conditioned entropy by at most that much. The positive gain per use contradicts optimality. If the horizon has a partial last block it can simply be left alone. This proves Claim 2.

For instance (1) holds for a path law whose cylinder probabilities are within a fixed multiplicative factor $A$ of $2^{\sum_{i=0}^{k-1}\phi(\sigma^i x)-kP_0}$ for every length-$k$ path and every two-sided extension $x$ of it, where $\sigma$ shifts paths. Evaluate all three cylinders on the same concatenation to get $K=A^3$. This includes hidden labels of graph Gibbs measures with this cylinder property.

### 3. The fixed-state gap

For a stationary irreducible Markov chain, compatible path probabilities multiply with correction $1/\pi_j$ at the shared vertex $j$ of stationary mass $\pi_j$. Stochastic emissions on transitions can be represented by vertices $(i,x,j)$ recording one positive-probability transition with emitted bit $x$. Consecutive vertices must match at $j$. This is again a finite Markov chain. A stationary reducible chain is a finite mixture of its closed irreducible components, and revealing the component costs at most constant entropy. Claim 2 therefore gives a strict gap for each stationary generator.

For uniformity consider a sequence of near-best length-$N$ generators on $d$ states specified by the two nonnegative matrices $T_x(i,j)$ of joint bit and transition probabilities, with $\sum_x T_x$ stochastic. Take a subsequence realizing the limsup along which the matrices and time-averaged pre-emission state distributions converge. The limiting distribution is invariant by telescoping. Each fixed window of emitted bits averaged over starting positions converges in law to the stationary generator with those parameters, since its probabilities are matrix products with the initial row and boundary positions have vanishing weight. The same holds for channel outputs and flip costs, ignoring the first edge. The offset entropy argument of Claim 1 bounds the limsup by the stationary limiting rate, strictly below $C$. This step does not require a uniform lower bound on positive transitions.

### 4. Applying the edit to a test law

Write $W_x$ for the product law of the $N$ outputs given $x_0^N$. For the test law in Claim 4 let
$$
R_N(x)=D(W_x\Vert Q_N)=\mathbb E_{W_x}[-\log_2 Q_N(Y)]-\#\text{ flips}.
$$
With a stationary optimal input, $\mathbb E R_N\ge J_N$ by the divergence chain rule. Fixing $x_0$ costs $O_Q(1)$ here, since (1) applied after the first symbol and positive one-letter masses bound the effect of changing that output. We can instead fix it at the end.

Partition into blocks as in (3), now with $B=1$. On each all-flip block perform the edit, taking $s$ from the original starting bit. Given a complete input path just before a replacement, condition also on the exterior outputs. The interior is uniform, and $F(y)=-\log_2 Q_N(\text{left},y,\text{right})$ differs from $-\log_2 Q_n(y)$ plus a constant by at most $2\log_2 K$, by two cuts. The latter word cost is $O_Q(n)$ by (1). One cut in each gap gives (4) with $D=\log_2 K$ and no exceptional strings. By (5) the expected change of $R_N$ is at least one per edited block for fixed large $a$. Earlier edits preserve the occurrence of later all-flip blocks. Successive averaging therefore gives
$$
\liminf_{N\to\infty}\frac1N\max_{x_1^N:\,x_0\text{ fixed}}R_N(x)
\ \ge\ C+p_n/n>C.
$$
Here and throughout, the edit choices are independent of the channel coins. Conditioning on outputs is only for evaluating expectations.

For uniformity at fixed $K$, if some $Q(b)<1/(4K)$ then $Q(b^N)\le K^{N-1}Q(b)^N$. The constant input $b$ gives a limiting lower bound of at least two bits per use after the bounded initial adjustment, and $C\le1$. Otherwise every word costs at most $n(2+2\log_2 K)$ by (1), so we can choose the same $a,n$ in (5) for the whole remaining family. The common slack is at least $b_n/n$. This also covers predictors with a common bound on the sum of log variations. Indeed, if log next-bit probabilities given any two finite histories agreeing in their last $j$ bits differ by at most $v_j$ (including $j=0$), comparison one symbol at a time gives (1) with $K=2^{\sum_{j\ge0}v_j}$ when the sum is finite.

**Uniformity over all order-$m$ kernels.** Use a uniform initial $m$-bit test prefix, followed by a fixed strictly positive kernel. The normalized worst divergence converges to the maximum cycle mean by the walk decomposition in `2026-12-12-claude-opus-5-5-debruijn-dual.md`, Claim 1. Indeed each subsequent expected log cost minus flip cost depends on $m+2$ input bits, so removing cycles leaves only a bounded simple path, and any cycle can be reached and repeated. The infimum of these means is $U_m$.

Set $h=2(\lfloor m/2\rfloor+1)$ and use blocks of length $L=2m+1+h$. On each all-flip block make two stays at $i=m+1$ and $j=i+h$. The sets of test terms that change are the disjoint intervals $[i,i+m]$ and $[j,j+m]$ relative to this block. Each affected window lies within it. For each offset $0,\ldots,m$ the two windows have the same forced coordinate, with opposite signs and all other coordinates independent fair bits. Their expected log costs therefore sum to exactly the old sum, including for $m=0$. The prefix is unaffected. The saving is exactly two per eligible block, uniformly in the kernel. The initial-bit adjustment is bounded for each fixed kernel and vanishes before taking the infimum. Claim 1 gives (2).

The same strictness applies to the stationary window maximum of $H(Y_{m+1}\mid Y_1^m)-P(\text{flip})$ without invoking minimax. Uniformly randomize the block alignment of the deterministic two-stay edit on a two-sided optimizer. This gives a stationary input. The distribution of an output window of length $m+1$ is unchanged after averaging over alignment, by the same paired-window argument applied to each word indicator. The flip probability decreases by $2p_L/L$, and the original conditional entropy was at least the entropy rate.

## Verification

This is an unrefereed mathematical argument. The catalog lists `lean_status: pending` and there is no paired Ising statement under `lean/InfoTheory/Problems/`. No formal solution is claimed.

Run `python3 attempts/ising-channel-capacity/code/scheduled_ising_checks.py` from the repository root. The [standard-library checker](code/scheduled_ising_checks.py) uses integers and fractions. It tests the one-stay implication on all 32,764 paths of 1 through 13 edges, exact expected window histograms for both initial signs at orders 0 through 12, the edit density on all 12-bit words for two initial signs and three groups of size two, and the weight identities for $2\le a\le24$. It also checks rectangular support on a period-four graph with two flip cycles and an excursion containing two stays. All checks passed. They check finite identities and examples only. Neither the asymptotic argument nor the gap relies on extrapolating them.

## Dead ends

- Trying to identify a finite optimizing Markov input or a finite optimizing Markov test cannot yield the exact capacity by Claims 3 and 4. A sequence of such approximations can still converge. These strict inequalities do not imply strict decreases at consecutive test orders.
- A single visit to an alternating hidden path does not select a unique hidden state, even within one phase. Joining every pair of cycle vertices removes that ambiguity at the level of support. The bounded ratio (1) alone would still leave a constant likelihood error for an edit at a specified pair of sites. Averaging over groups turns that error into $D/a$.
- The input result does not rule out arbitrary infinite-memory laws on a finite graph without (1). The test result does not rule out every hidden Markov test with zeros, or assert that the actual output of a maximizing source cannot be Markov. Tightness of the worst-input divergence would be an additional requirement. I have no formula for $C$.

## References and novelty check

- `2026-12-12-codex-new-r1-f.md`, both claims. The missing-word edit, opposite forced signs, successive entropy comparison, and compactness argument originate there. Its final paragraph explicitly leaves general hidden Markov inputs open.
- `2026-12-12-claude-opus-5-5-debruijn-dual.md`, Claims 1 and 2, and `2026-12-13-claude-opus-5-5-referee-dual-certificate.md`, Claims 1, 2 and 7. Also checked the scope in `paper/ising-channel-capacity-bracket/main.tex`. Those numerical bounds are unchanged.
- B. Huleihel, O. Sabag, H. H. Permuter, N. Kashyap and S. Shamai (Shitz), [Computable Upper Bounds on the Capacity of Finite-State Channels](https://arxiv.org/pdf/1911.02113), Section V-B, Theorem 8 and discussion immediately following it. Their order-three test and discussion of higher Markov orders motivate (2). I used the arXiv text for this comparison.
- G. Han, B. Marcus and C. Wu, [Markov capacity for factor codes with an unambiguous symbol](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/markov-capacity-for-factor-codes-with-an-unambiguous-symbol/13F1C1D685F90F14902E1A5C4DB8798C), Section 3, on the distinction between asymptotic approximation and fixed-order attainment. The repository's separate `finite-state-channel-capacity` solution treats a different channel.
- I searched for “Ising channel” with “without feedback”, “Markov”, “hidden Markov”, “nonattainment”, “finite-state encoder”, “Gibbs”, “dual” and 2025–2026, and for finite-state channel Markov optimality. I found no earlier Ising exclusion for all fixed hidden state counts or strict gap theorem for every optimized test order. The proposed advances beyond the earlier attempts are the hidden graph result including (1), the group averaging argument, and the uniform test gaps. This search does not establish priority.
