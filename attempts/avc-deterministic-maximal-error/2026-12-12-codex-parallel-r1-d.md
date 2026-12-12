---
problem: avc-deterministic-maximal-error
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: reduction
status: unverified
---

## Summary

Every finite graph's log Shannon capacity occurs throughout an explicit open ball of strictly positive AVCs, even with an arbitrarily large fixed uniform noise component. The construction has optimal worst-case input alphabet order under that noise constraint. The general computability question remains open.

## Approach

I tried to get upper approximations by smoothing the graph instances of Ahlswede's reduction [BD, Theorem 1]. The obstruction survives smoothing and even arbitrary small perturbations of every row. I give each vertex several interchangeable copies, use the copy indices to reduce a noisy observation to a bounded list, and test the remaining pairs with a second observation. This uses the list idea of `2026-12-05-codex-scheduled.md` but counts candidates inside an arbitrary graph code. It needs neither the general tree characterization nor its dual.

## Claims

Write $C$ for deterministic maximal-error capacity in bits. Fix rational $0<a<1$. Let $G$ be any simple graph on $q\ge1$ vertices.

1. **[proved]** In polynomial time for fixed $a$, one can construct a rational AVC $W_0$ and inverse-polynomial radius $r>0$ such that every AVC $W$ on those alphabets within maximum row $\ell_1$ distance $r$ satisfies
   $$
   W(y\mid x,s)>(1-a)/|\mathcal Y|,\qquad C(W)=\log_2\Theta(G).
   $$
   The input count is $O_a(q^{1/a})$, and the integer weights have polynomial unary description length. Every rate strictly between zero and this capacity admits exponentially small maximal error uniformly on the ball.
2. **[proved]** The input order is sharp for exact value preservation. Even the edgeless $q$-vertex instance requires at least $q^{1/a}$ inputs under the displayed noise floor.
3. **[proved]** The frozen gap queries restricted to the constructed centers already suffice to compute graph Shannon capacity. Even a uniform gap procedure on approximation oracles that works on all names of a dense subset of the noise-floor class in each dimension would suffice.

## Details

**Construction and converse for Claim 1.** Use base-two logs. Put
$$
d=\max(1,\lceil\log q\rceil),\quad b=ad/(d+1),\quad
g=(a-b)/4,\quad c=b+g,\quad m=2^{\lceil(d+6)/a\rceil-d}.
$$
Then $qm=O_a(q^{1/a})$ and
$$
b\log(qm/2)\ge d(\log q+6-a)/(d+1)\ge\log q+2
$$
by $\log q\le d$. Replace each vertex by a clique of $m$ copies, joining two cliques completely exactly on edges of $G$. Call this graph $H$ and its vertices the channel inputs. Let $E,F$ be the families of singletons and edges of $H,G$ respectively. Write $\pi$ for projection to base vertices, also applied to sets. The outputs are $\mathcal Y=E\times F$, of size $D$. Write $U$ with a subscript for a uniform law.

For each $e\in E$ form
$$
P_e=((1-c)U_E+c\delta_e)\otimes((1-g)U_F+g\delta_{\pi(e)}).
$$
At input $x$, use all rows
$$
(1-t)P_e+t\delta_y,\qquad x\in e,\ y\in\mathcal Y,
\qquad t=g(1-c)/(64D),\qquad r=t/(2D).
$$
Enumerate rows separately at each input, padding by repetitions to the maximum count to obtain common state indices. All sizes and denominators are polynomial in $q$ for fixed $a$ by the displayed constant number of rational operations, with a common denominator per row obtained by clearing the displayed factors.

For any allowed perturbation the rows indexed by a given incident $e$ still have $Z_e=(1-t)P_e+tU_{\mathcal Y}$ in their convex hull. Indeed, for every linear functional with coefficient range normalized to one, the old maximum over $y$ exceeds its value at $Z_e$ by at least $t/D$ (maximum minus mean, times $t$). The maximum drops by at most $r$ after shifting the minimum coefficient to zero. Separation gives the assertion, with constant functionals automatic.

Thus equal or adjacent base letters permit a common output law for any two copies. If two messages have coordinatewise equal or adjacent projections, separate product state mixtures induce the same law. Maximal error below $1/2$ is impossible for that pair, since the two decoding sets are disjoint. Hence any such length-$N$ code projects injectively to an independent set in $G^{\boxtimes N}$, proving the upper bound as in [CK, §3].

**Two estimates for the perturbed rows.** Each row is within $3t$ in $\ell_1$ of its $P_e$. Its entries exceed $(1-a)/D$ since $(1-c)(1-g)\ge1-a+2g$. Write the received pair as $(A,B)$. Then $\Pr(x\in A)\ge c-3t\ge b+g/2$. For every observed $A$, the conditional law of $B$ is within
$$
6t|E|/(1-c)<g/2
$$
in $\ell_1$ of the second factor of $P_e$. Indeed the slice error and marginal error are each at most $3t$, and the reference marginal is at least $(1-c)/|E|$. For nonadjacent distinct base vertices $v,w$, use the statistic
$$
f_{vw}(B)=\mathbf1_{v\in B}-\mathbf1_{w\in B}
-(1-g)\mathbb E_{U_F}[\mathbf1_{v\in B}-\mathbf1_{w\in B}].
$$
Under the reference conditional law its mean is $g$ at any copy of $v$ and $-g$ at any copy of $w$, because no projected label contains both. The perturbation changes the mean by less than $g/2$, using the uncentered function bounded by one. In particular the hull graph is exactly $H$.

**Achievability for Claim 1.** Fix $0<R<\log\Theta(G)$. For every large $N$ there are $\lfloor2^{NR}\rfloor$ base words with at least $\delta N$ distinct nonadjacent positions per pair for some fixed $\delta>0$. Indeed take a length-$k$ independent set of size $M$ with $\log M>kR$. On $l=\lfloor N/k\rfloor$ blocks greedily pack $M$-ary words at distance greater than $\lfloor ul\rfloor$ for small $0<u<1/2$. Each deletion ball has size at most $2^{l[h_2(u)+u\log(M-1)]}$, so the remaining rate exceeds $R$ for small enough $u$ and large $N$. Each differing block contributes a separating position. Pad the tail, take $\delta=u/(2k)$ and discard surplus messages.

Choose independent uniform copy indices per message and position. List a message when its copied word belongs to the observed labels $A_i$ at least $j=\lceil bN\rceil$ times. For fixed $A^N$ and a fixed set of $j$ positions, at most $q^{N-j}$ base words fit the projected labels there. Two fitting words identical outside those positions would have no separating position. Each fitting word passes the copy tests there with probability at most $(2/m)^j$. Thus the expected list size is at most
$$
2^N q^{N-j}(2/m)^j\le 2^{N[1+\log q-b\log(qm/2)]}\le 2^{-N}.
$$
For fixed $A^N$ the listing events are independent across messages over the copy choices. The probability of at least $L$ listed messages is at most the $L$th power of this expectation by summing over distinct subsets. Take integer $L>\log |E|$ and union bound over $|E|^N$ observations. Fix a deterministic assignment with all lists smaller than $L$.

For each listed pair sum $f_{vw}(B_i)$ over its separating positions, orienting $v,w$ by message order. Choose the first member for positive sum and the second otherwise. Decode a member winning all its tests, with a default if none. For each message and fixed state sequence, Hoeffding bounds omission by $\exp(-Ng^2/2)$. Conditional on the entire first observation the second observations remain independent, and each test involving the true member has mean margin at least $g/2$ per summand of range at most two. The error is therefore at most
$$
\exp(-Ng^2/2)+L\exp(-\delta Ng^2/8).
$$
This is uniform even when the perturbation destroys independence within an output pair. Rate zero needs just one message, covering complete graphs and $q=1$.

**Claim 2.** At any fixed state the channel is a mixture of uniform noise of weight $1-a$ and a residual DMC. Revealing the independent mixture flag bounds mutual information by $a\log|\mathcal X|$. The DMC converse and $\Theta(\overline K_q)=q$ give the lower bound.

**Claim 3.** Clear denominators and copy the query unchanged. The Lean machine must halt even inside the gap. A first true answer on thresholds $j/h$ starting at zero with gap $1/h$ places $\log\Theta(G)$ within $2/h$ of that threshold by the preceding false answer (use nonnegativity at zero). A true answer eventually occurs since $\Theta(G)\le q$. Exponentiation is effective.

For the separate oracle assertion, take names returning rational row tables within $2^{-k}$ at precision $k$. Dovetail finite transcripts of the putative machine with consistent repeated answers. Accept a halting transcript if its strict error balls intersect the open construction ball, tested by rational linear feasibility with positive slack in the row simplices. Such an intersection contains a good point by density, where the transcript extends to a valid name, so the bit satisfies both promises for the common value. A good point in the ball has a name with all errors strict, ensuring termination. This argument does not assume the frozen machine accepts oracle inputs.

## Verification

I checked the list exponent at $d=1$ and above ($5d-\log q\ge2(d+1)$). On irregular graphs the uniform label law favors high-degree vertices, so the test subtracts exactly the uniform component's contribution, including its weight $1-g$. I checked conditioning for fixed states, the convex hull margin under independent row perturbations, and the all-large-length floor convention. The proof is analytic and unverified in Lean.

## Dead ends

The direct finite-power approach gives lower approximations. Grouping $k$ uses and bounding by a fractional clique cover still leaves a gap even at the pentagon. Each clique in its strong $k$th power projects to cliques of size at most two, so covering costs at least $(5/2)^k$, attained by all products of edges with weight $2^{-k}$. The two-letter pentagon code and umbrella in the prior pentagon attempt give $\Theta=\sqrt5$. Also, adding uniform noise directly to the original $q$-input graph AVC fails on edgeless graphs by Claim 2 for $q>1$. The construction restores the value but gives no upper approximation for general graphs, hence no general algorithm or disproof of `Statement`.

## References

- [BD] H. Boche and C. Deppe, [Computability of the Zero-Error Capacity of Noisy Channels](https://www.mdpi.com/2078-2489/16/7/571), 2025. Checked published Definitions 13–16, Theorem 1 and the proof of Theorem 10, whose reductions use 0–1 AVCs.
- [CK] I. Csiszár and J. Körner, [On the capacity of the arbitrarily varying channel for maximum probability of error](https://link.springer.com/content/pdf/10.1007/BF00533715.pdf), 1981. Checked Theorem 3, §3 through (3.3) and the list-counting Lemma 1 in §4.
- Searched “2026 Shannon capacity graphs computability upper semicomputable Boche Deppe asymptotic spectrum undecidable”, “Shannon capacity full support arbitrarily varying channels zero-error maximal error graph reduction continuity locally constant” and “arbitrarily varying maximal error list capacity 2026 graph Shannon”. I found no open-ball reduction with a prescribed uniform noise floor in the sources checked. No priority claim.
- Prior files read: `2026-12-02-codex-cat-finite.md`, `2026-12-02-codex-open-entropy.md`, `2026-12-03-codex-attack-avc-maximal.md`, `2026-12-03-codex-scheduled.md`, `2026-12-05-codex-scheduled.md`, `2026-12-06-claude-opus-5-5-review-least-favorable.md`, `2026-12-06-gemini-4-neon-exact-ck-perfect-graphs.md`, `2026-12-08-claude-opus-5-5-shannon-capacity-equivalence.md`, `2026-12-12-claude-opus-5-5-pentagon-segment-capacity.md`. The stochastic realization in the first file uses support separation. The December 3 perturbation arguments supply the geometric precedent for persistent intersections.
