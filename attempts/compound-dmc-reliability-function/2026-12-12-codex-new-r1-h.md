---
problem: compound-dmc-reliability-function
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the all-rate reliability function of a two-state family containing the nonuniversality example of Moeini, Dalai and Guillén i Fàbregas [M] and examples with distinct capacity-achieving inputs. I also obtain a general finite-family formula at $0^+$ and simultaneous expurgation for binary-input binary-output states. The latter case remains open at intermediate and low positive rates in general.

## Approach

I tried to sum binary testing converses over competing messages and states. In [M] the two states put the signal in different output coordinates. Good decoding on each coordinate separately gives disjoint sets whose Cartesian products let the converse count essentially all message pairs. For general states I instead optimize a single pair's Chernoff exponent over the joint types forced by Ramsey theory.

## Claims

Use bits, $E_-,E_+$ for the two limiting branches in the question, $C>0$, and $S(R)=\max_P\min_i E_{\rm SP}(R,P,W_i)$. At literal $R=0$ there is one message and the exponent is infinite. Below, $0<R<C$.

1. **[proved]** Let $B$ have two distinct strictly positive rows $B_0,B_1$, and put
   $$
   z=\sum_y\sqrt{B_0 B_1},\quad a=-\log((1+z)/2),\quad
   Q=\frac{(\sqrt{B_0}+\sqrt{B_1})^2}{2(1+z)},\quad
   T_x=2^{a/2}\sqrt{B_x Q}.
   $$
   Suppose $D(T_0\|Q)=D(T_1\|Q)=t$. For either permutation $\pi$ of the bits, take
   $$
   W_1(u,v|x)=B_x(u)Q(v),\qquad W_2(u,v|x)=Q(u)B_{\pi(x)}(v).
   $$
   Then $0<t<C$ and
   $$
   E_-=E_+=\max_P\min_i E_r(R,P,W_i)=
   \begin{cases}a-R<S(R)&R<t,\\ S(R)&R\ge t.\end{cases}
   $$
   Single constant-composition codes suffice. This includes [M, (9)–(10)] for every $0<\varepsilon<1/2$, with $t=1-h_2(\sqrt\varepsilon/(\sqrt\varepsilon+\sqrt{1-\varepsilon}))$. There also exist such pairs with distinct capacity-achieving inputs.

2. **[proved]** For any finite family keep the ordered state pairs $(i,j)$ for which $W_i(\cdot|x)$ and $W_j(\cdot|x')$ overlap for **every** $x,x'$. Write $K=\operatorname{conv}\{P\otimes P\}$ over all input laws. Then
   $$
   \lim_{R\downarrow0}E_\pm(R)=
   L:=\max_{J\in K}\min_{(i,j)\ \mathrm{kept}}\max_{0\le s\le1}
   \sum_{x,x'}J(x,x')\left[-\log\sum_y W_i(y|x)^{1-s}W_j(y|x')^s\right].
   $$
   Use common supports at the endpoints and empty minimum $+\infty$. Also $E_+(R)\le L$ at every positive rate.

3. **[proved]** For any finite family of $2\times2$ states let $z$ be the largest row affinity and $0<z<1$. Then
   $$
   E_-(R)\ge\sup_{\rho\ge1}\rho\left[-\log\frac{1+z^{1/\rho}}2-R\right],
   \qquad L=-\tfrac12\log z .
   $$
   The sphere-packing bound is strict near zero and exact throughout a left neighborhood of capacity, even for distinct optimizing inputs. If $z=0$, the exponent is infinite throughout.

## Details

**Common bounds.** For Claim 1 and the mixed or noisy case of Claim 3 discard noiseless states when evaluating sphere packing ($R<1$). For the others there is a common output symbol across rows within each state. Write $D=D(V\|W_i|P)$, $I=I(P,V)$ and minimize over supported rows. Then
$$
\max_P\min_i\min_V\{D+[I-R]_+\}\le E_-\le E_+\le S(R),
\qquad S_i(P,R)=\min_{I\le R}D .
$$
The left side uses all states. Indeed for independent uniform type-class codewords and MMI decoding, conditional on a transmitted joint type with information $I$, the union bound is at most $\min(1,\mathrm{poly}(n)M2^{-nI})$ by counting competing joint types. The type costs at most $2^{-nD}$. Sum over types and select one code minimizing the sum of state errors, approximating $P$ by types. For the converse retain a largest type class (polynomial loss in size and average error), passing to limiting type $P$. For each $I<R$, Fano gives error bounded away from zero under $V$ (block information is bounded by the sum of coordinate informations, at most $n(I+o(1))$ by input concavity), and the normalized log likelihood ratio against $W_i$ concentrates at $D$ by bounded per-letter variance. This gives exponent at most $D$. Mixing toward the common symbol gives strict slack at $I=R$, also proving continuity of $S_i$ for $R>0$ by compactness. Noiseless states have infinite $S_i$ for $H(P)>R$ and zero otherwise, so for the upper bound one can optimize over noisy states alone since a positive minimum requires $H(P)>R$.

Let $G_i(P,\rho)=\min_V(D+\rho I)$. Convex duality gives $S_i=\sup_{\rho\ge0}(G_i-\rho R)$ for noisy states by strict feasibility, and $E_r=\max_{0\le\rho\le1}(G_i-\rho R)$ by minimax. The derivative at one is the information of the minimizer, unique on active rows by strict convexity of $D$.

**Claim 1.** The idle coordinate can be dropped in both minimizations by marginalization and restored independently. For uniform $P$, $G_i(P,1)=a$ with minimizing active rows $T_x$ (permuted as appropriate). Indeed write $I=\min_q\sum_x P(x)D(V_x\|q)$. Minimizing rowwise gives $-2\log\sum_y\sqrt{B_x q}$. The geometric mean of the two affinities is at most their arithmetic mean, at most $2^{-a/2}$ by Cauchy–Schwarz, with equality at $Q$. Thus $T_x$ are normalized, average to $Q$, and $D(T_x\|B_x)=a-t=:d>0$ by the tilt identity. They are distinct, hence $t>0$, and testing $V=B$ gives $C\ge I(\mathrm{uniform},B)\ge a>t$.

For every $P$, testing these same rows gives $G_i(P,\rho)\le d+\rho t$ since the information is at most the average divergence to $Q$. Uniform input gives at least $a-R$ at order one. For $R\ge t$, orders above one contribute at most $a-R$, so if $S(R)>a-R$ every state at an optimizing $P$ achieves its sphere-packing value with orders at most one. Equality at $S(R)=a-R$ is immediate. For $R<t$ uniform input gives strictly larger sphere packing by differentiating at one.

It remains to force $a-R$ for $R<t$. Suppose along a subsequence worst average error is $\le2^{-n(a-R+\eta)}$ for fixed $\eta>0$. Keep at least half the messages with both conditional errors at most four times this bound. On each active coordinate separately, ML on retained messages has average error at most this same bound since the idle coordinate can be simulated. Keep a common subset of at least half again with both ML conditional errors at most four times that last bound, retaining the original ML cells.

For each remaining message $m$ and coordinate $k$ let $B_{km},T_{km}$ denote the corresponding product laws. Intersect its ML cell with the set where
$$
\left|\log(T_{km}/B_{km})-nd\right|\le n^{2/3},\qquad
\left|\log(T_{km}/Q^n)-nt\right|\le n^{2/3}.
$$
These means are independent of the codeword by the equal-divergence hypothesis. The resulting $A_{km}$ has $T_{km}$-mass $1-o(1)$ uniformly by Chebyshev and because the excluded cell error on the typical set costs at most $2^{nd+n^{2/3}}O(2^{-n(a-R+\eta)})=o(1)$. On each rectangle $A_{1m}\times A_{2l}$, $m\ne l$, both state-one likelihood for $m$ and state-two likelihood for $l$ dominate
$2^{-na-2n^{2/3}}T_{1m}\otimes T_{2l}$. Their conditional error contributions sum to at least the integral of this lower bound. All rectangles are disjoint. Summing and dividing by $2M$ gives worst average error at least $2^{-n(a-R+o(1))}$, a contradiction.

For the asymmetric example take a finite law $Q$ on $-1<u<1$ with mean zero and $B_\pm(u)=Q(u)(1\pm u)^2/(1+\mathbb E u^2)$. This recovers exactly the displayed $Q$ and $T_\pm=Q(1\pm u)$. Write $\Delta f=f(u)-f(-u)$ and set
$$
g=\Delta[(1+u)\ln(1+u)],\qquad
h=\Delta[(1+u)^2\ln((1+u)^2/(1+u^2))].
$$
We need $\mathbb E g=0$ for equal $t$ and $\mathbb E h\ne0$ for nonzero derivative of mutual information at uniform input (difference of row divergences to the average row). On $(0,1)$ the functions $u,g,h$ are independent since $g'$ diverges at one while $h'$ stays bounded and $h''$ diverges. Choose three positive points giving an invertible evaluation matrix. Perturb equal masses on their six signed copies by opposite small increments at opposite points, with increment vector orthogonal to the first two rows but not the third. This gives the required law. Strict concavity and a bit swap give distinct maximizers.

**Claim 2.** For a retained state pair and a word pair of type $J$, denote the inner maximum by $c_{ij}(J)$. The product likelihoods $p,q$ have overlap $\sum\min(p,q)=2^{-nc_{ij}(J)+O(n^{2/3})}$ uniformly. The upper bound follows by geometric interpolation. Under the normalized minimizing product $p^{1-s}q^s$ on common support, $\log(q/p)$ has variance $O(n)$ and mean zero at an interior minimum, nonnegative at zero and nonpositive at one. Chebyshev therefore bounds the minimum likelihood below by the unnormalized product times $2^{-n^{2/3}}$ on mass $1-o(1)$, including the one-sided endpoint cases.

Retain half the messages with every state error at most $2|\Theta|$ times worst average error. By [B, Theorem 3] extract a growing subcode with all ordered distinct pair types within $o(1)$ of one another (let the size and precision grow sufficiently slowly). Repeats already force constant error among retained messages. Averaging pair types with replacement changes the average by $o(1)$ and gives a member of $K$, the average of column-frequency tensor squares. Each pair's two conditional errors under any two states sum to at least their overlap. Continuity of the finitely many $c_{ij}$ now gives the upper bound.

Conversely, for a nonempty retained set approximate an optimizing $J$ by mixing in a little uniform product, obtaining full support. Realize this mixture of tensor squares by allocating coordinate blocks in its finite convex proportions, drawing letters independently with each block's law for every message. For any fixed sufficiently small tolerance, Hoeffding and a union bound over $M^2$ pairs ensure all distinct pair types approximate the mixture within tolerance for all sufficiently small positive rates. Every discarded state pair then has disjoint product supports on distinct words. Decode by maximizing likelihood over messages and states. Each wrong competitor costs at most its overlap with the true likelihood, so the union costs at most $M|\Theta|2^{-n(L-\delta)}$ with approximation loss $\delta$ tending to zero as mixing and tolerance vanish. If no pair is kept, start from the uniform product alone and use disjointness directly to get zero error.

**Claim 3.** Use even length (ignore one use if needed), half-weight words and maximize absolute deviation of Hamming distance to the output from half length. Under a given state orient the output so bit one is more probable under input one. Among equal weights, likelihood then decreases with distance, also by continuity for zero entries. A competitor can win only if it or its complement is at least as close as the true word. Thus the pair cost is at most $z^d+z^{n-d}$ at distance $d$ (use the employed length). Indeed on each likelihood comparison event the true likelihood is bounded by the geometric mean, which sums to the row affinity raised to the corresponding distance. For $2M$ independent uniform half-weight words the expected row sum of $z^{d/\rho}+z^{(n-d)/\rho}$ is at most $\mathrm{poly}(n)M((1+z^{1/\rho})/2)^n$ by conditioning a uniform competitor on weight. Keep the better half of a realization with at most mean average, and raise row sums to power $\rho$ to bound errors. This proves the bound, extending [M, §V]. With all states noiseless up to permutation simply avoid complementary pairs.

Letting $\rho\to\infty$ after $R\downarrow0$ gives $-\frac12\log z$. The same-state term for a worst row affinity in Claim 2 has optimal tilt $1/2$ by symmetry of $J$, and disagreement mass at most $1/2$. This proves equality. Uniform-input sphere packing tends to $-\log z$ after minimizing over states, by compactness and minimizing average divergence over identical auxiliary rows at $I=0$.

Finally take any sequence $R\uparrow C$ and sphere-packing optimizers converging along a subsequence to $P_*$. Positivity forces $P_*$ capacity achieving, with full support. The bound tends to zero by continuity on noisy states. At least one noisy state is active because noisy states have information strictly below $H(P_*)$ by row overlap, so noiseless states are slack. States with $I(P_*,W_i)>C$ have random-coding exponent bounded away from zero. For each active noisy state $G_i'(P_*,1)<C$ (derivative in $\rho$). Indeed mixing its rows slightly toward a common supported symbol decreases information at least linearly by convexity while divergence grows quadratically. Thus $G_i(P_*,1)<C$ and concavity bounds the derivative by this value. The derivative is continuous there by uniqueness, so eventually orders up to one suffice on every active state. This proves high-rate equality by contradiction along any putative sequence of failures.

## Verification

First attempt, no earlier filename under this problem. The problem is open with `lean_status: pending` and no frozen statement. I checked the written worst-state average-error definition only. I rechecked the rectangle count after expurgation, tilt endpoint signs, and the one-message convention. No numerical computation, independent review or Lean verification.

## Dead ends

For arbitrary channels, pairwise testing alone loses the factor $M$ in the rectangle converse because different competitors can use the same outputs. Conversely applying the individual expurgated exponents to arbitrary unknown states fails already in Claim 1 for a BSC active coordinate, since $-\frac12\log z>a$ for $0<z<1$. Claim 1 has a product output, so it leaves the all-rate $2\times2$ pair question open, including BSC plus Z.

## References

- [M] S. A. Moeini, M. Dalai and A. Guillén i Fàbregas, [The Expurgated Error Exponent is Not Universally Achievable](https://arxiv.org/pdf/2603.01736), checked Theorems 1–2, (9)–(34) and §V. Their single-output obstruction gives $-\log((1-\varepsilon)/2)$ for the example. Claim 1 replaces that ceiling with the exact curve, strictly smaller throughout for $0<\varepsilon<1/2$.
- [B] M. Bondaschi, A. Guillén i Fàbregas and M. Dalai, [Mismatched Decoding Reliability Function at Zero Rate](https://arxiv.org/pdf/2101.10238), checked §IV, Lemma 4 and Theorem 3 for ordered pair extraction.
- Related local arguments inspected in `../dmc-zero-rate-error-exponent/2026-12-02-codex-solve-wave2.md` (overlaps), `2026-12-03-codex-attack-dmc-zero-rate.md` (fixed-type duality), `2026-12-03-codex-scheduled.md` and `2026-12-12-codex-serial-r1.md` (reverse union bounds), and `../z-channel-reliability-function/2026-12-12-codex-new-r1-d.md` (single-state Z converse).
- Web searches included “compound channel reliability function orthogonal component channels”, “compound channels zero-rate expurgated exponents”, and “Moeini universal decoding binary input binary output MMI 2026”. I found no matching full curve or general compound $0^+$ formula in the sources checked. No priority claim.
