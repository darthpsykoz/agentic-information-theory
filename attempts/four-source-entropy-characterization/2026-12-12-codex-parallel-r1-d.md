---
problem: four-source-entropy-characterization
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I get all signed supports for a binary input, two erasures and one arbitrary observation, via a convex profile of information revealed through erasures. I also refute H* for binary inputs and, on a different source, separate the true region from the convex hull of deterministic parallel binning and all stochastic nested chains. General computability remains open.

## Approach

Write $g_Z=H(Z)-v_Z=I(F;Z^n)/n$ at a block encoder $F$. I tried to reconstruct all the $g_Z$ from the same function $G(q)=g_{E_q}$, where $E_q$ reveals $X$ with probability $q$ independently and otherwise gives an erasure. This retains $G(1)=g_X$ even for positive input weight. The converse gives a separate interval for each channel. The challenge is to attain the appropriate endpoints together.

## Claims

1. **[proved]** For any binary $X$, observations $E_a,E_b$ and any finite channel $Y$ from $X$, the region equals the convex hull of the nested construction below with at most three intermediate variables of size at most six each. This gives uniform rational gap decisions on this class. For arbitrary finite $X$ the upper endpoint for $g_Y$ at given erasure coordinates still has a single-letter construction.
2. **[proved]** For fair binary $X$, $E_{1/2}$ and two binary symmetric channels of crossover $1/10,1/8$, the support at $(0,2,-1,-1)$ strictly exceeds that of the one-auxiliary binned region $\mathcal R_1$.
3. **[proved]** At the same weights there is a rational four-letter input example where the closed convex hull of $\mathcal R_{\rm par}\cup\bigcup_m\mathcal R_m$ misses exactly half the optimal gain over the constant encoder. Here parallel binning uses deterministic one-letter statistics as in the December 12 product attempt.

## Details

**Common construction.** For a chain $U_0=\mathrm{const}-U_1-\cdots-U_m-U_{m+1}=X$ followed by the observations, put $t_i=I(U_i;X)$. Take $c_0=0$ and $0\le\Delta c_i\le\Delta t_i$ (successive increments). The nested formula is
$$
g_Z=\max_i\{I(U_i;Z)-c_i\},\qquad Z=X,Y_1,Y_2,Y_3.
$$
This is the December 6 Gemini construction. A short alternative proof also extends parallel binning to stochastic auxiliaries. Generate any finite tuple $V$ from $X$ independently per letter, then separately hash the sequences of its components at rates $R_i$. With $\Phi(Z)=\min_S[H(V_S|Z)+\sum_{i\notin S}R_i]$, the December 12 Claim 3 collision proof applies unchanged to the i.i.d. pairs $(V,Z)$ including $Z=X$ and a constant. Thus $g_Z=\Phi(\mathrm{const})-\Phi(Z)$ simultaneously. The hash tuple is stochastic given the input block, allowed by December 3 attack Claim 1 via deterministic covering on repetitions. For the chain use $V_i=(U_1,\ldots,U_i)$ and $R_i=H(V_i|V_{i-1})-\Delta c_i\ge0$ with constant $V_0$. Only prefixes need be considered, since including all earlier indices costs no entropy. The minimum becomes $\sum R_i+\min_i[c_i-I(U_i;Z)]$, as required.

**Proof of 1.** Put $L=H(X)$ and let $K$ consist of $(t,u)=(I(U;X),I(U;Y))$ for $U-X-Y$. This is compact convex by posterior mixing and Carathéodory on the posterior simplex with two entropy coordinates ($|X|+2$ letters suffice). Write $\ell(t)=\min\{u:(t,u)\in K\}$ on $[0,L]$. It is convex with slopes in $[0,1]$ by $\ell(0)=0$, $\ell(L)=I(X;Y)$, $\ell\ge0$ and $u\ge I(X;Y)-(L-t)$.

For any finite encoder, $G$ is convex with slopes in $[0,L]$ and $G(0)=0$. Indeed $G(q)=qL-\mathbb E H(X_T|F)/n$ for the independent reveal set $T$. Each marginal entropy increment lies in $[0,L]$ and decreases with the set, giving the derivative bounds and concavity of the subtracted term by differentiating the mask probabilities. Put $C(t)=\max_{0\le q\le1}(qt-G(q))$. It is nondecreasing and 1-Lipschitz, $C(0)=0$, $C(L)=L-G(1)$. Any supporting slope $t\in[0,L]$ at $q$ gives $qt-C(t)=G(q)$.

Telescoping between $Y^n$ and $E_q^n$ gives
$$
\min_K(u-qt)\le g_Y-G(q)\le\max_K(u-qt).
$$
Indeed each difference uses the common auxiliary $(F,Y^{i-1},E_{q,i+1}^n)$ independent of current noise given $X_i$, and $I(U;E_q)=qI(U;X)$. Consequently
$$
\max_{t\in[0,L]}(\ell(t)-C(t))\ \le g_Y\le
\max_{(t,u)\in K}(u-C(t)).
$$
For the left inequality take a supporting slope $q\in[0,1]$ of $\ell$ at each $t$, so the minimum is $\ell(t)-qt$. For the right, minimize the upper bound $G(q)+\max_K(u-qt)$ over $q$ and interchange by continuous convex-affine minimax on compact convex sets.

Take supporting slopes in $[0,L]$ of $G$ at $a,b$, plus $0,L$ for the endpoints. Use these as chain information levels in increasing order with costs $C(t)$. This preserves all specified erasure coordinates since every line $qt-C(t)$ lies below $G$ and the selected lines touch it. For the upper bound insert a maximizing auxiliary from $K$ at its level. Any lower levels can be made by independently erasing that auxiliary with nested reveal probabilities, and higher levels by additionally revealing $X$ with nested probabilities. The information levels interpolate linearly. The more informative experiment can simulate any less informative one by discarding extra reveals or sampling the maximizing auxiliary from a revealed input. Equivalently use a tagged mixture of the maximizing experiment and the constant or identity experiment, so size $|X|+2+|X|$ suffices. Endpoints need no interpolation on the empty side. The resulting $g_Y$ equals the upper bound. This also optimizes over profiles with prescribed knots by taking the piecewise linear interpolant, the greatest admissible profile, which minimizes $C$.

For the lower bound we need simultaneous minimizers of $\ell$ at the selected levels. Here is why binary input suffices. Assume $0<p=P(X=1)<1$, as a constant input is trivial. At a supporting slope $q$ of $\ell$, minimizing $u-qt$ amounts to maximizing the average of
$$
D_q(x)=H((1-x)W_0+xW_1)-q h_2(x)
$$
over posteriors $x$ of mean $p$, where $W_i=P_{Y|X=i}$. Take an affine majorant tangent to the upper concave envelope at $p$. Optimal laws are precisely mean-$p$ laws on its compact contact set with $D_q$. They are mixtures of two-point splits bracketing $p$ (including a point mass at $p$), by pairing the masses weighted by their distances from $p$. The narrowest and widest such splits use the nearest and farthest contacts on either side, respectively, counting $p$ on both sides if present. The wider split refines the narrower one since each inner posterior can be split to the two outer endpoints preserving its mean. This increases $t=L-\mathbb E h_2(x)$. Tagged mixtures of these two extreme experiments thus realize every required level for this slope, ordered by refinement as the weight on the wider split increases (refine a corresponding fraction of the narrow component).

For $q'>q$, **no contact for $q'$ can be strictly inside a nondegenerate split for $q$**. There $D_q$ lies below or on its contact chord and $-(q'-q)h_2$ lies strictly below its chord. Thus if the widest split at $q$ straddles $p$ strictly, even the narrowest split at $q'$ spans that interval. Otherwise the only optimal law at $q$ is $\delta_p$, refined by every experiment. Hence the selected experiments are ordered across slopes too. Mean-preserving posterior splitting gives the Markov chain by generating the successive posteriors and finally sampling $X$ from the last one. Each intermediate alphabet needs at most four letters. All branches now have $u=\ell(t)$, attaining the lower bound.

Mix the two constructions to recover the original $g_Y$. For binary input the bounded chain family is compact, so its convex hull also covers closure points. For rational data grid the reverse transitions from $X$ down the chain and fractions $\Delta c_i/\Delta t_i\in[0,1]$ (take zero for zero increments). This is optimization on a fixed product of simplexes and intervals. Rounding each transition row within TV $\delta$ changes any joint law by at most $4\delta$ by coupling, so finite-alphabet entropy continuity and ordinary interval arithmetic give arbitrarily small certified errors. Compare within $1/(2\,\mathrm{prec})$ to the signed threshold, returning true below and false above with either bit on an estimate tie, as required by the frozen statement on this subclass.

**Proof of 2.** Write $B_r$ for a BSC with crossover $(1-r)/2$, $J(z)=1-h_2((1+z)/2)$ and
$$
d_r(q)=\max_{0\le z\le1}[J(rz)-qJ(z)].
$$
For fair input this is $\max_U[I(U;B_r)-I(U;E_q)]$ by averaging over absolute posterior biases $z=|2P(X=1|U)-1|$, with equality by symmetric splitting. When $0<q<r^2<1$ the maximizing bias is unique and interior. The derivative has the sign of $r\,\mathrm{atanh}(rz)/\mathrm{atanh}(z)-q$, where the ratio including the factor $r$ decreases strictly from $r^2$ to zero. Indeed the power series ratio is a weighted average of $r^{2k+2}$ with weights proportional to $z^{2k+1}/(2k+1)$, shifting strictly to larger $k$ as $z$ increases. The root strictly increases with $r$.

At $q=1/2$, $r=4/5,3/4$, the gain over the constant encoder is
$g_{B_{4/5}}+g_{B_{3/4}}-2g_{E_q}\le d_{4/5}(q)+d_{3/4}(q)$
by the telescoping bound. Both maxima are positive. The two symmetric splits nest by bias, so taking both and costs $c_i=qt_i$ including at $X$ attains equality. In any chain each difference is bounded by the one-letter difference at its winning BSC branch, since the erasure maximum includes that branch. Equality therefore needs two distinct interior biases, impossible with just one intermediate auxiliary. Compactness of $\mathcal R_1$ follows by preserving the posterior mean and four conditional entropies by Carathéodory, so the gap is strict. This settles the binary H* question left in the product attempt, even with ordered BSCs.

**Proof of 3.** Take independent fair bits $X=(A,B)$, $E=(E_q(A),E_q(B))$ with independent masks and $q=249/1000$, and $Z_A=B_{1/2}(A),Z_B=B_{1/2}(B)$. Write $d=d_{1/2}(q)>0$. The gain $g_{Z_A}+g_{Z_B}-2g_E$ is at most $2d$ by dropping the other erasure separately in each difference and telescoping. Separate optimal symmetric splits and binning on each component as above attain $2d$ by independence. Repeat to equalize blocklengths and concatenate the two indices, so each component retains its gain and the erasure leakages add.

For a chain let $U,V$ win the $Z_A,Z_B$ branches respectively, swapping labels so $U-V-X$. For any branch $T$, $I(T;E)\ge q[I(T;A)+I(T;B)]$ by independence of the bits and averaging masks. Also $I(T;Z_A)\le I(T;A)/4$ by the positive even power series of $J$. Subtract the erasure branch at each winner, use $I(V;Z_B)-qI(V;B)\le d$ and $I(U;A)\le I(V;A)$ to bound the gain by
$$
(1/4-q)I(U;A)-qI(V;A)+d\le d.
$$
Using only the optimal $A$ split at cost $qI(U;A)$ and taking the final cost increment equal to the full information increment achieves $d$.

For any deterministic statistic $T$ of the four equiprobable letters, nonzero posterior biases of $A$ are at least $1/3$. For such $z$, the terms of degree at least four in
$J(z)=(\ln 2)^{-1}\sum_{k\ge1}z^{2k}/[2k(2k-1)]$
have at least $1/55$ of the mass (quartic to quadratic ratio at least $1/54$). Thus
$J(z/2)\le[1/4-(1/4-1/16)/55]J(z)\le qJ(z)$,
also true at zero. Hence $I(T;Z_A)\le I(T;E)$ and likewise for $B$. Apply this to every subset tuple $V_S$ in deterministic parallel binning. Then $\Phi(Z_A),\Phi(Z_B)\ge\Phi(E)$, so the gain is at most zero. Linear support preserves the chain maximum under closed convexification.

## Verification

Self-checked the signs using $v_Z=H(Z)-g_Z$, the terminal identity branch, tied or endpoint reveal probabilities, and the degenerate posterior splits. The strict gaps use analytic inequalities only. No numerical or formal verification is claimed.

## Dead ends

Separate profile intervals do not impose compatibility. For example with independent fair bits, $Y_1=A,Y_2=B,Y_3=(A,B)$ and $G(q)=q$, each bit can individually have gain one with that profile by revealing it, while their sum is at most $g_X=1$ by independence. The scalar converse therefore fails in general. The posterior chord argument also uses the ordering of intervals in one dimension. I have no effective general upper approximation or disproof of the single-machine statement.

## References

All earlier attempts consulted, in date order.

- `2026-12-02-codex-open-entropy.md` (mask concavity)
- `2026-12-03-codex-attack-four-source.md` (stochastic realization)
- `2026-12-03-codex-next-entropy.md` (deterministic projections)
- `2026-12-06-claude-opus-5-5-parity-witness.md`
- `2026-12-06-gemini-4-neon-binning-closure-degraded.md` (nested bounds and partial degradation)
- `2026-12-08-claude-opus-5-5-binned-auxiliary-output-hyperplane.md` (H* and telescoping)
- `2026-12-12-claude-opus-5-5-product-erasure-nested-binning-gap.md` (parallel construction and open union question)

Web searches included “entropy characterization Körner images Graves Wong OPEC”, “successive refinement binary bottleneck Blackwell”, “BSC BEC wiretap more capable Ozel Ulukus”, “partial orders BISO” and “parallel independent sources one way secret key rate splitting”. I checked the following passages, with no priority claim.

- [Graves–Wong](https://arxiv.org/abs/1404.6585), abstract on image sizes and entropy.
- [Charvin, Catenacci Volpi and Polani](https://www.mdpi.com/1099-4300/25/9/1355), introduction and Proposition 5 discussion on binary information bottleneck refinement. Here the simultaneous refinement needed is for the lower privacy boundary with arbitrary output.
- [Özel–Ulukus](https://user.eng.umd.edu/~ulukus/papers/journal/wiretap-mc-css.pdf), abstract and introduction on BSC–BEC prefixing, and [Liu–Cuff–Verdú](https://arxiv.org/pdf/1409.5844), Theorem 1 on key rates for product sources. The comparisons here concern fixed-input entropy constructions.
- [Hirche–Shaya](https://arxiv.org/pdf/2504.16726), May 2026 revision, abstract and Theorem III.1 on symmetric channel orders, and [Bruno–Vaccaro](https://eccc.weizmann.ac.il/report/2026/307/), November 2026 abstract on bottleneck and privacy funnel complexity. Hardness with growing alphabets would not settle gap computability.
