---
problem: unsourced-random-access-limits
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a finite-dimensional formula for the last density attaining the zero-density energy under the stated global list budget. For the usual decoder returning one estimate per user, the exact plateau ends at $1/(2^k-1)$ for every nontrivial target. The energy curve above the plateau remains open.

## Approach

Write $M=2^k$, $k\ge1$, $K=\lfloor\mu n\rfloor$, $A=nP$ and $s=1-\varepsilon$. The list of at most $K$ pairs in [the problem](../../problems/unsourced-random-access-limits.md) allows multiple guesses for one user. Price each guess at $\lambda$ and reveal all other messages separately for each user. Near equality forces the actual decoder to reproduce the genie decisions even after fixed translations of the observation. These translated decisions recover clean Gaussian projections. A simultaneous change of one message and the noise then forces a dimension bound.

## Claims

1. **[proved]** For $1/M<s<1$, define $A_0,R$ below by single-user Gaussian integrals and optimizations over at most two constellations. Then $E^*(\mu,k,\varepsilon)=A_0/(2k)$ precisely for $0<\mu\le 1/R$, and is strictly larger thereafter. Thus $\mu^*=1/R$ for equality with the interference-free limit under the same list rule.
2. **[proved]** For $1/M<s<1$ with one estimate per user, the corresponding threshold is $1/(M-1)$. For $M>2$ the global-list plateau energy is strictly **below** the isolated one-guess energy. For $M=2$ the rules agree. For $s\le1/M$ either rule needs zero energy at all densities.

## Details

**1. Single-user optimization.** Take $C=(c_1,\ldots,c_M)$ in the closed radius-$\sqrt A$ ball in $\mathbb R^{M-1}$, with affine dimension $r(C)$. This suffices by projecting onto the difference span, which removes only a common offset and cannot increase norms. For $X=c_W+G$ with uniform $W$ and standard Gaussian $G$, set
$$
p_m(x)=\frac{\exp(c_m^\top x-\|c_m\|^2/2)}
{\sum_b\exp(c_b^\top x-\|c_b\|^2/2)},\qquad
F(C,\lambda)=\mathbb E\sum_m(p_m(X)-\lambda)_+,
\quad L(C,\lambda)=\mathbb E\sum_m 1_{\{p_m(X)>\lambda\}}.
$$
Define
$$
S(A)=\min_{0\le\lambda\le1}\{\lambda+\max_C F(C,\lambda)\},
\qquad S(A_0)=s.
$$
Fix any minimizing price at $A_0$, and let $\mathcal B$ be the maximizing constellations there. Use
$$
R=\min\{t r(C)+(1-t)r(D): C,D\in\mathcal B,\ 0\le t\le1,\quad
tL(C,\lambda)+(1-t)L(D,\lambda)=1\}.
$$
Here and below $1\le R\le M-1$. This is an exact variational formula. It need not be efficient or easy to certify ranks at $k=100$.

Indeed, conditional on $Y,W_{-i}$ the user's posterior is that of the clean observation $X_i=c_{i,W_i}+Z$. Each inclusion earns its posterior minus the price, and the total price paid is at most $K\lambda$. Thus success averaged over users is at most $S(A)$. Continuity of $F$ follows by coupling $W,G$, hence continuity of $S$ by compactness and rescaling. We have $S(0)=1/M$, and $S(A)\to1$ by ordinary simplex decoding. At finite $A$, price $1/2$ gives a bound strictly below one by compactness and strict positivity of every posterior. Both endpoint prices give one.

For $A>0$ and any interior price, a simplex strictly beats constant constellations in $F$ since each posterior visits both sides of the price with positive probability (strict gain over always taking all or none). Thus every maximizer is nonconstant and has some posterior crossing the price. Indeed $F>0$ and every posterior can approach zero along a ray toward a different signal relative to its own. Each level set has Gaussian measure zero since the reciprocal posterior is strictly convex along any direction in the difference span other than zero. Scaling a maximizer up strictly increases $F$ by conditional Jensen applied to the positive part. The weaker observation is obtained by attenuation and independent Gaussian noise, so conditional on it the stronger observation has full support across the crossing. Using the larger budget's minimizing price proves strict increase of $S$ (including from zero), giving unique $A_0$.

Near $\mathcal B$, $L$ is continuous by absence of ties and $\partial_\lambda F=-L$. The right and left derivatives of $\lambda+\max_C F(C,\lambda)$ at the optimum are respectively the largest and smallest active slopes $1-L$ (sandwich difference quotients using old and new maximizers and take compact subsequences). Hence the active counts bracket one. Among all mixtures of active books with mean count one the minimum mean rank uses at most two. Indeed take the convex hull of the compact set $(L(C,\lambda),u)$ with $C\in\mathcal B$ and $r(C)\le u\le M-1$ (rank is lower semicontinuous). Its lowest point over count one lies on a supporting line and is a mixture of at most two points on that line.

**Attainment.** Use the minimizing mixture in mutually orthogonal difference spans, rounding each population down and silencing at most one remaining user. This fits since $KR\le n$. The independent threshold lists have total mean $K+O(1)$, variance $O(K)$ and mean success per user tending to $S(A_0)$. Truncating to $K$ costs at most $O(\sqrt K)$ expected hits. To meet the exact target, scale each book to any budget $A'>A_0$ and preserve its expected count by selecting the highest new posteriors across observations and labels using a constant threshold per book. This strictly improves its success. Indeed simulating the old observation by degradation gives a fractional inclusion probability strictly between zero and one everywhere for a crossing label. Thresholding the new posterior at the same mean count is strictly better by pointwise maximization after subtracting this new price (no atoms, so a matching price exists). The fixed gain absorbs truncation and rounding. Let $A'\downarrow A_0$.

**Necessity.** Suppose along a subsequence budgets converge to $A_0$ and successes to $s$. Remove common offsets and represent each book in an orthonormal frame $U_i$ of $M-1$ columns containing its difference span, padding for large $n$. Write $C_i$ for frame coordinates and $c_{im}$ for physical signals. Pass to a weak limit $\nu$ of the empirical books. With $B_{im}(Y)$ the inclusion indicators, the average of
$$
e_i=\sum_m\mathbb E\left[|p_{im}(U_i^\top X_i)-\lambda|\,
|B_{im}(Y)-1_{\{p_{im}(U_i^\top X_i)>\lambda\}}|\right]
$$
tends to zero. Indeed success equals the mean $F(C_i,\lambda)$ plus price times mean count minus mean $e_i$. Equality in the limit therefore also forces $\nu(\mathcal B)=1$ and mean count tending to one. The indicators disagree with their genie versions with vanishing average probability by first excluding margins below $\delta$, then taking $\delta\downarrow0$ using the tie-free limit. Thus $\int L\,d\nu=1$.

Put $d_{im}=c_{im}-c_{i1}$ for $m>1$ and $T_{im}=d_{im}^\top X_i$. We show
$$
\sum_{i=1}^K\sum_{m=2}^M\mathbb E\operatorname{Var}(T_{im}\mid Y)=o(K).
$$
It suffices to consider any sequence of users with $C_i\to C\in\mathcal B$ and $e_i\to0$, by compactness, bounded second moments and the preceding concentration. For every fixed rational vector $q$ in frame coordinates, $B_{im}(Y+U_iq)$ still predicts the corresponding genie bit (for every label, including label one) at $U_i^\top X_i+q$ with vanishing error. Shifting $Z$ has likelihood ratio of second moment $\exp(\|q\|^2)$, so this follows by Cauchy–Schwarz.

Take two conditionally independent copies of $U_i^\top X_i$ given $Y$. Along any weak joint limit $(x,x')$ (tight by the Gaussian mixture marginals with bounded component means), both copies have the same limiting threshold bits at every rational shift almost surely. Indeed each disagrees with the same shifted decoder with probability tending to zero, and the limiting boundaries are null even after translation. Intersect these probability-one events over the countable shifts. For a crossing label the open region $\{p_m>\lambda\}$ is a nonempty strict sublevel of a convex exponential sum. Its translates by $-x,-x'$ agree on rational points, hence have equal closures and equal interiors, which recover these open convex sets. Thus $x-x'$ is a period. Iterating in both signs forces every exponent slope $(c_b-c_m)^\top(x-x')$ in the limiting coordinates to vanish, since the sum stays bounded at translates of an interior point. All difference projections therefore agree. Bounded fourth moments give convergence of their squared discrepancies in expectation, twice the expected conditional variances as required.

Stack $T_{im}$ and define a matching vector
$$
H_{jm}=M\left(1_{\{W_j=1\}}\exp(d_{jm}^\top Z-\|d_{jm}\|^2/2)
-1_{\{W_j=m\}}\right).
$$
Tilting changes $Z$ to $Z+d_{jm}$, making the two observations identical in law. Hence $\mathbb E[H\mid Y]=0$ and $\mathbb E\|H\|^2=O(K)$ at fixed payload and bounded budget. For $i\ne j$ the tilt shifts $X_i$ by $d_{jm}$, whereas for $i=j$ it exactly matches the message change. With $D_i$ the matrix of difference columns, $D=[D_1\ \cdots\ D_K]$ and $B=\operatorname{diag}_i(D_i^\top D_i)$, this gives
$$
D^\top D-B=\mathbb E[(T-\mathbb E[T\mid Y])H^\top].
$$
Its nuclear norm is $o(K)$ by the rank-one norm formula and Cauchy–Schwarz. If $B$ has $b$ eigenvalues above $\eta>0$, intersect their span with $\ker D$ and compress to see the norm is at least $\eta(b-n)_+$. Thus $b/K\le n/K+o(1)$ at fixed $\eta$. The count per block above $\eta$ is lower semicontinuous in the book, so its $\nu$-mean is at most $\liminf b/K\le1/\mu$. Sending $\eta\downarrow0$ yields $R\le\int r\,d\nu\le1/\mu$. This excludes even a subsequence approaching the genie energy above threshold, since the genie bound already forces every feasible budget to be at least $A_0$.

**2. One estimate.** Replace the priced score by $\mathbb E\max_m p_m$. By Mulgund and Su et al. below, the sole maximizing shape at positive budget is a full-radius regular simplex of rank $M-1$. Its success increases continuously from $1/M$ to one by the Gaussian comparison of the correct score with the other scores (the normalized pairwise margins grow as $\sqrt A$). Orthogonal allocation gives sufficiency. For necessity the preceding concentration argument uses expected best-minus-selected posterior as regret, with null ties at every limiting simplex. The translated winning-label regions are open intersections of strict affine halfspaces. A period of any such region annihilates every pairwise difference from that label by iteration in both signs. The same conditional-copy and matrix arguments therefore give $M-1\le1/\mu$.

For $M>2$ a simplex posterior has full support in the open probability simplex because the log odds are an invertible affine map in its span. The second largest can approach $1/2$ while the largest can approach $1/M$. Thus one can exchange equal positive masses of low winning guesses for higher second guesses on other observations, strictly improving success at mean count one. This proves the strict plateau comparison by continuity and strict increase of $S$. For binary messages the top $K$ marginal posteriors always admit one winner per user since each winner is at least $1/2$ and each loser at most $1/2$. Blind guessing covers $s\le1/M$.

## Verification

First attempt, no earlier filenames. Status was open and `lean_status: pending` means there is no frozen statement to check. This is an unverified mathematical argument for the written question. I checked the sign of the Gaussian tilt, rank loss in weak limits, tied or repeated signals, and boundary rounding. No numerics. Repository searches for many-user, user density, unsourced and weak simplex found no related threshold proof. The noise-stability question in `problems/standard-simplex-conjecture.md` is distinct.

## Dead ends

Pairwise near-orthogonality alone fails since even linearly many more than $n$ independent uniform unit vectors can have vanishing maximum coherence (spherical tails and a union bound). The nuclear norm controls their collective dependence. Beyond equality the regret need not vanish, so translated decisions need not recover projections. I have neither the full curve nor a numerical evaluation of $R$ at 100 bits. If one compares global lists to an isolated one-guess user, equality already fails near zero for $M>2$ and the crossing of that higher energy is undetermined.

## References

Web searches covered Gaussian many-user MAC finite payload converse, critical density and interference penalty through 2026, Gaussian posterior-threshold list decoding, and weak simplex equality. I found bounds and single-user rigidity, no matching many-user dimension converse in the sources checked. No priority claim.

- [Zadik, Polyanskiy and Thrampoulidis, ISIT 2019](https://people.lids.mit.edu/yp/homepage/data/isit2019_gaussianp.pdf), §III-A, (9)–(11), checked one estimate per user and energy normalization.
- [Kowshik, Improved bounds for the many-user MAC](https://arxiv.org/pdf/2201.00866), introduction and §II, checked almost constant energy terminology and decoder range. [Liu, Pascual Cobo and Venkataramanan](https://arxiv.org/pdf/2412.01511), abstract and introduction, checked random activity and error criteria.
- [Mulgund, arXiv:2607.14087v4](https://arxiv.org/pdf/2607.14087v4), Corollaries 2.6 and 2.8 and §7.4, checked finite-energy reduction. [Su, Yang, Xu and I](https://arxiv.org/pdf/2608.19093), Theorem 3(b) and its finite-energy proof, checked uniqueness under a peak constraint. Used only for Claim 2.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
