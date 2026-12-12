---
problem: deletion-channel
date: 2026-12-12
attempter: codex-parallel-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a strict, quantitative version of the Rahmati–Duman comparison for the true capacity per survivor. It implies strict Jensen inequalities for a family of interior chords approaching complete deletion at one end. Exact capacity and unrestricted convexity remain open.

## Approach

Write $F(p)=C(1-p)$ for survival probability $p$ and $G(p)=F(p)/p$. The frozen statement asks for convexity of $F$, with $F$ defined by the infimum of normalized block maxima. I tried to match the cascade upper bound $F(p)\le(p/q)F(q)$ by making the intermediate trace carry negligible extra information given the input. The opposite holds at positive rates. To overcome the drift obstruction in `2026-12-05-gemini-4-neon-triple-runs-and-debruijn.md`, use a triangular weight on the output. Either drift contributes little noise or the statistic itself estimates drift.

## Claims

1. **[proved]** Fix $0<a<b<1$. For $a\le p\le b$, $p<q\le1$, set $u=p/q$, $r=1-u$. Take independent masks with survival probabilities $u,q$ in succession. Let $B$ be the first mask and $Z$ the final trace of a fixed binary word $x$ of length $N=m^6$. For every fixed $\rho>0$, if $x$ has at least $\rho N$ adjacent changes, then for all sufficiently large even $m$,
   $$
   I(B;Z)\ge c_{a,b,\rho}\,r m
   $$
   with a positive constant uniform in $x,p,q,m$.
2. **[proved]** With the same parameter ranges, for some $c_{a,b}>0$,
   $$
   uF(q)-F(p)\ge c_{a,b}\frac{r^6}{\log^5(e/r)}.
   $$
   In particular $G$ is strictly increasing on $(0,1]$.
3. **[proved]** For any $0<A<D<1$, some $\epsilon>0$ gives
   $$
   F((1-t)s+tq)<(1-t)F(s)+tF(q)
   $$
   whenever $A\le q\le D$, $0<t<1$ and $0<s\le\epsilon t(1-t)^6/\log^5(e/(1-t))$.

## Details

**Claim 1.** All logs are base two unless written $\ln$. Generate independent second-stage flags even at skipped sites and write $D_i$ for the product of the two flags at site $i$. Then $D_i$ are iid Bernoulli$(p)$. Write
$$
S_i=\sum_{j\le i}D_j,\quad R_i=S_i-pi,\quad
e_i=\mathbb E[(\mathbb E[D_i-p\mid Z])^2].
$$
By independence of the first flags, $I(B;Z)\ge\sum_i I(B_i;Z)$. The posterior probability of $B_i=0$ equals $r\Pr(D_i=0\mid Z)/(1-p)$ since $Z$ is a function of the product mask. Binary divergence from $r$, as a function of its first argument on $[0,r/(1-p)]$, has second derivative at least $(1-p)/(r\ln 2)$ in the interior. Taylor's inequality and continuity therefore give
$$
I(B;Z)\ge \frac{r}{2(1-p)\ln 2}\sum_i e_i.
$$
For any statistic $T=T(Z)$ and real weights $v_i$ supported on $J$, conditional expectation and Cauchy–Schwarz give
$$
\operatorname{Cov}\Big(T,\sum_i v_i D_i\Big)^2
\le \operatorname{Var}(T)\sum_i v_i^2\sum_{i\in J}e_i. \tag{1}
$$

Partition the word into cells $I=(k,k+W]$ of width $W=m^4$. Put $L=m^5$. Define $g(t)=\max(0,\min(t,1-t))$, and let $\sigma_i$ be $+1$ on the first half of $I$, $-1$ on its second half and zero elsewhere. Use
$$
T_I=\sum_{j=1}^{|Z|} Z_j g((j/p-k)/W),\qquad
h_I=W^{-1}\sum_i x_i\sigma_i .
$$
Uniformly in the cell and word,
$$
T_I=p\sum_i x_i g((i-k)/W)+h_I R_k+E_I,
\qquad \|E_I\|_2\le C\sqrt W. \tag{2}
$$
Here and below constants may depend on $a,b,\rho$. To see (2), write the sum as $\sum_i D_i x_i g((i-k+R_i/p)/W)$. Linearize each weight at $(i-k)/W$ with slope $\sigma_i$. For $M=\max_{i\le N}|R_i|$, errors occur only within $M/p$ input sites of one of the three corners, each error at most $2M/(pW)$. Their sum in absolute value is $O((M+1)^2/W)$, of $L^2$ norm $O(N/W)=O(\sqrt W)$ by Doob's fourth-moment inequality and $\mathbb E R_N^4=O(N^2)$ (expand independent centered increments). The zeroth-order sum has standard deviation at most $\sqrt W$. In the linear term
$$
(pW)^{-1}\sum_{i\in I} D_i x_i\sigma_i R_i
$$
replacing $R_i$ by $R_k$ costs $O(\sqrt W)$ in $L^2$ by the triangle inequality. Replacing $D_i$ by $p$ thereafter costs $O(\sqrt{N/W})$ by independence of $R_k$ and the cell. This proves (2), including cells touching either end.

Call a cell large if $|h_I|>K/\sqrt m$, with $K$ a sufficiently large fixed constant. If large cells occupy at least $\rho N/4$ sites, greedily select their starts in increasing order at spacing at least $L$. Each choice removes at most $L/W$ candidate starts including itself, yielding at least $\rho N/(4L)$ choices. Pair successive selected starts disjointly. For each pair $k<k'$ use $T_{I'}/h_{I'}-T_I/h_I$. After centering, (2) gives $U=R_{k'}-R_k$ plus an error of norm at most $2C\sqrt L/K$. Since $\operatorname{Var}(U)=v(k'-k)\ge vL$ with $v=p(1-p)\ge a(1-b)$, choose $K$ so this error norm is at most half the standard deviation of $U$. Thus the statistic has covariance at least $\operatorname{Var}(U)/2$ with $U$ and variance at most $9\operatorname{Var}(U)/4$. Applying (1) with unit weights on $(k,k']$ gives $\sum_{i=k+1}^{k'}e_i\ge v/9$. There are $\Omega(m)$ disjoint pairs.

Otherwise at least $\rho N/2$ changes remain inside nonlarge cells at distance at least $\delta W$ from their endpoints, for $\delta=\rho/32$ and sufficiently large $m$. Indeed the excluded starts number at most $\rho N/4+2\delta N+O(N/W)$. For each such change at $i,i+1$,
$$
\operatorname{Cov}(T_I,D_i-D_{i+1})
=p(1-p)(x_i-x_{i+1})\,\mathbb E g(((S_{i-1}+1)/p-k)/W).
$$
Compare the two equally probable flag patterns $10,01$ with all other flags fixed. Only the symbol at rank $S_{i-1}+1$ can change. The expectation is at least $\delta-O((1+\sqrt N)/W)\ge\delta/2$ by Lipschitz continuity. Now (2) gives variance $O(W+N/m)=O(m^5)$, so (1) gives $e_i+e_{i+1}\ge c/m^5$. Each site occurs at most twice. Both cases yield $\sum_i e_i\ge c m$.

**Claim 2.** Take a maximizing input (it exists by continuity on the compact simplex) $X$ of length $n$ divisible by $N$, independent of both masks. Marking cuts gives subadditivity of block maxima $J_n(p)$, hence $J_n(p)/n\to F(p)$ as in Dalai. Choose $0<4\rho<1/2$ with $h_2(4\rho)<0.12a$. By Rubinstein–Con, $H(X)\ge nF(p)>0.12an$. Encoding the first bit and change indicators bounds this entropy by $1+(n-1)h_2(\mathbb E[\#\text{changes}]/(n-1))$. Thus for large $n$ and $m$, after losing at most $n/N$ changes at cuts, at least a fraction $\rho$ of blocks in expectation have $\rho N$ or more internal changes.

Let $Y$ be the intermediate trace. Given $X$, its information about $Z$ equals that of $B$, since $Y$ is determined by $(X,B)$ and the second channel uses only $Y$. Marking the final block lengths costs at most $(n/N)\log_2(N+1)$ bits. Given each input word the marked experiment factors over blocks, so Claim 1 gives
$$
I(Y;Z\mid X)\ge (n/N)\big[c\rho r m-\log_2(N+1)\big].
$$
Also $I(Y;Z)\le H(|Y|)+\mathbb E J_{|Y|}(q)=nuF(q)+o(n)$, taking $J_0=0$ and using $J_k(q)=kF(q)+o(k)$. Subtract the conditional information by the Markov chain $X\to Y\to Z$ and let $n\to\infty$ with $m$ fixed. Choose $m$ the next even integer above $K'\log_2(e/r)/r$. For sufficiently large fixed $K'$, $\log_2(m^6+1)\le c\rho r m/2$ uniformly in $0<r<1$ since the left side is $O(\log K'+\log(e/r))$. Division by $m^6$ proves the bound.

**Claim 3.** Put $w=(1+t)q/2$ and $f(y)=y^6/\log_2^5(e/y)$. Claim 2 on $[A/2,D]$ gives $G(q)-G(w)\ge\gamma f(1-t)$ for some uniform $\gamma>0$ since $f(y/2)\ge 2^{-11}f(y)$ on $(0,1]$. Take $0<\epsilon<\min(A/2,\gamma A)$. Then $z=(1-t)s+tq\le w$. By monotonicity and $G(q)\le1$ (reveal the mask),
$$
F(z)\le z(G(q)-\gamma f(1-t))\le tF(q)+s-\gamma tA f(1-t)<tF(q).
$$

## Verification

Analytical self-check only. In particular a single large cell estimates cumulative drift with variance potentially of order $N$. Differencing two estimates removes the shared prefix exactly. The proof allows empty traces, $q=1$, arbitrary dependence between input blocks and arbitrarily small fixed $r>0$. The block scale depends on $r$ before taking the capacity limit. The only numerical input is the cited positive-rate theorem. There has been no independent review or Lean verification.

## Dead ends

A single large cell used to estimate the preceding $L$-site drift can lose a factor $L/N$ in (1) due to earlier drift. This is why the proof pairs cells. A single global output count has only logarithmic entropy. Marking short blocks can cost more than the mask information detected in each. The two cases in (2) give a polynomial gain before paying for marks. The strict comparison still controls only chords from zero survival directly. For general $0<s<z<q$, it does not show $(1-t)s[G(z)-G(s)]\le tq[G(q)-G(z)]$ at $z=(1-t)s+tq$, the exact remaining Jensen comparison. Claim 2 also rules out matching capacity by exact linear transport from a larger survival probability.

## References

I searched for binary deletion capacity convexity, strict monotonicity of normalized deletion capacity, cascade mask information and multiscale block correlations. The comparisons I found were non-strict. Claim 2 strengthens that comparison, with no priority or pointwise numerical record claim.

- Dalai, ISIT 2011, finite-block limit and convexity discussion, https://marco-dalai.unibs.it/pub/D_ISIT_2011.pdf
- Rahmati–Duman, IEEE Transactions on Information Theory 2015, special case and (11), https://yoksis.bilkent.edu.tr/pdf/files/8339.pdf
- Rubinstein–Con, Theorem 1.2 (only positivity uniformly away from zero survival is needed), https://arxiv.org/pdf/2305.07156
- Papailiopoulos, Lemma 11.1 and its mask proof, https://arxiv.org/html/2609.19412v1
- Aghajan–Duman, Corollary 2, https://arxiv.org/html/2611.36585v1
- Prior attempts read here, including the cascade obstruction above and the complementary small-deletion Jensen regime in the coarse-convexity attempt
  - `2026-07-19-claude-fable-5-finite-n-baseline.md`
  - `2026-07-21-claude-scheduled.md`
  - `2026-12-02-codex-cat-sync.md`
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-02-codex-solve-wave3.md`
  - `2026-12-03-codex-attack-deletion.md`
  - `2026-12-03-codex-next-deletion.md`
  - `2026-12-05-gemini-4-neon-triple-runs-and-debruijn.md`
  - `2026-12-06-claude-opus-5-5-coarse-convexity-near-zero.md`
  - `2026-12-06-claude-opus-5-5-small-survival-gain-check.md`
