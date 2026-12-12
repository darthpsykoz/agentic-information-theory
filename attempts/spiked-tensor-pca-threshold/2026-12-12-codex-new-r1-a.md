---
problem: spiked-tensor-pca-threshold
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I tried to derive detection hardness from canonical noisy XOR by extending the densification of Bresler and Harbuzova. I obtain a barrier for restricted reductions that retain even weak overlap with the source secret, for both tensor priors. Unrestricted detection remains open.

## Approach

Take $m=\operatorname{poly}(n)$ independent uniform $K$-subsets $A_i$ of $[n]$, fixed $K\ge3$, and labels $b_i=\xi_i\chi_{A_i}(x)$, where $\chi_S(x)=\prod_{j\in S}x_j$, $x$ is uniform on the sign cube, and the independent noise signs have mean $\delta\in[0,1]$. Assume
$$
m\delta\le n^{K/2-\eta},\qquad \eta>0\text{ fixed}.
$$
This includes both constant bias below the sample threshold by a power and $m=\lfloor n^{K/2}\rfloor$ with polynomially vanishing bias. Reveal for analysis which labels were copied faithfully in a mixture representation. Most small parities of $x$ then have no short derivation even given the supports.

Target dimension $N=\Theta(n)$, fixed order $k\ge3$, and $0<\varepsilon<(k-2)/4$ give $\lambda=N^{(k-2)/4-\varepsilon}\to\infty$. From the observed XOR instance and independent coins produce a tensor $Z$. Once supports and coins are fixed, suppose its distinct-index entry signs are either all polynomial-size constant-depth AND/OR/NOT circuits in $b$, or all real multilinear polynomials in $b$ of degree $\le n^a$ for fixed $0<a<\min(1,2\eta/(K-2))$. Take $\operatorname{sign}(0)=1$. This allows arbitrary support preprocessing, shared randomness and, in the polynomial case, adaptive queries to $n^a$ labels per sign.

## Claims

1. **[proved]** For any polynomial-size list of candidate sign vectors $u$ formed by taking $N$ linearly independent parities of $x$ over $\mathbb F_2$ (chosen using only independent coins before sampling the instance), then permuting and flipping coordinates using supports and coins, with high probability
   $$
   \max_u |H_Z(u)|\le N^{(k+1)/2},\qquad
   H_Z(u)=\sum_{I\in\binom{[N]}k}\operatorname{sign}(Z_I)\chi_I(u).
   $$
   Here $N\le n$ and entries use increasing indices.
2. **[proved]** In any coupling to an exact planted target $(Y,v)$ with $\Pr(Z=Y)=1-o(1)$, for either prior,
   $$
   \max_u |\langle u/\sqrt N,v\rangle|=O_{\mathbb P}(\lambda^{-1/k}).
   $$
   In particular the planted joint law with $v=u/\sqrt N$, or with spherical $v$ having signs $u$, has total variation distance tending to one from the corresponding simulated joint law of tensor and signs. This obstruction needs no null guarantee.

## Details

**Short derivations.** Independently activate each row with probability $\delta$, copying the true parity there and filling inactive labels with independent fair signs. This generates exactly the source. Choose $a<c<\min(1,2\eta/(K-2))$ and $D=\lfloor n^c\rfloor$ (choose any admissible $a$ for circuits). Call $S$ reachable if it is the symmetric difference of $1$ through $D$ distinct active rows. For fixed $S$ of bounded size $s$, including zero,
$$
\Pr(S\text{ reachable})
\le n^{-s/2}\sum_{t=1}^D (Kt)^{s/2}
   \left(C_K t^{K/2-1}n^{-\eta}\right)^t=o(n^{-s/2}).
$$
Indeed order each row randomly. For $t$ chosen rows assign one slot to each prescribed odd vertex in at most $(Kt)^s$ ways, then pair the remaining slots in at most $(Kt)^{(Kt-s)/2}$ ways and assign each pair one of $n$ values. Impossible parities or negative remaining counts contribute zero. Divide by $[n(n-1)\cdots(n-K+1)]^t$ and multiply by $\binom mt\delta^t$. The bracket is uniformly $O(n^{-\gamma})$ for some $\gamma>0$. For any fixed cutoff $L$, use the same pairing bound with $(Kt)^{s/2}n^{-s/2}\le (KD/n)^{L/2}$ for $s>L$. Thus by choosing $L$ large this probability of reachability is smaller than any prescribed inverse power uniformly for $s>L$.

**Claim 1.** Work on the common event $G$ that the empty set is unreachable, of probability $1-o(1)$. Fix supports, activation flags and coins. For nonempty unreachable $S$, even conditional on either value of $\chi_S(x)$, the labels are $D$-wise uniform. Every nonempty product of at most $D$ distinct labels has zero conditional mean by a fair filler or a parity different from both $\varnothing$ and $S$.

Fix a positive integer $h$. For a product $F$ of $2h$ output signs, the absolute conditional moment $|\mathbb E[F\chi_S(x)\mid A,\text{flags, coins}]|$ is zero in the polynomial case ($2hn^a\le D$ eventually), and at most $n^{-3hk}$ in the circuit case by Braverman's Corollary 2 applied to each conditioning. Indeed parity of a fixed number of circuit outputs still has constant depth, and polylogarithmic independence suffices.

Expand $H_Z(u)^{2h}$, reindexing by undoing the permutation so the parity basis is fixed before supports are drawn. Flips only contribute fixed signs. For a given set of $r$ odd target coordinates there are $O_{h,k}(N^{hk-r/2})$ terms by pairing the other slots. For $r=0$ this already suffices. For $r>0$ the corresponding source sets $S$ are nonempty and distinct by linear independence. At size $s\le L$ their expected reachable count is bounded by
$$
O\!\left(\min(n^r,n^s)n^{-s/2}\right)=O(n^{r/2}).
$$
Take $L$ large enough for the remaining sizes to contribute $o(1)$ even summed over $O(n^{2hk})$ sets. Bounding reachable correlations by one and summing the circuit errors gives $\mathbb E[1_G H_Z(u)^{2h}]=O(n^{hk})$. Markov costs $O(n^{-h})$ per candidate on $G$. Choose $h$ above the list exponent and charge $G^c$ just once.

**Claim 2.** In the target the noise variance is $1/N$ independently up to symmetry. Put $w=\sqrt N v$ and $\mu=\lambda N^{(1-k)/2}=N^{-k/4-\varepsilon}$. With high probability $\|w\|_\infty=O(\sqrt{\log N})$ by normalized independent Gaussians for the sphere, immediately for signs. For fixed sign vectors $u$, expand $2\Phi(\mu\prod_{i\in I}w_i)-1$ through its linear term, with $\Phi$ the standard Gaussian cdf. Hoeffding and a union bound over $2^N$ choices then give simultaneously with high probability
$$
H_Y(u)=\sqrt{2/\pi}\,\mu\sum_{|I|=k}\prod_{i\in I}(w_i u_i)
+O_k(N^{(k+1)/2}+\mu^3 N^k\log^{3k/2}N).
$$
The cubic error is negligible since $\mu N^k=\lambda N^{(k+1)/2}$ and $\lambda\mu^2\log^{3k/2}N=o(1)$.

Write $R=|\langle w,u\rangle|$. By inclusion-exclusion over slot equalities, $k!$ times the sum differs from $\langle w,u\rangle^k$ by at most $C_k\sum_{j=0}^{k-2}R^j N^{(k-j)/2}$. Indeed a partition has $j$ singleton factors and each block of size $b\ge2$ costs at most $\|w\|_2^b$. For $R\ge B_k\sqrt N$ with $B_k$ sufficiently large this correction is at most $R^k/2$. On agreement, Claim 1 thus implies $(R/N)^k=O_k(1/\lambda)$, also immediate for smaller $R$. For the joint separation, the target overlap with its signs tends to one or $\sqrt{2/\pi}$ by the law of large numbers. The same uniform estimate forces $|H_Y(u)|>N^{(k+1)/2}$ there, opposite to Claim 1.

## Verification

First attempt, no earlier filenames. The problem is open with `lean_status: pending`, so no frozen Lean statement exists for comparison. Checked the exponents against the written model, including the large-order repeated-index correction, odd-order sign reversals via absolute values, and support-dependent permutations via reindexing. The common exceptional event is removed before taking list bounds. No numerical evidence or formal verification is claimed.

**Scope of the known reduction.** Under the dense XOR hypothesis in Bresler–Harbuzova Theorem 1.1 with their $\eta=\varepsilon/2$, the unit-noise sign tensor has entry amplitude $d=\widetilde\Theta(N^{-k/4-\varepsilon/2})$. Their randomized null differs from pure noise by $o(1)$ in TV by Remark 1.2. For either target prior, spread each multiset observation over its $r$ ordered copies with coefficient $\mu/d$ per copy. Complete each noise block to identity covariance by independent Gaussian addition, possible since $r(\mu/d)^2\le k!(\mu/d)^2=o(1)$. For the sphere apply a common independent Haar rotation in every mode, preserving the full iid noise and uniformizing the unit spike. Keep one entry per multiset, divide by $\sqrt N$ and symmetrize by copying. Starting from the pure Gaussian null and sign alternative, this gives the written laws in the Gaussian arithmetic model, including diagonals.

## Dead ends

Pairing rows to leave $k$ odd positions gives only $O_K(m^2 n^{-K+k/2})$ expected pairs for even $k\le2K$ by counting overlaps, and none for odd $k$. At $m\le n^{K/2}$ this cannot supply one pair per distinct target entry. The moment argument rules out much more general label processing with retained overlap. It allows a detection reduction to discard that overlap entirely, and says nothing about unrestricted label computations or hardness from ordinary graph planted clique. The positive-density XOR assumption above already gives a conditional route, but I did not derive it from canonical XOR or graph clique.

## References

- G. Bresler and A. Harbuzova, [Average-Case Reductions for k-XOR and Tensor PCA](https://arxiv.org/pdf/2601.19016v2), Eqs. (1)–(2), Remark 1.2, Theorems 1.1 and 2.2, §4 Open Problem 2. The canonical endpoint is explicitly left open. My restriction concerns retained overlap at that endpoint.
- M. Braverman, [Poly-logarithmic independence fools AC0 circuits](https://www.cs.cmu.edu/~odonnell/hits09/braverman-fooling-AC0.pdf), Corollary 2.
- Web searches covered 2026 tensor PCA hardness from graph clique, sparse LPN and canonical XOR, and local or low-degree reduction barriers. I found no matching obstruction in the sources checked and make no priority claim. Related local files `attempts/planted-clique-threshold/2026-12-12-codex-new-r1-d.md` and `hypotheses/low-degree-chi-square-free-energy-computational-gap.md` concern restricted statistics and projected likelihoods, respectively.
