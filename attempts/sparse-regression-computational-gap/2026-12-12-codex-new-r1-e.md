---
problem: sparse-regression-computational-gap
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Repeated correlation screening with binary cleanup gives polynomial-time exact recovery slightly below $2k\log(p/k)$, a fixed fractional saving over $2k\log p$ for polynomial sparsity. I obtain a matching transition within a shrinking window for the screening stage under a false-selection budget. The unrestricted computational threshold for growing $k$ remains open.

## Approach

Let $S=\operatorname{supp}\beta$, $L=\log(p/k)$, $\ell=\log L$, $b=\sqrt{2L}$ and $a=\sqrt{2/(L\ell)}$ (natural logs). Start with $A=\varnothing$. In each of $\lceil\ell\rceil$ rounds form $r=y-X1_A$ and add every unselected $j$ satisfying
$$
X_j^\top r\ge t\|r\|,\qquad t=b+6\ell/b.
$$
Stop on zero residual. Then clean up by rounding as below. This adapts Joseph and Barron's residual rule. Count rare high initial scores that become eligible as the residual shrinks, controlling changes to their numerators uniformly over adaptive choices.

## Claims

1. **[proved]** For $\sigma=p^{-\alpha}$, fixed $\alpha>0$, $k=o(p)$, $ka\to\infty$, put
   $$
   n=\lceil k(b-\sqrt{\ell+c})^2\rceil,\qquad c_*=2-\log(4\pi).
   $$
   For every fixed $c<c_*$ this algorithm recovers $S$ with probability $1-o(1)$. For $k=p^{\theta+o(1)}$, $0<\theta<1$, it uses $(1-\theta+o(1))\,2k\log p$ samples.
2. **[proved]** For fixed $c>c_*$ at this scaling, with high probability no monotone sequence starting empty and adding arbitrary batches satisfying the test can reach $\lceil ka\rceil$ true selections while adding at most $kL^{-3}$ false ones. Even an oracle may choose the batches. The stated screen respects this budget with high probability on either side.
3. **[proved]** For $k\to\infty$, $k\le L/\ell$, polynomial-time exact recovery also holds at $n=\lceil k(b-\sqrt{L/k})^2\rceil$. For fixed positive $k$ the minimum fixed integer sample count for success tending to one is $\lfloor k/\alpha\rfloor+1$.

## Details

**Common estimates for growing $k$.** Condition on any $S$. Write $G=X^\top X/n$, $\mu=\sqrt{n/k}$ and $W_j=X_j^\top y/\sqrt{nk}$. With high probability for every $s\le k$ the operator norm of $G_{JJ}-I$ for $|J|\le s$ is bounded by
$$
\delta_s(D)=C\sqrt{s\log(eD/s)/n}
$$
for $J\subset S$ with $D=k$, or arbitrary $J$ with $D=p$. Indeed a $1/4$-net of size $9^s$ on each of $\binom Ds$ spheres costs a factor two in norm by expanding the quadratic form around a net point. Each fixed direction has $\chi_n^2/n$ tails at deviation $u$ bounded by $2\exp[-c_0 n\min(u^2,u)]$ by the Gaussian mgf. Since $n\sim2kL$, large $C$ leaves failure probability at most $\sum_{s\le k}2(es/D)^{-3s}=o(1)$. Thus $\delta_k(k)=O(L^{-1/2})$, $\delta_k(p)=O(1)$. Also $\|z\|/\sqrt n=O(\sigma)$ with high probability.

**Initial extremes for 1 and 2.** Set $K=k+\sigma^2$. Conditional on $y$, the true scores have the representation
$$
W_j=\frac{\|y\|^2}{K\sqrt{nk}}+
\frac{\|y\|}{\sqrt{nk}}\left(g_j-(1-\sigma/\sqrt K)\bar g\right)
$$
with iid standard normals $g_j$ on $S$ and their average $\bar g$, by Gaussian conditioning (conditional covariance $I-11^\top/K$ per row). Since $\|y\|^2/K\sim\chi_n^2$, the first term is $\mu+O_P(k^{-1/2})$. The multiplier differs from one by $O_P(n^{-1/2}+\sigma^2/k)$. Even after multiplication by $\max|g_j|=O_P(\sqrt{\log k})$ this error is $o_P(1/\sqrt\ell)$ when $ka\to\infty$. Hence uniformly on $S$, $W_j=\mu+g_j+o_P(1/\sqrt\ell)$.

Uniformly for $-1\le x\le 2\log\ell+2$,
$$
N(x):=\#\{j\in S: W_j\ge b-x/\sqrt\ell\}
=(1+o_P(1))ka H e^x,\qquad H=e^{-c/2}/\sqrt{4\pi}.
$$
Indeed Mills' ratio at $\sqrt{\ell+c}-x/\sqrt\ell$ gives $aHe^x(1+o(1))$ since $(\log\ell)^2/\ell=o(1)$. On a grid of any fixed small mesh the binomial relative variances sum to $O_{\rm mesh}(1/(ka))$ by geometric decay. Monotonicity, extending the grid one step at both ends and then letting the mesh decrease, absorbs the uniform perturbation and rounding of $n$.

**Reusing the data.** For null $j$, run the screen ignoring that column. Up to its first selection the other selections coincide with this run. Its at most $\lceil\ell\rceil$ nonzero residual directions are independent of $X_j$. Hence expected false selections are at most $p\lceil\ell\rceil e^{-t^2/2}\le k\lceil\ell\rceil L^{-6}$. Markov gives the budget in 2.

Let $B=A\cap S$, $F=A\setminus S$, $m=|B|$, $x=m/(ka)$ and assume the budget. Uniformly for $m\le M=\lceil 2ka\ell\rceil$,
$$
t\|r\|/\sqrt{nk}= b-x/\sqrt\ell+o_P(1/\sqrt\ell).
$$
Indeed $\|y\|^2/(nk)=1+o_P(a)$. Expanding the squared residual after subtracting $X1_B$ gives $1-m/k+o_P(a)$, since the Gram errors are $O(\sqrt{m/k}/\sqrt L)=o(a)$ and the noise cross term is $O(\sigma/\sqrt k)$. False columns change the normalized norm by $O(L^{-3/2})$. Now $(M/k)^2=o(a)$, $ba/2=1/\sqrt\ell$, and $t-b=o(1/\sqrt\ell)$.

On unselected true coordinates the score change is $-\mu G_{S\setminus B,A}1$. For fixed $\eta>0$ only $o(ka)$ such coordinates can change by more than $\eta/\sqrt\ell$, uniformly for $m\le M$. Otherwise take $h=\lceil\epsilon ka\rceil$ affected rows for fixed $0<\epsilon<1$. Their change in Euclidean norm is bounded by
$$
\mu\big(\delta_{M+h}(k)\sqrt M+\delta_k(p)\sqrt{kL^{-3}}\big)
=o(\sqrt{ka/\ell}),
$$
using disjoint row and column sets and $M/k=O(a\ell)$ (the squared first term divided by $ka/\ell$ is $O(a\ell^4)$). This contradicts the required norm.

**1. Growth and cleanup.** Since $H>1/e$, choose $1/e<H'<H$ and then $\eta$ small. For $0\le x\le 2\log\ell$ the next true count divided by $ka$ is at least $H'e^x$ with high probability, by counting $N(x-2\eta)$, retaining previously selected hits and losing only $o(ka)$ others. The minimum of $H'e^x-x$ on $x\ge0$ is positive. In $O(\log\ell)$ rounds we therefore pass $2\log\ell$, and one more round reaches $x\ge2\ell$ if needed by using the same count at $2\log\ell$.

For $m\ge2ka\ell$, the full true Gram bound gives $\|r\|/\sqrt{nk}\le\sqrt{1-m/k}+O(1/\sqrt L)$, so the cutoff is at most $b-2\sqrt\ell+O(1)$. On remaining true coordinates $X_j^\top r/\sqrt{nk}$ differs from $\mu$ by a vector of norm $O(\sqrt k)$, by applying $G_{SS}-I$ to $1_{S\setminus B}$ and using the same false-column and noise bounds. Thus at most $O(k/\ell)$ true coordinates are missed next round. Monotonicity and the false budget preserve $o(k)$ total errors.

From the resulting binary vector $u$, repeat coordinatewise rounding to $\{0,1\}$ of $u+X^\top(y-Xu)/n$ for $\lceil 3\log_2 p\rceil$ steps. If there are $d=o(k)$ errors, any $h=\lceil d/2\rceil$ next errors for $d\ge1$ require perturbation norm at least $\sqrt h/2$ on those rows. Restricting $(I-G)(u-\beta)+X^\top z/n$ to those rows and using their union with the old errors gives the upper bound
$$
\delta_{d+h}(p)\sqrt d+O(\sigma)=o(\sqrt d),
$$
since $(d/k)(1+\log(k/d)/L)=o(1)$. Zero errors remain zero. This proves exact recovery using the same rows throughout.

**2. Arbitrary batch schedules.** Truncate at the first crossing, thinning the final batch to reach exactly $q=\lceil ka\rceil$ true hits. Before each addition the cutoff is at least $b-(1+o_P(1))/\sqrt\ell$. Choose small $\eta>0$ so $He^{1+2\eta}<1$. By $N(1+2\eta)$, a positive fraction of the $q$ hits must each have gained at least $\eta/\sqrt\ell$ at their respective selection times.

To bound these gains jointly, order the selected indices by batch, padding to a power of two $D_0<4q$ for large $p$. In the matrix with true selected rows and all selected columns keep only entries of $G$ from strictly earlier column batches. Split the order recursively in halves. At each node of size $s$, take the right-row, left-column rectangle minus the subrectangle belonging to the single batch straddling the split, if any. This counts every retained pair once. For true columns the operator norm per node is at most $2\delta_s(k)$ by disjointness, and for false columns at most $2\delta_s(p)$. At each depth take the maximum since blocks are disjoint. Summing depths costs $O(\delta_{D_0}(k))$ and $O(\delta_{D_0}(p))$ respectively, since the ratios at depth $i$ are bounded by $2^{-i/2}\sqrt{1+i}$. Padding contributes zeros. Thus the joint gain norm is at most
$$
O\left(\mu[\delta_{D_0}(k)\sqrt q+\delta_{D_0}(p)\sqrt{kL^{-3}}]\right)
=o(\sqrt{q/\ell}),
$$
contradicting the required gains. This avoids accumulating a separate exceptional set per round.

**3. Small supports.** Put $v=\sqrt{L/k}\to\infty$. List columns with $X_j^\top y/\|y\|\ge b-2v$. All but $o_P(k)$ true columns qualify by the conditional Gaussian formula (mean $\|y\|/K=b-v+o_P(1)$, variance at most one). Expected null list size is at most $k\exp(2bv)$. Abort if the list exceeds $k\exp(4L/\sqrt k)$, an event of vanishing probability. Enumerate all $\lceil3\sqrt k\rceil$-subsets of this list, polynomially many since $\sqrt k\log k=O(L)$. One branch uses only true columns, say the first qualifying true indices in index order. This witness depends only on $X_S,z$. Subtract its columns and run one residual test on the remainder. Null columns are independent of this witness residual, hence give $o_P(k)$ false hits. As in 1 the cutoff in units $\sqrt{nk}$ is at most $b-3v/\sqrt2+O(1)$, while true scores differ from $\mu=b-v+o(1)$ by norm $O(\sqrt k)$. Thus this branch misses $o_P(k)$, and rounding recovers $S$. Among weight-$k$ outputs choose minimum residual. With high probability all wrong weight-$k$ vectors have noiseless separation at least $\epsilon\sqrt n$ for a small constant $\epsilon>0$, by a union bound over $\le (ep/k)^k$ alternatives and the Gaussian small-ball bound $(C\epsilon)^n$ for each difference. Noise is $o_P(\sqrt n)$.

For fixed $k,n$, the same union bound at radius $2\sigma\log p$ proves exhaustive search succeeds if $\alpha n>k$. Conversely, the $\binom pk$ possible centers $X1_S$ have marginal law $N(0,kI_n)$. Choose fixed $R$ so with probability at least $1/2$ over $X$ at least half lie in the radius-$R$ ball (Markov). At least a quarter of all messages then have centers there and decoding regions of volume at most $4\operatorname{vol}(B_{R+1})/\binom pk$ inside $B_{R+1}$. If $\alpha n\le k$, these volumes in noise units are bounded. A centered ball maximizes Gaussian mass at fixed volume by radial decrease, so success for these messages is bounded away from one, even adding $\Pr(\|z\|>1)=o(1)$. Fixing random coins preserves the bound.

## Verification

First attempt, no prior filenames. Status was open with Lean pending in the problem file. No paired Lean statement exists, so I checked the mathematical question only. The algorithms use polynomially many real arithmetic operations and comparisons. I checked the strict inequalities on both sides of $c_*$, batch ties, independence of the witness from null columns, and the fixed-$k$ equality case analytically. No numerical evidence or independent review.

## Dead ends

At a fixed fractional deficit from $2kL$, the initial true tail above $b$ is exponentially small in $L$. When $\mu=(1-\delta)b+o(1)$ for fixed $0<\delta<1$ and $\log k=o(L)$, a union bound conditional on typical $y$ gives no true hits with high probability. A list at the true mean instead contains $\exp(\Omega(L))$ nulls by conditional binomial concentration, making enumeration of a fixed fraction of a growing support superpolynomial. Claim 2 constrains high-threshold monotone screening only. Lower thresholds, corrections during screening and unrestricted algorithms remain open, including a fixed fractional saving for general growing subpolynomial $k$. The critical equality $c=c_*$ is unresolved.

## References

Searched the repository for sparse regression, hard thresholding and Franz–Parisi. The related hypothesis hypotheses/low-degree-chi-square-free-energy-computational-gap.md concerns general low-degree criteria. Web searches included “binary sparse linear regression computational threshold exact recovery 2026”, “sublinear sparsity second-order compressed sensing AMP” and “adaptive successive decoding residual correlations”. I found no matching shrinking-window result in the following checks and make no priority claim.

- Reeves, Xu and Zadik, COLT 2019, pp. 7–8, distinguish MMSE and exact recovery. https://proceedings.mlr.press/v99/reeves19a/reeves19a.pdf
- Joseph and Barron, §I-B–C, residual iteration and its modified analysis for sectioned codes. https://arxiv.org/pdf/1207.2406
- Bandeira et al., NeurIPS 2022 supplement, Theorems 3.10 and 6.15. The former treats detection, the latter gives approximate recovery at fixed $n/(kL)>2$. Claim 1 goes below 2 by a vanishing amount and gives exact recovery. https://proceedings.neurips.cc/paper_files/paper/2022/file/daff682411a64632e083b9d6665b1d30-Supplemental-Conference.pdf
- Mazumdar and Sangwan, 2025, Algorithm 1 and Corollary 3, order-level exact recovery by linear estimation. https://arxiv.org/pdf/2502.16008
- Takeuchi, Proposition 1 and discussion after (84), fixed-ratio GAMP reconstruction threshold for constant magnitude. https://arxiv.org/pdf/2409.06320
- Checked the introduction and Lemma 3 of the 2026 sublinear-sparsity AWGN study, which treats direct noisy observations. https://arxiv.org/pdf/2601.14621
