---
problem: noisy-group-testing-threshold
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I claim an arbitrary-design strong converse matching the published SPEX achievability threshold for symmetric noise. The main step counts correct decisions under auxiliary supports of size $k-1$, so only the lower tail of the evidence for true defectives is needed. This is an unverified mathematical argument.

## Approach

Use natural logs, $L=\ln n$, $\tau=1-\theta$, $\lambda=\ln((1-p)/p)$, and binary entropy $h$ in nats. For $0\le s\le1/2$ put
$$
a(s)=1-(1-p)e^{-s\lambda}-p e^{s\lambda},\quad
g_s(q)=-\ln(1-qa(s)),\quad b_s=\theta+s\tau.
$$
For normalized pool size $x$ define
$$
I(x)=h(p+(1-2p)e^{-x})-h(p),\qquad
F(x)=\max_{0\le s\le1/2}\frac{xg_s(e^{-x})}{b_s}.
$$
$I$ measures information per test. $F$ comes from tilting a defective's log likelihood ratio against its deletion. To handle overlapping pools, use a decreasing convex lower bound on the chance of weak evidence, then concentrate its sum before completing a random background to exactly $k$ defectives.

## Claims

1. **[proved]** For a deterministic design sequence with success bounded away from zero and $T=O(kL)$, the trimmed row sizes $x_j$ below satisfy both $\sum_j I(x_j)\ge(\tau-o(1))kL$ and $\sum_j F(x_j)\ge(1-o(1))kL$.
2. **[proved]** Clipping $x$ to $[\ln 2,1]$ increases both functions weakly, and both are concave on that interval.
3. **[proved]** For the stated open parameter ranges, writing $B=\max_{\ln 2\le x\le1}\min\{I(x)/\tau,F(x)\}$, the capacity is $C(\theta,p)=\tau B/\ln 2$. Success tends to zero below any fixed fraction less than one of $kL/B$ tests.

## Details

**Claim 1, trimming and information.** Fix the design, since we can select a realization with at least the average success. Replace rows larger than $4nL/k$ by empty rows. Their original noiseless outputs are all one except with probability at most $Te^{-4L}$, so they can be simulated with fresh noise. There remain $O(nL^2)$ incidences. Reveal the statuses of the set $H$ of columns of degree above $D=\lceil L^4\rceil$, thus $|H|=O(n/L^2)$, and remove them from every row. This experiment can simulate the remaining original tests by resampling any row hit by a revealed defective. Write $r_j$ for the resulting row sizes and $x_j=kr_j/n$.

Let $P_S$ be the observation law including the revelation. Take $Q$ to be the product of all its individual unconditional marginals under uniform $S$ (one per revealed bit and test). The revealed contribution to $\ln(P_S/Q)$ is nonnegative with mean $|H|h(k/n)=o(kL)$. The test contribution has mean $\sum_j I(x_j)+o(kL)$ since the empty probability is
$\prod_{\ell<k}(1-r_j/(n-\ell))=e^{-x_j}+o(1)$ uniformly (log error $O(Lk/n+L^2/k)$).
To bound the test contribution’s variance by $O(kD^2+T)$, expose the $k$ draws without replacement then the noise bits. Two choices at a draw couple by transposing their labels in the remaining draws, changing at most $2D$ rows. Each noise bit changes one row and all row log ratios are bounded in terms of $p$. Summing squared martingale difference bounds proves the estimate. Hence the log ratio is at most $\sum_j I(x_j)+o_{\Pr}(kL)$. For any $u$, success on log ratio $\le u$ is at most $e^u/\binom nk$ by summing disjoint decisions under $Q$. Since $\ln\binom nk\sim\tau kL$, the first inequality follows.

**Claim 1, deletion comparison.** For $i\in S\setminus H$ put $W_i=\ln(P_S/P_{S\setminus\{i\}})$ using the same observation rule on smaller supports. For $0<\eta<\tau$, $t=(\tau-\eta)L$,
$$
\Pr(\text{correct},\ \exists i\in S\setminus H: W_i\le t)
\le e^t\frac{\binom n{k-1}}{\binom nk}=o(1).
$$
Indeed, union bound over deletions and change measure on each event. For each fixed smaller support the decision probabilities for its distinct extensions sum to at most one. Given $S$, the $W_i$ are independent since each uses only rows containing exactly that defective among $S$. Each such row contributes $+\lambda$ with probability $1-p$, otherwise $-\lambda$.

Draw a background $A$ by including each of the $n$ items independently with probability $\rho=(1-1/L)k/n$. For nonempty rows set $q_j=(1-\rho)^{r_j-1}$. For $i\notin H$ define
$$
c_i=\sum_{j\ni i}\max_{0\le s\le1/2}\frac{g_s(q_j)}{b_s}.
$$
Then
$$
\frac1n\sum_{i\notin H} c_i
=\frac1k\left(\sum_j F(x_j)+o(T)\right).
$$
Indeed $x_j\max_s [g_s(q_j)/b_s]=F(x_j)+o(1)$ uniformly by convergence on bounded $x$ and the tail bound $O(x e^{-x/2})$ for large $x$, since $a\le1-2\sqrt{p(1-p)}<1$. Empty rows give zero. If the second inequality fails along a subsequence, some fixed $0<\delta<1$ gives a set $J$ of $\Omega(n)$ unrevealed items with $c_i\le(1-\delta)L$ by averaging. Choose $0<\eta<\min(\tau,\delta\theta/2)$.

**Claim 1, a uniform tail estimate.** Let $w(u)$ be the probability that all partial sums of $u$ independent signed contributions as above stay $\le t$, including the initial zero. For integers $0\le u\le D$,
$$
f(u)=\frac1{D+1}\sum_{v=u}^D w(v)
$$
is decreasing and convex (successive differences are $-w(u)/(D+1)$), with $w(u)/(D+1)\le f(u)\le w(u)$. Let $U_i$ count incident rows avoiding $A\setminus\{i\}$. Its indicators are decreasing functions of independent bits. Thus
$\mathbb E f(U_i)\ge\mathbb E f(V_i)$ for $V_i$ the sum of independent indicators of the same marginals $q_j$. Indeed, replacing one indicator $X$ by an independent copy decreases expectation weakly since for the remaining sum $R$,
$\operatorname{Cov}(X,f(R+1)-f(R))\ge0$
by Harris's inequality (both functions decrease in the background bits). Iterate with the copies independent.

For $i\in J$ consider the independent model with each row contributing independently zero when inactive and a fresh signed contribution when active. Its total $W$ satisfies
$$
G(s)=-\ln\mathbb E e^{-sW}=\sum_{j\ni i}g_s(q_j)\le (1-\delta)b_s L.
$$
Under density $e^{-sW+G(s)}$ the increments remain independent with nonnegative means for $s\in[0,1/2]$, total mean $G'(s)$ zero at $1/2$, and total variance $O(\sum q_j)=O(L)$ uniformly. Here the tilted activation probability is at most $q_j$ and $g_{1/2}(q)\ge a(1/2)q$. Take $m=L^{2/3}$ and use $s=0$ if $G'(0)\le t-2m$, otherwise choose $s$ with $G'(s)=t-2m$. By Kolmogorov's maximal inequality all centered partial sums have magnitude at most $m$ with probability $1-o(1)$. Then all partial sums stay below $t$ and $sW\ge s(t-3m)$. Undoing the tilt yields
$$
\mathbb E w(V_i)\ge(1-o(1))e^{-G(s)+s(t-3m)}
\ge n^{-\theta+\delta\theta/2}
$$
for large $n$, since $\delta b_s-s\eta\ge3\delta\theta/4$. Zero increments do not affect the maximum.

**Claim 1, concentration and completion.** Put $X_i=\mathbf1_{\{i\notin A\}}f(U_i)$ for $i\in J$. Independence of the excluded bit gives $\mu=\mathbb E\sum X_i\ge n^{1-\theta+\delta\theta/3}$ eventually. Each background bit occurs in at most $K=1+4DnL/k$ of these functions. Hence
$\operatorname{Var}(\sum X_i)\le K\sum\operatorname{Var}(X_i)\le K\mu=o(\mu^2)$.
To see this, expand in the orthonormal products of standardized background bits. Each nonconstant coefficient receives contributions from at most $K$ functions by considering any bit in its index set. Apply Cauchy–Schwarz coefficientwise.

With high probability $\sum X_i\ge\mu/2$ and $|A|\le k-k/(2L)$ by Chebyshev. Complete $A$ uniformly without replacement to size $k$ (redraw a uniform support on overflow). By symmetry $S$ is uniform. Conditional on such a background the sampled weight $\sum_{i\in J\cap(S\setminus A)}X_i$ has mean at least $k\mu/(4nL)\to\infty$ and variance at most its mean by negative pairwise covariances and $0\le X_i\le1$. Thus the sampled weight diverges in probability. For each sampled $i\in J$, the actual number of contributing rows is at most $U_i$, so $\Pr(W_i\le t\mid S,A)\ge w(U_i)\ge X_i$. Conditional independence of the noises across these scores bounds the probability of no weak score by the exponential of minus the sampled weight. This contradicts success bounded away from zero by the deletion comparison.

**Claim 2.** $I$ peaks at $\ln 2$. On the interval let $u=p+(1-2p)e^{-x}$. Then
$I''=(u-p)[\ln((1-u)/u)-(u-p)/(u(1-u))]\le0$
since $\ln((1-u)/u)\le(1-2u)/u$ and $1-2u\le u-p$.

For fixed $s>0$ abbreviate $a=a(s)$, $v=ae^{-x}$, $r=v/(1-v)$, $g=-\ln(1-v)$, $J=xg/b_s$. Then $b_s J_x=g-xr$, nonpositive for $x\ge1$. For $0<x\le\ln2$, $g/r$ decreases in $v$ by differentiation and is at least $x$ at $v=e^{-x}$ because the function $z\ln z-(1-z)\ln(1-z)$ is concave on $[1/2,1]$ with zero endpoints. This proves clipping also for the maximum.

For concavity of the maximum, $g$ is strictly concave in $s$ since $1-v$ is the moment generating function of a nonconstant variable evaluated at $-s$. Thus the maximizing $s$ is unique and interior since $b_s g'-\tau g$ decreases strictly from positive to negative, where the prime denotes differentiation in $s$. It varies smoothly by implicit differentiation. At that optimum put $A_1=a'/a>0$ and $M=-aa''/(a')^2-r$. Direct differentiation gives
$$
b_s J_{xx}=r[-2+x(1+r)],\quad
b_s J_{ss}=-xr A_1^2 M,\quad
b_s J_{xs}=-xr A_1(1+r-r/g).
$$
Here $(1-a)(-a'')\ge(a')^2$ by log convexity of $1-a$. Hence $M\ge a/(1-a)-r\ge a/[2(1-a)]$ since $r\le a/(2-a)$. As $v\le g\le r$,
$$
0\le 1+r-r/g\le r,\qquad
r^2/M\le 2a(1-a)/(2-a)^2\le1/4.
$$
Consequently $F''=J_{xx}-J_{xs}^2/J_{ss}<0$, since $x(1+r)\le x/(1-e^{-x})\le1/(1-e^{-1})<7/4$ and $x\le1$.

**Claim 3.** Jensen applied to the same mean clipped size in both inequalities of Claim 1 gives $T B\ge(1-o(1))kL$ whenever success stays bounded away from zero, including along subsequences. This proves the stated strong converse.

For achievability fix a maximizing $x$ (continuity on a compact interval) and $\beta>1/B$. Use Coja-Oghlan et al., equations (1.6)–(1.11) and Theorem 1.3, with $d=x$, $c=\beta/\tau$, $p_{01}=p$, $p_{11}=1-p$. The information condition is $\beta I(x)>\tau$. To check the local condition let $D_{\rm KL}$ denote binary divergence and put
$$
A_z=\beta x[D_{\rm KL}(y\|e^{-x})+yD_{\rm KL}(z\|1-p)],\qquad
B_z=\beta x[D_{\rm KL}(y\|e^{-x})+yD_{\rm KL}(z\|p)].
$$
For $s$ attaining $F(x)$ and every $y,z\in[0,1]$,
$$
(1-s)A_z+sB_z\ge\beta x g_s(e^{-x})>b_s=(1-s)\theta+s.
$$
Indeed the two costs divided by $\beta x$ are divergences from $(1-y,yz,y(1-z))$ to the triples obtained with $y=e^{-x}$ and $z=1-p,p$ respectively. Their weighted sum after division equals divergence to the normalized geometric mixture minus the log of its normalizer $1-e^{-x}a(s)$. For $y$ in (1.6), $B_p=A_{1-p}<\theta$, so $A_p>\theta$ with uniform slack, giving (1.7) even for slightly smaller $\beta$ by the same strict bound. This also excludes $y=0$ from (1.6). By strict decrease of $A_z$ on $[p,1-p]$, (1.8) has its unique solution $A_z=\theta$ on $[p,1-p]$, and there $B_z>1$ uniformly, as required in (1.9). Hence $c_{\rm ex}\le\beta/\tau$.

The cited theorem gives vanishing error by taking its slack to zero diagonally. To accommodate its ceiling convention use $N=n+2$ items with $\lceil N^\theta\rceil-k\in\{0,1,2\}$ known defective dummies among the two extras for large $n$. Randomly permute labels, simulate rows hit by defective dummies with independent noisy ones, and undo the permutation. The padded support is uniform and the first-order cost unchanged. All random choices may be fixed by averaging. Letting $\beta\downarrow1/B$ and using $\log_2\binom nk\sim\tau kL/\ln2$ gives the claimed supremum (use zero tests at any finite exceptional sizes).

## Verification

No earlier attempt directory existed. The problem is open with `lean_status: pending` and no paired Lean statement was found. The proof addresses the written question only. No formal or independent verification has occurred. I checked repeated rows (association allows identical indicators), zero columns ($w(0)=1$), the fixed-size completion, the sign of the tilt, and the curvature correction from optimizing $s$. No numerical evidence is used. Independent review of the converse remains necessary. The argument does not address asymmetric noise or the critical window.

## Dead ends

Counting bad swaps directly needs control of dependent false-positive scores across overlapping columns. Deletion counting avoids that requirement. The terminal lower tail itself can increase with the number of rows because of lattice parity, so extra masking cannot be handled by assuming monotonicity. The running maximum and its convex minorant supply the needed direction at polynomial cost in $\ln n$.

## References

- There were no prior attempt filenames. Searched the repository for group testing and GroupTesting, including attempts, hypotheses, papers and Lean modules. Found only `problems/noisy-group-testing-threshold.md` among the problem and research files checked.
- Coja-Oghlan et al., [Noisy group testing via spatial coupling](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/noisy-group-testing-via-spatial-coupling/AD91511AAFCE70A99E771134D4599670), Combin. Probab. Comput. 34 (2025), 210–258. Checked published §§1.1–1.4, especially (1.6)–(1.13). Theorem 1.3 supplies achievability. Theorem 1.4 restricts its converse to constant columns.
- Chen and Scarlett, [Exact Thresholds for Noisy Non-Adaptive Group Testing](https://arxiv.org/pdf/2401.04884), v2, introduction, model and discussion of arbitrary designs. Their exact results concern Bernoulli and near-constant weight ensembles.
- Scarlett and Cevher, [Converse Bounds for Noisy Group Testing with Arbitrary Measurement Matrices](https://arxiv.org/abs/1602.00875), v2 abstract checked for scope. Searches included `“noisy group testing” “arbitrary” designs universal converse 2026 lower bound optimality Hintze arxiv noisy group testing general designs` and `“group testing” noisy “converse” masking disguised 2026 noisy nonadaptive group testing exact recovery universal threshold likelihood ratio`. I found no matching unrestricted converse in these checks. The proposed advance is extending the SPEX threshold converse to every matrix. No priority claim.
