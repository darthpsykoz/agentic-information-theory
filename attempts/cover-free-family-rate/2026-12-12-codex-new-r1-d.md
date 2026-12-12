---
problem: cover-free-family-rate
date: 2026-12-12
attempter: codex-new-r1-d
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a sharp threshold for retaining a positive fraction of a random constant-weight matrix by arbitrary column deletion. Even allowing deletion of all but a subexponential fraction, the optimal leading rate in this model is $\ln 2/d^2$ bits per row. The unrestricted order remains open.

## Approach

I tried to force covers by coupling columns row by row. Equal row marginals do not supply such a coupling on a general family. On a full weight layer one can transfer covers to random samples by containers, accounting for the entropy cost of every projection of a cover.

Use nats. Fix $d\ge2$, $w/N\to p\in(0,1)$ and sample $M=\lceil e^{rN}\rceil$ independent uniform $w$-subsets of $[N]$, $r>0$. Let $L$ be the maximum number of indices forming a $d$-disjunct submatrix. For a law $P$ of $(X,Y_1,\ldots,Y_d)$ with Bernoulli$(p)$ marginals and $X\le\bigvee_i Y_i$, write
$$
D_S=|S|h(p)-H(P_S),\qquad C_d(p)=\min_P\max_{|S|\ge2} D_S/(|S|-1).
$$
Here $h$ is binary entropy and $S$ ranges over subsets of the positions. Compactness gives the minimum.

## Claims

1. **[proved]** $L/M\to1$ in probability for $r<C_d(p)$ and $L/M\to0$ for $r>C_d(p)$.
2. **[proved]** For $d\ge3$ and $r>C_{d-1}(p)$ there is $b>0$ such that $L/M\le e^{-bN}$ with probability tending to one.
3. **[proved]** For $p\le1/2$, $C_d(p)=\min_P D_{\rm all}/d$, the single-cover alteration exponent. Over all weights, $\sup_p C_d(p)=(\ln 2)^2/d^2+O(d^{-3})$. Thus both thresholds have the same optimized leading constant after conversion to bits.

## Details

**Proof of 1, lower side.** A type is the normalized histogram of joint row patterns. At marginal $w/N$ each covering type has some projection of size $s\ge2$ with $D_S\ge(s-1)(r+\eta)$ for fixed $\eta>0$ and all large $N$, by compactness and continuity (use $h(w/N)$ for type costs). Its expected number of ordered occurrences on distinct indices is at most $\mathrm{poly}(N)M^s e^{-ND_S}$ by multinomial counting. Sum over polynomially many types and delete one index per projected occurrence. The expected cost is $o(M)$ and no cover survives.

**Container estimate for both converses.** For fixed $k\ge3$ take any collection of $k$-column types on the layer $V$ of size $v=\binom Nw$, with pairwise distinct columns and
$$
D_S\le (|S|-1)a\quad (|S|\ge2),\qquad a<u<\min(r,h(p)).
$$
For each type $Q$ separately form a simple $k$-uniform hypergraph on $V$ by forgetting order. Its average degree $\bar D$ is at least $e^{NH(Q)}/(v\,\mathrm{poly}(N))$ since each edge has at most $k!$ orderings. Fixing $s$ vertices in specified positions leaves at most $e^{N(H(Q)-H(Q_S))}$ completions by conditional multinomial counting. Thus for $\tau=e^{Nu}/v$ and maximum $s$-degree $\Delta_s$,
$$
\frac{\Delta_s}{\bar D\,\tau^{s-1}}\le\mathrm{poly}(N)e^{-N(s-1)(u-a)},\quad 2\le s\le k.
$$
By Saxton–Thomason Definition 3.2 the codegree function is exponentially small. Apply their Corollary 3.6 with edge fraction $\epsilon=e^{-cN}$ for sufficiently small fixed $c>0$. Intersect one container per type in all possible ways. The resulting sets contain every simultaneous independent set in some container and retain at most fraction $\epsilon$ of each type's edges. Their log count is at most $\mathrm{poly}(N)e^{Nu}$ since there are polynomially many types. Ordered tuples have the same retained fraction by transitivity under row permutations.

**Proof of 1, upper side.** Choose a feasible law with all ratios strictly below $\min(r,h(p))$. Indeed independent $Y_i$ with $X$ a copy of a uniformly chosen $Y_i$ give all ratios strictly below $h(p)$ because every pair has entropy above $h(p)$. Mix a little of this law into a minimizer to ensure pairwise disagreements. Choose $a,u$ as above with slack. Use all covering types in a sufficiently small fixed neighborhood of this law.

Every resulting container has density $o(1)$ in $V$. To see this, approximate the law within that neighborhood by a rational feasible law with common marginal $p'$ arbitrarily close to $p$ (the equal-marginal constraints with variable marginal define a rational polytope). Take a uniformly permuted block of $B$ rows of this type for a common denominator $B$. Each column is uniform on the alphabet of $Bp'$-subsets of $[B]$. Mix in a small fixed probability of drawing $d$ independent uniform letters and copying one uniformly chosen letter as target. This block law still gives covers. It charges every diagonal and has maximal correlation below one between each letter and the remaining tuple. Indeed any two targets can share a tuple containing both, and any two values of a covering letter can share a tuple where another letter equals the target. Thus no nonconstant function is common to the two sides, sufficient by finite-dimensional compactness.

Use $m=\lfloor(1-\delta)N/B\rfloor$ independent blocks for small fixed $\delta>0$. Pad all columns identically with $w-mBp'$ ones and the requisite zeros, possible for $p'$ sufficiently close to $p$. Apply one common uniform row permutation. Choose $\delta$, approximation error and mixing probability small enough that the final type lies in the neighborhood with probability $1-o(1)$ by the law of large numbers.

If a set has density at least $\alpha>0$ in $V$, its preimage in the product alphabet has density at least $\alpha/2$ for at least fraction $\alpha/2$ of permutations by averaging. Hązła–Holenstein–Mossel Theorem 7 gives a positive lower bound independent of $m$ on the probability all $k=d+1$ words lie in this preimage for each such permutation. Conditional on the final type the ordered tuple is uniform by permutation invariance. Thus some selected type has a positive fraction inside the set, contradicting the container bound for large $N$. For any fixed $\gamma>0$ a container then captures $\gamma M$ sample indices with probability at most $e^{-\Omega_\gamma(M)}$ by a binomial tail. Union bound over containers finishes since disjunct submatrices of size above $d$ have no repeats.

**Proof of 2.** Choose a law $P$ and slack as before for $d-1$ coverers, so $k=d$. This time use **all** layer types within small fixed $\ell^1$ distance $\rho$ of $P$, allowing up to $\rho N$ uncovered target rows. Choose $\rho$ so the degree hypotheses hold, $\rho<1/2$ and $h(\rho)<r$.

Every container now has density below $e^{-\lambda N}$ for some $\lambda>0$. Indeed if $A$ has at least that density, a Bernoulli$(p)$ product word lands in $A$ with probability at least $e^{-(\lambda+o(1))N}$ by the binomial layer mass. Its Hamming distance to $A$ has mean at most $N\sqrt{(\lambda+o(1))/2}$ by McDiarmid's lower tail at zero (each coordinate changes distance by at most one). Choose $\lambda$ small enough that with probability $1-o(1)$ this distance is below $\rho N/(8k)$ by the upper tail. Generate $N$ independent rows of $P$. With probability $1-o(1)$ each column is this close to $A$ and the row type is within $\rho/2$ of $P$. Replace each column by a nearest member of $A$. The resulting type is selected since one changed row costs at most $2/N$ in $\ell^1$.

Choose $c$ in the container estimate first, then shrink $\rho$ if needed, keeping the degree slack fixed. Typical original tuples have individual probability at most $e^{-N(H(P)-o(1))}$ by typicality on the support. Each output has at most $e^{Nk h(\rho/(8k))}$ preimages within those distances. There are at most $\mathrm{poly}(N)e^{N(H(P)+\omega(\rho))}$ selected tuples in total by entropy continuity, with $\omega(\rho)\to0$. Thus some selected type has fraction above $e^{-cN}$ in $A$ once $k h(\rho/(8k))+\omega(\rho)<c$, proving the density assertion.

From any disjunct subfamily of size above $d$, remove all targets having a subset of size at most $\rho N$ contained in no other member of that subfamily. This costs at most $e^{Nh(\rho)}$ by counting private subsets. No selected tuple can remain. Otherwise its uncovered rows are contained in another original member, necessarily different from the coverers if the residual is nonempty. An empty residual already violates disjunctness by padding. Thus the remainder lies in a container. For $0<b'<\min(\lambda,r-u,r-h(\rho))$ the chance any container catches $M e^{-b'N}$ indices tends to zero by the binomial bound $(e e^{-(\lambda-b')N})^{M e^{-b'N}}$ and the log count above. Absorb the private subsets by taking $0<b<b'$.

**Proof of 3.** The maximum-entropy feasible law is proportional to
$z^X\prod_i t^{Y_i}(1-t)^{1-Y_i}$ on allowed rows, with $z>0$, $0<t<1$. Indeed full support is feasible by giving each allowed pattern small positive mass, symmetrizing, then balancing the target minus average coverer marginal using the orbits with one coverer one and target either zero or one (opposite signs). Allocate remaining mass to the two constant patterns to reach $p$. Entropy maximization is interior by the infinite derivative at zero, and Lagrange multipliers and symmetry give the form.

For $W=Y_{-i}$, summing over allowed entries gives
$\Pr(Y_i=1\mid W)=t(1+z)\Pr(X=0\mid W)$
both when $W$ is zero and otherwise. Averaging gives $t(1+z)=p/(1-p)\le1$ for $p\le1/2$. Hence the pair $(W,Y_i)$ can be simulated by thinning $1-X$ independently. Data processing gives $I(Y_i;W)\le I(X;Y)$. By the chain rule $D_Y\le(d-1)I(X;Y)$, so $D_Y/(d-1)\le D_{\rm all}/d$. Starting with the target, successive entropy deficits from adding coverers are nondecreasing by exchangeability and conditioning. Their initial averages are therefore at most the full average. The same holds starting with one coverer and no target. This proves the first identity. The full cost is the single-cover exponent by multinomial counting (approximate the optimizer by blocks and identical padding as above without mixing).

Finally set $q=1-(1-p)^d$. Conditioning on $X=1$ forces a nonzero vector, so relative entropy against independent marginals gives $d C_d(p)\ge -p\ln q$. Conversely take independent $Y_i$ and set $X=1$ with probability $p/q$ on nonzero vectors only. By the same initial-average argument and independence,
$$
d C_d(p)\le h(p)-q h(p/q)
\le -p\ln q+\frac{p^2(1-q)}{q(1-p)}
\le -p\ln q+\binom d2^{-1}.
$$
The middle bound uses $\ln v\le v-1$ on $v=(1-p/q)/(1-p)$ and $-\ln(1-p)\le p/(1-p)$. The last uses the exactly-two probability in $q$. Writing $x=-d\ln(1-p)$ gives $-dp\ln q\le -x\ln(1-e^{-x})\le(\ln2)^2$, attained asymptotically at $x=\ln2$. Indeed $\ln y\ln(1-y)$ is symmetric and increasing up to $1/2$ since $(1-y)\ln(1-y)-y\ln y$ is concave there with zero endpoints. At $x=\ln2$, $dp=\ln2+O(1/d)$, proving the stated precision.

## Verification

First attempt. The directory was absent, the problem open and `lean_status: pending`. No paired frozen statement was found, so verification is mathematical only. I checked ordered indices versus distinct supports, common padding for irrational weights, and the need for two coverers in the correlation argument. Weight fractions tending to zero or one have only $e^{o(N)}$ distinct supports. Subsequence compactness therefore also rules out a larger leading rate by oscillating weights. No numerical evidence or formal resolution is claimed.

## Dead ends

For the unrestricted upper bound, a uniform draw from a disjunct family has coverage probability exactly $1-(1-1/T)^d$ with replacement for $T>d$, entirely from repeated targets. A rowwise entropy optimizer need not couple draws from that family. The distance argument loses control for a family exponentially sparse in its layer, and containers can still hold exceptional designs. Reserving one extra column repairs small residuals but leaves a gap between the two deletion thresholds. Neither equality at threshold nor the unrestricted order is settled.

## References

- No previous attempt filenames. Checked `problems/cover-free-family-rate.md`, `proposed-problems/open_problems_v1.md` §149 and repository searches for cover-free families, disjunct matrices and superimposed codes.
- D'yachkov et al., [published 2014 paper](https://nikitapolyanskii.com/writings/2014-25-bounds-disjunctive/paper.pdf), (4)–(8), Theorems 2 and 4 and Remark 1. Checked the [erratum listing](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=2208&wshow=paper) and [withdrawal notice](https://arxiv.org/abs/1401.0050) identifying the faulty Theorem 4 proof. I do not use the claimed logarithmic improvement.
- Mizunuma and Fujiwara, [§II, (1)](https://arxiv.org/pdf/2601.09362) on the conventional gap. Huang–Liu [abstract](https://arxiv.org/pdf/2610.22021) and Hu–Zhang [abstract](https://arxiv.org/pdf/2610.24442) concern the first size exceeding the row count. Alon–Gilboa–Gueron [abstract](https://arxiv.org/abs/1803.07591) concerns one random cover.
- Hązła, Holenstein and Mossel, [Theorem 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol060-approx-random2016/LIPIcs.APPROX-RANDOM.2016.34/LIPIcs.APPROX-RANDOM.2016.34.pdf). Saxton and Thomason, [Definition 3.2 and Corollary 3.6](https://arxiv.org/pdf/1204.6595). [Bounded differences inequality](https://web.stanford.edu/class/stats300b/Slides/06-concentration.pdf).
- Web searches included 2026 disjunct matrix rate bounds, random constant-weight disjunctness thresholds, cover-free expurgation, random code thresholds, same-set hitting and hypergraph containers. I found no matching arbitrary-deletion converse in the sources checked. This goes beyond single-cover alteration within this ensemble. Priority is unverified.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
