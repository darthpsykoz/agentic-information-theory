---
problem: brascamp-lieb-stability
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

On the domain where the stated deficit is finite, the KL exponent is zero if the projections in geometric form fail to commute, one for commuting projections with at least two distinct joint eigenspaces, and infinite in the trivial case. I give the optimal linear constant in the middle case. For every nontrivial datum the joint-density $L^1$ exponent is $1/2$ and the $W_2$ exponent is zero.

## Approach

Pass to geometric form and separate the directions forced to be Gaussian from the arbitrary product factors. A random common Gaussian scale costs at most the entropy of its label times a datum constant, even if almost all variance comes from a vanishing fraction of the mass. When all factors are arbitrary, use normal polymatroid domination to optimize the ratio of total correlation to the fractional partition gap.

## Claims

Use geometric coordinates with orthogonal projections $P_j$ onto $E_j$, $\sum_j c_jP_j=I$, and omit zero outputs. Let $V_1,\ldots,V_r$ be the nonzero simultaneous eigenspaces indexed by distinct binary eigenvalue patterns, $U=(\bigoplus_i V_i)^\perp$, and $A_j=\{i:V_i\subset E_j\}$. Write $C=\sum_j c_j$.

1. **[proved]** If $U\ne0$ (equivalently some projections do not commute), then $\alpha^*=0$. Even among smooth centered laws of covariance $I$ in geometric coordinates, KL distance to the full extremizer set is unbounded at arbitrarily small deficit.
2. **[proved]** If $U=0$ and $r\ge2$, then $\alpha^*=1$ with best constant
   $$K_*=\max_{S\subseteq[r],\ |S|\ge2}
   \frac{|S|-1}{\sum_{j:A_j\cap S\ne\varnothing}c_j-1}.$$
   If $U=0$ and $r\le1$, every admissible law extremizes and all three exponents are infinite.
3. **[proved]** Outside that trivial case the $W_2$ exponent is zero even with covariance fixed as in Claim 1.
4. **[proved]** Outside the trivial case the $L^1$ exponent is exactly $1/2$. The upper estimate uses Ammari's preprint Theorem 1.4. For commuting projections one can take $\sqrt{2K_*}$ directly.

## Details

**Common reduction.** Finite second moment bounds differential entropy from above. A finite real value of the displayed deficit requires finite entropies. Conversely finite joint entropy suffices since KL to a standard Gaussian is then finite and decreases under projections. For density $p$ and output densities $f_j$ put $F=\mathrm{BL}^{-1}\prod_j f_j(B_jx)^{c_j}$ and $Z=\int F\le1$. Then $Z>0$ since $F>0$ almost surely under $p$, and
$$\delta=\int p\log(p/F)=D(p\|F/Z)-\log Z.$$
Thus equality implies functional extremality and $p=F$. By Bennett–Carbery–Christ–Tao, Propositions 6.5 and 3.6, we may make invertible input and output changes to geometric form, identifying output spaces isometrically with $E_j$ and taking $\mathrm{BL}=1$. Jacobians cancel in the deficit identity, KL and $L^1$ are invariant, and $W_2$ changes by bounded factors in both directions. The criterion therefore works with any such normalization.

Valdimarsson's Theorem 12, applied to a normalized functional extremizer tuple $g_j$, gives
$$q(x)=\prod_j g_j(P_jx)^{c_j}
 =\gamma_U(x_U)\prod_i u_i(x_i),$$
with normalized arbitrary densities $u_i$ on $V_i$ and a Gaussian on $U$ whose covariance commutes with the restricted projections. Indeed the independent factors occur with total weight one each, and the Gaussian quadratic forms are scalar on each member of an orthogonal critical decomposition of $U$. A critical space $W$ reduces every projection since $\dim W=\sum_j c_j\operatorname{tr}(P_WP_j)\le\sum_j c_j\dim P_jW$ forces equality termwise, so all nonzero singular values of $P_j|_W$ equal one. Thus the projected Gaussian factors multiply to the indicated Gaussian by $\sum c_jP_j=I$. Also $q$ has marginals $g_j$, either by this factorization or by varying $g_j$ to $g_j(1+t b)$ for bounded $b$ and differentiating the BL ratio at zero. Such $q$ belongs to the extremizer set whenever moments and entropies are finite, by the deficit identity. Otherwise it is an $L^1$ limit of such extremizers by truncating and renormalizing each $u_i$ on $\{|x_i|\le k,\ u_i\le k\}$, using the converse of Theorem 12. Simultaneous orthogonal diagonalization gives the commutation criterion.

**Claim 1.** Take $X=RG$ with $G$ standard Gaussian independent of $R$, which equals $\varepsilon$ with probability $1-\varepsilon$ and $b=\sqrt{(1-(1-\varepsilon)\varepsilon^2)/\varepsilon}$ otherwise, $0<\varepsilon<1/2$. Then $\mathbb E R^2=1$. For any rank-$d$ orthogonal projection $P$,
$$h(PX)=h(G_d)+d\,\mathbb E\log R+I(R;PX),$$
where $G_d$ is standard Gaussian in dimension $d$. Hence $0\le\delta\le C H_2(\varepsilon)$ by scaling balance, with binary entropy in nats. Every extremizer projects onto a Gaussian along any unit vector in $U$. By data processing and Gaussian moment matching, KL distance is at least
$$D(RG_1\|G_1)=-\mathbb E\log R-I(R;RG_1)
\ge -(1-\varepsilon)\log\varepsilon-\tfrac{\varepsilon}{2}\log(1/\varepsilon)-H_2(\varepsilon)\to\infty.$$
For example take the three lines in the plane at angles $0,\pi/3,2\pi/3$ with weights $2/3$. Their projections sum to $3I/2$ and have no common eigenvector. Every line projects nontrivially to at least two outputs, so the datum is even simple.

**Claim 2.** Here the outputs are block subsets and $\sum_{j:i\in A_j}c_j=1$. Put $h_T=h(X_T)$ and $h_\varnothing=0$. The extremizers are exactly block products within the domain, so the KL infimum is $T_c=\sum_i h_{\{i\}}-h_{[r]}$ by the KL chain rule, attained by the product of marginals. Distinct patterns and positive weights imply that the union of the incident index sets for any two blocks has weight strictly greater than one. Thus $K_*$ is finite.

To show $K_*\delta-T_c\ge0$, add $M|T|$ to $h_T$ for $M$ large enough to make every inclusion increment nonnegative. This preserves both expressions by balance and gives a polymatroid by nonnegativity of conditional mutual information. By Abo Khamis–Kolaitis–Ngo–Suciu, Lemma 3.10, we can decrease it pointwise while preserving all singleton and full-set values to obtain a nonnegative linear combination of profiles $e_S(T)=\mathbf1_{S\cap T\ne\varnothing}$ for nonempty $S$. This can only decrease the deficit and preserves $T_c$. On $e_S$ the two quantities $\delta,T_c$ are respectively the denominator and numerator in the formula, both zero for singletons. This proves the bound globally.

For a maximizing $S$, give each block independent uniform noise on its unit cube and translate the first coordinate in every block of $S$ by twice the same independent Bernoulli bit of bias $t$. Disjoint supports give $h_T=H_2(t)e_S(T)$ exactly. Sending $t\downarrow0$ proves sharpness even locally and rules out higher powers. The constant is independent of block dimensions, but for $A_j=[r]\setminus\{j\}$ with weights $1/(r-1)$ it is $(r-1)^2$. With at most one block the product condition is vacuous.

**Claim 3.** Use the same $RG$ as in Claim 1. If $U\ne0$, its indicated scalar projection converges weakly to zero while its second moment stays one. Gaussians approaching it in $W_2$ would have means tending to zero and variances tending to one, contradicting weak convergence. Otherwise project to one coordinate in each of two blocks. Under the joint law the $L^2$ norm of the 1-Lipschitz function $\min(|x|,|y|)$ equals $(\mathbb E\min(G_1^2,{G'_1}^2))^{1/2}>0$ for independent normals. Under the product of its marginals the squared norm is at most $(\mathbb E R\,\mathbb E|G_1|)^2\to0$ by $\min(x^2,y^2)\le|xy|$. The norm difference lower bounds $W_2$ by the triangle inequality in every coupling. Distance to any product is at least half the distance to the product of marginals, since coupling each marginal separately costs in total at most the joint squared transport cost. This proves the claim.

**Claim 4.** Write $H(a,b)=\|\sqrt a-\sqrt b\|_2$. Jensen gives $\int\sqrt{pF}\ge e^{-\delta/2}$, hence $H(p,F)^2\le\delta$. Ammari's theorem supplies a normalized extremizing tuple with $a\sum_j c_j H(f_j,g_j)^2\le1-Z\le\delta$ for a datum constant $a>0$. With $q$ as above, on $p>0$,
$$ (\sqrt p-\sqrt q)_+
\le |\sqrt p-\sqrt F|+\sqrt p\sum_j (1-\sqrt{g_j/f_j})_+(P_jx). $$
Indeed set $s_j=\sqrt{g_j/f_j}(P_jx)$ and $u=\prod_j\min(1,s_j)^{c_j}$. Then $\sqrt q\ge u\sqrt F$ and $1-u\le\sum_j(1-s_j)_+$ since $c_j\le1$ by geometricity. Use $\sqrt p-u\sqrt F=u(\sqrt p-\sqrt F)+(1-u)\sqrt p$. In the reverse direction on $q>0$, bound $(\sqrt q-\sqrt p)_+$ by $|\sqrt F-\sqrt p|+(\sqrt q-\sqrt F)_+$ and use the reversed ratios with prefactor $\sqrt q$. Denominators are positive almost surely under the respective laws by their marginal identities. Taking the appropriate side pointwise and applying Cauchy–Schwarz to the sums gives
$$H(p,q)\le\sqrt\delta+\sqrt{m\sum_j H(f_j,g_j)^2}
\le (1+\sqrt{m/(a\min_j c_j)})\sqrt\delta.$$
Here the two one-sided squared marginal errors sum to the full squared error. Thus use $\|p-q\|_1\le2H(p,q)$ and the approximation above. In the commuting case Pinsker and Claim 2 suffice.

For sharpness perturb the standard Gaussian density by a factor $1+t b$ with $b$ bounded and centered. Then $\delta\le D(p\|\gamma_n)\le t^2\mathbb E_{\gamma_n}b^2$ by geometricity (subtract the weighted projected KLs) and $\log u\le u-1$. If $U\ne0$, on one scalar coordinate there take $b$ to be the residual of $\cos(2x)$ after orthogonal projection onto $\operatorname{span}(1,\cos x)$ in Gaussian $L^2$. This even residual is nonzero. For the scalar characteristic function $\phi$, $|\phi(2)|-|\phi(1)|^4$ vanishes on every Gaussian and changes from zero to $t\mathbb E b^2$ for small positive $t$. This functional is 5-Lipschitz in density $L^1$. Otherwise take $b$ the product of signs on two distinct blocks' first coordinates. Their sign covariance is $t$, vanishes on products and is 3-Lipschitz in $L^1$. Both cases force distance at least a positive multiple of $t$.

## Verification

First attempt, no prior filenames. The problem was open with Lean status pending and no paired statement. This is an unverified mathematical solution claim only. Checked the mixture covariance, the sign of the normal domination step, repeated output patterns, the single-block case and sharpness as the deficit vanishes. No numerical evidence is used.

## Dead ends

Functional stability alone cannot control forward KL. The small broad component in Claim 1 carries almost all the second moment. Finite second moment also does not guarantee a defined entropy difference. For example the density $1/(x\log^2 x)$ on $(0,e^{-1})$ has entropy $-\infty$ and the identity datum gives an indeterminate subtraction. No extension to such undefined values is assumed. The general $L^1$ coefficient above still depends on Ammari's constant. Its optimal value and reverse BL stability are not addressed.

## References

Searched for entropic BL stability and Gaussian mixtures, extremizers and independent subspaces, sharp fractional Shearer stability, recombination inequalities and singleton-preserving normal polymatroids. I found the following ingredients and make no priority claim for their combination.

- [Bennett, Carbery, Christ and Tao](https://arxiv.org/pdf/math/0505065), Propositions 3.6 and 6.5, and [Valdimarsson](https://uni.hi.is/siv/files/2017/07/optimisers.pdf), Theorem 12 and (23), for normalization and equality.
- [Courtade, Fathi and Pananjady](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeFathiPananjady_2018EPIStability.pdf), (12), for the two-scale EPI precedent. Here the narrow scale also vanishes and the common label works for every geometric datum.
- [Abo Khamis et al.](https://homes.cs.washington.edu/~suciu/bag-containment-pods-2020.pdf), Lemma 3.10 and step functions. [Jakhar et al.](https://arxiv.org/pdf/2501.12058), Theorem 3, controls each singleton-versus-rest gap. Claim 2 optimizes the total correlation constant.
- [Ammari](https://arxiv.org/pdf/2611.39551), Theorem 1.4, for functional tuple stability. Checked also the abstract and introduction of [Ammari and Figalli](https://arxiv.org/pdf/2612.02326) on Gaussian approximation. Claim 4 transfers the former estimate to the joint law.
- Related repository checks include `hypotheses/submodularity-deficit-shearer-stability-boolean-cubes.md` (product mixtures) and `attempts/linear-information-inequality-decidability/2026-12-12-codex-parallel-r1-d.md` (normal witnesses for other negative terms).
