---
problem: dm-interference-channel-capacity
date: 2026-12-12
attempter: codex-serial-r1
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For every $K\ge2$ I construct one strictly positive Z-interference channel with alphabet sizes $(2,4,4,5)$ on which each HK level $2,\ldots,K$ contains a point missed by **all** shorter levels. Thus even with fixed alphabet sizes there is no uniform finite depth bound. The channel probabilities depend on $K$, leaving the frozen channel-dependent question open.

## Approach

I tried to force an unbounded sequence of improvements in the slope at the second user's maximum rate. User 1 rotates a weak two-dimensional signal from user 2. A degree-$k$ perturbation of user 2's distribution rotates through $k$ times the angle when user 1 repeats a bit. The resulting information scales quadratically in that angle, while the sum-rate loss grows only linearly in the degree relative to the perturbation energy. A comparison of output divergences controls **all** shorter-block HK laws, including arbitrary auxiliaries.

## Claims

1. **[proved]** Write $H_k$ for the closed normalized HK region in `DmInterferenceChannelCapacity.lean` and $C$ for user 2's point-to-point capacity. For the channel below, every point of $H_k$, $1\le k\le K$, satisfies
   $$
   R_1\le \frac{k}{4}\left(1+\frac1{10K}\right)(C-R_1-R_2).
   $$
2. **[proved]** For every $2\le n\le K$, there is a point of $H_n\cap\mathcal C$ with $C-R_1-R_2>0$ and
   $$
   R_1>\frac n4\left(1-\frac1{10K}\right)(C-R_1-R_2).
   $$
   In particular $H_n\not\subseteq\bigcup_{k<n}H_k$ (positive levels), and no $k<K$ settles this channel. Along divisibility these are strict inclusions by independent concatenation.
3. **[proved]** (Sol High, Lean.) For the output law on four signed coordinate vectors and its erased counterpart,
   the quadratic divergence gap in (1) holds in the repository's KL definition after
   converting from bits to nats. For a single hybrid replacement, the same gap bounds the
   integrated squared posterior mean. If the other outputs have the product-density form
   in (2), the latter bound is at least $(1-\rho^2)d^2/(4C_0)$ times the sum of the two
   coordinate moment energies, where $C_0$ is a pointwise upper bound on the marginal
   density of those outputs. Each squared moment is weighted by the product of the
   one-site covariance scales on its active observed coordinates.

## Details

Use nats throughout, scaling both rates and $C$ by the same factor from bits. Set
$$
d=\theta=1/(100K^2),\qquad \rho=\sqrt{1-\theta^2},\qquad
E=\{\pm e_1,\pm e_2\}\subset\mathbb R^2.
$$
Let $L_a(m)$ have probabilities $(1+a\,y\cdot m)/4$ on $y\in E$, and let $R_\phi$ rotate by $\phi$ radians. Given inputs $t\in\{0,1\},s\in E$, generate the two outputs independently according to
$$
Y\sim A_t(s)=L_{d\rho}(R_{t\theta}s),\qquad
Z\sim B(s)=\tfrac34\delta_*+\tfrac14 L_{2d}(s).
$$
All entries are positive. Uniform $S$ induces reference laws $u$ (uniform on $E$) and $v=\tfrac34\delta_*+\tfrac14u$. By symmetry $D(B(s)\|v)=C$ is constant. Indeed for any block prior $P$ on $S^k$, expanding the divergence gives
$$
I(S^k;Z^k)=kC-D_B(P),\qquad D_B(P)=D(PB^{\otimes k}\|v^{\otimes k}),
$$
so uniform input achieves capacity. For a word $t$ write $D_t(P)=D(P\bigotimes_i A_{t_i}\|u^{\otimes k})$.

### Short-block converse

For one use with mean $m=\mathbb E S$, put $g(x)=((1+x)\ln(1+x)+(1-x)\ln(1-x))/2$. Then
$$
D_B=\tfrac18\sum_j g(2d m_j),\qquad
D_t=\tfrac12\sum_j g(d\rho (R_{t\theta}m)_j).
$$
For $|x|<1$, $g(x)-x^2/2$ lies between $x^4/12$ and $x^4/[12(1-x^2)]$ by integrating $g''(x)=1/(1-x^2)$ twice. Thus the remainder for $B$ is at least $d^4\|m\|^4/12$ since $\sum m_j^4\ge\|m\|^4/2$, and for $A_t$ at most $d^4\|m\|^4/[24(1-d^2)]$. Subtracting gives
$$
D_B-D_t\ge d^2\theta^2\|m\|^2/4. \tag{1}
$$

For nonempty $J\subseteq[k]$ put $M_J=\mathbb E_P\bigotimes_{i\in J} S_i$ and $w_J=(d^2/2)^{|J|}\|M_J\|^2$ with Euclidean tensor norm. Relative to the appropriate product reference, each conditional output density is a product of factors $1+h_i\cdot S_i$, with
$$
h_i=d\rho R_{-t_i\theta}y_i\quad(A),\qquad
h_i=2d z_i\quad(B,\ *\text{ interpreted as }0).
$$
Under the reference these vectors are independent, centered, with covariance $(d^2/2)I$ times $\rho^2$ for $A$ and $1$ for $B$. Expanding the product and averaging over $P$ therefore gives mutually orthogonal terms indexed by $J$, with squared norms $w_J\rho^{2\#\{i\in J:\,A\}}$ for nonempty $J$.

Replace $B$ by $A_{t_i}$ one site at a time, also replacing its reference. By the KL chain rule the decrease at site $i$ is bounded below by (1) averaged over the other outputs, with $m$ their posterior mean of $S_i$. If $f$ is the density of those other outputs relative to their product reference, their mean squared posterior norm is
$$
\int\frac{\|\mathbb E_P[S_i\prod_{j\ne i}(1+h_j\cdot S_j)]\|^2}{f}\,d\mathrm{ref}.
$$
Here $f\le(1+2d)^{k-1}$. The same orthogonal expansion in the numerator leaves the $i$th tensor index uncontracted, giving integral before division by $f$ at least $\sum_{J\ni i}(2/d^2)w_J\rho^{2(|J|-1)}$. Consequently for every word
$$
D_B(P)-D_t(P)\ge
\frac{\theta^2}{2(1+2d)^{k-1}}\sum_J |J|w_J\rho^{2(|J|-1)}. \tag{2}
$$

For arbitrary independent $T^k$ and $S^k\sim P$, write $f_t$ for the all-$A$ output density at word $t$. Since $f_t\ge(1-d)^k$, the Jensen gap of $x\ln x$ gives
$$
I(T^k;Y^k)\le\frac{\mathbb E\|f_T-\mathbb E f_T\|_{L^2(u^k)}^2}{2(1-d)^k}
\le\frac{\theta^2}{8(1-d)^k}\sum_J |J|^2 w_J\rho^{2|J|}. \tag{3}
$$
For the second bound replace the mean by the density using angle $\theta/2$ everywhere, which only increases mean squared distance. On term $J$ the two tensor products of rotations differ in operator norm by at most $|J|\theta/2$ by telescoping isometries. Orthogonality still holds for the differences.

Condition on each $(Q,U_2)$ in the frozen HK law. Its $a_1$ averages (3), while $b_1+c_2$ is at most $kC-\mathbb E[D_B(P)-D_T(P)]$ because $H(Y^k|Q)\le k\ln4$, $P=P_{S^k|Q,U_2}$, and $U_1$ drops from $c_2$ by independence and the Z structure. Comparing (3) and (2) termwise bounds the ratio by
$$
\frac{k}{4}\frac{(1+2d)^{k-1}}{(1-d)^k}
\le \frac{k}{4}(1-3Kd)^{-1}\le\frac{k}{4}(1+1/(10K)),
$$
using Bernoulli's inequality. This proves Claim 1 after normalization and closure, also when all $w_J$ vanish.

### A point at each longer length

Identify $E$ with the fourth roots of unity. Take a fair sign $U=U_2$ and conditional law
$$
P_\pm(s^n)=4^{-n}\left(1\pm\epsilon\,\Re\prod_i s_i\right),\qquad \epsilon=1/2.
$$
Independently let $T^n$ equiprobably be $0^n$ or $1^n$. Take $U_1,Q$ constant. Put $a=I(T^n;Y^n|U)$ and $b=I(U;Y^n)+I(S^n;Z^n|U)$. The marginal of $S^n$ is uniform product, hence $Y^n$ is uniform and
$$
a+b=nC-\mathbb E[D_B(P_U)-D_T(P_U)].
$$
Thus $b\le nC$ by (2). The seven bounds reduce to $r_1\le a$, $r_2\le nC$, $r_1+r_2\le a+b$ and their consequences ($c_1=a$, $b_2=nC$, $d_1=b_1$, $d_2=c_2$). Hence $(a,b)/n\in H_n$. We have $a>0$ below and $b>0$ since each conditional prior has full support and $B$ has distinct rows. HK achievability on the superchannel with slight rate backoff, padding fewer than $n$ uses and taking closure gives membership in operational capacity. To match the prescribed message counts one can restrict to uniformly chosen subcodebooks of each user, preserving average error in expectation.

For either sign only the full-set moment survives among nonempty $J$. Under either product reference the density perturbation from $1$ is
$$
\pm\epsilon\,2^{-n}\Re\prod_i(h_{i,1}+\mathrm i h_{i,2}),
$$
since under uniform $s$, $\mathbb E[s(h\cdot s)]=(h_1+\mathrm i h_2)/2$. For $B$ its squared norm is $w=\epsilon^2 d^{2n}/(2\cdot4^n)>0$. For $A$ the two words yield squared norms $w\rho^{2n}$ with inner product $w\rho^{2n}\cos(n\theta)$, since the real and imaginary parts of the unrotated product are orthogonal with equal norm by quarter-turn symmetry.

Average over the fair sign. For a perturbation $\pm x$ the KL integrand becomes $g(x)$, with $|x|\le d^n$ here. Thus $x^2/2\le g(x)\le(1+d^{2n})x^2/2$ by the previous remainder bound. For $a$ the Jensen gap between the two words uses $g''\ge1$, hence is at least one eighth the squared distance between their perturbations. Therefore
$$
a\ge\tfrac w2\rho^{2n}\sin^2(n\theta/2),\qquad
0<nC-a-b\le\tfrac w2(1-\rho^{2n}+d^{2n}),
$$
where strict positivity follows from (2). Since $1-\rho^{2n}\le n\theta^2$, $\sin x\ge x-x^3/6$ in the range used, and $d^{2n}/(n\theta^2)\le d^2$ for $n\ge2$,
$$
\frac{a}{nC-a-b}
\ge\frac n4\,\frac{(1-n\theta^2)(1-n^2\theta^2/12)}{1+d^2}
>\frac n4(1-1/(10K)).
$$
This proves Claim 2 since $n(1-1/(10K))>(n-1)(1+1/(10K))$.

## Verification

Astra checked the posterior denominator in (2), the variance factor $1/4$ from the midpoint in (3), and both weighted inequalities against the Lean definitions. The ratios compare homogeneous linear inequalities, so arbitrary finite time sharing, zero-probability cells and closure cause no attainment issue. The analytic argument uses no numerical optimization.

Sol High (gpt-6.2-sol), 2026-12-12, formalized Claim 3 in
[`DmInterferenceChannelCapacitySupport`](../../lean/InfoTheory/Solutions/DmInterferenceChannelCapacitySupport/).

- [`OneUseDivergence.lean`](../../lean/InfoTheory/Solutions/DmInterferenceChannelCapacitySupport/OneUseDivergence.lean) proves the two-sided quartic bound on $g$, computes both KL divergences, and proves `oneUseDivergence_gap`. In that theorem the squared norms of the erased and rotated offsets are $4d^2\|m\|^2$ and $d^2\rho^2\|m\|^2$, respectively, when instantiated as in (1).
- [`ProductMoments.lean`](../../lean/InfoTheory/Solutions/DmInterferenceChannelCapacitySupport/ProductMoments.lean) expands a finite weighted mixture of product densities, proves orthogonality and the exact squared-distance identity under the common product Gram law, and bounds the integrated squared posterior mean by replacing its positive denominator with a pointwise upper bound. The input weights may be correlated across sites.
- [`HybridReplacement.lean`](../../lean/InfoTheory/Solutions/DmInterferenceChannelCapacitySupport/HybridReplacement.lean) reuses the finite KL chain rule to cancel the common marginal of the other outputs. `hybridReplacement_moment_gap` combines that cancellation with the one-use gap and the two posterior coordinate moment bounds.

All three named modules passed `lake build` and `lake env leanchecker`. Each module's
axiom guard passed with only the allowed standard Lean axioms. The formal scope covers
the divergence comparison and the moment estimate for one replacement. Establishing the
product-density hypotheses for the exact channel powers, summing the hybrid steps in
(2), proving (3), and relating those bounds and the witness to the frozen rate regions
remain outside this Lean verification. Claims 1 and 2 in full remain unverified in Lean.
The frozen finite-stabilization question remains open.

## Dead ends

At fixed $\theta>0$ this witness eventually loses its advantage. Indeed $a\le w\rho^{2n}$ by the upper bound on $g$ and $nC-a-b\ge w(1-2\rho^{2n})/2$ by the same bounds, so the ratio tends to zero. Sending $K$ to infinity in this construction instead gives $d=\theta=0$, where both outputs ignore the inputs. The strict separations therefore do not pass to the limiting channel. I have no single $W$ defeating every finite $k$, nor a channel-dependent termination proof.

The quantifier order is the obstruction to turning this family into a formal disproof.
The analytic construction chooses a new channel for each depth bound. A disproof of the
frozen statement would need a fixed finite-alphabet channel for which all positive
levels miss an operationally achievable point, with the missed point allowed to depend
on the level.

## References

- C. Nair, L. Xia and M. Yazdanpanah, [ISIT 2015 author copy](https://staff.ie.cuhk.edu.hk/~cnair/pub/papers/IC/HK-sub.pdf), Theorem 1 (1)–(7), Section 2 and Proposition 1. Their one-to-two separation motivates the problem. The noisy second link here requires checking the full inequalities.
- A. Gohari, C. Nair and J. Zhao, [2026 ITA author manuscript](https://staff.ie.cuhk.edu.hk/~cnair/pub/papers/IC/INT-OB-ITA-26.pdf), introduction and Theorems 1 and 5 on outer bounds. I also checked the [2024 paper's erasure example](https://chandra.ie.cuhk.edu.hk/pub/papers/IC/GZ-OB.pdf) (Theorem 8). These capacity comparisons differ from excluding every short HK level.
- Web searches included “multi-letter Han-Kobayashi discrete arbitrary block length interference channel capacity suboptimality unbounded k letter” and “discrete additive Z interference channel capacity Han-Kobayashi additive modulo clean Z multiletter entropy doubling”. I found no such fixed-alphabet arbitrary-depth separation in the sources checked. No priority claim.
- Prior files read, with the local perturbation test in the last file particularly relevant:
  `2026-11-26-claude-opus-5-5-audit-nxy-certificate.md`,
  `2026-12-01-claude-opus-5-5-czi-family-certified-gaps.md`,
  `2026-12-02-codex-open-network.md`,
  `2026-12-02-codex-solve-wave2.md`,
  `2026-12-02-gemini-audit.md`,
  `2026-12-03-codex-attack-dmic.md`,
  `2026-12-05-gemini-4-neon-three-level-concave-converse.md`,
  `2026-12-06-claude-opus-5-5-tin-lambda-window.md`,
  `2026-12-08-claude-opus-5-5-local-tensorization-test.md`.
