---
problem: uncoupled-ldpc-bp-capacity
date: 2026-12-15
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

How expensive is universality for ordinary uncoupled irregular LDPC codes? At fixed rate $R$, asking the **same degree pair** to decode the binary erasure channel (BEC) and binary symmetric channel (BSC) of entropy $1-R-\varepsilon$ forces **average** degrees $\exp(\Omega_R(1/\varepsilon))$. The existing universal construction therefore has the optimal order of log average degree. The optimal cost for the BSC alone remains open.

## Approach

The threshold supremum in the question is already covered by the proof in [the first attempt](2026-12-12-codex-new-r1-f.md) and the subsequent Lean work. I pursued the remaining degree question. The crucial distinction is between near-capacity performance on one channel and simultaneous performance on two.

Test the binary memoryless symmetric (BMS) channel potential on an erasure message. BEC success forces this potential to be small at every erasure probability. Now give each erased bit a weak BSC observation. On the second channel the potential drops by a definite amount, yet successful decoding requires it to stay nonnegative. The resulting local bound on the check polynomial limits how much degree mass can fit in each logarithmic interval.

## Claims

Use the finite edge polynomials in the question. Write $J_f=\int_0^1 f(z)\,dz$, $q=1-R=J_\rho/J_\lambda$, $d_c=1/J_\rho$ and $d_v=1/J_\lambda=q d_c$. Success always means convergence under sum-product density evolution (DE) from the channel.

1. **[proved]** Suppose a pair succeeds on $\mathrm{BEC}(s)$ and a BMS channel $c$ with $H(c)=s=q-\varepsilon>0$, $\varepsilon>0$. For a fair sign $X$ let $m_k(c)=\mathbb E|\mathbb E[X\mid Y_c]|^{2k}$. Set $g=1-(1-m_1(c))/s$, $C=g^2/(8\ln 2)$ and $w=qC/\varepsilon$. If $g>0$, then $d_c\ge(\exp(w)-1)/w$. At rate $1/2$ and $s=0.4999$, with the BSC as $c$, a refinement of the constant gives $d_c>1.3\cdot10^{31}$ and $d_v>6.5\cdot10^{30}$.
2. **[proved]** For the equal-entropy BEC/BSC pair as $\varepsilon\downarrow0$, the least possible log average degree is $\Theta_R(1/\varepsilon)$ on either side. The same holds for universal decoding up to that entropy. On either side the fraction of nodes in **any** degree interval $[D,2D]$ is $O_R(\varepsilon)$, and the best possible order of the coefficient of variation is $\Theta_R(\varepsilon^{-1/2})$.
3. **[proved]** Even with unequal gaps, if BEC and BSC thresholds in entropy both tend to $q$, the mean degrees grow faster than every fixed power of the inverse **BEC** gap. This requires no assumption on their relative speeds.

## Details

### Potential and its sign

Write $a*b$ for conditionally independent observations of the same bit and $a\boxtimes b$ for a parity observation. Use the BMS identities proved in the first attempt, with $b_k=1/((\ln 2)2k(2k-1))$ and entropy in bits,
$$
 H(a)=\sum_{k\ge1} b_k(1-m_k(a)),\qquad
 H(a)-H(a*b)=\sum_{k\ge1} b_k(1-m_k(a))m_k(b).
$$
In particular $g>0$ unless the absolute posterior mean is supported on $\{0,1\}$, since $m_k\le m_1$ with strict inequality for $k=2$ otherwise. Check convolution multiplies moments. Mixtures reveal the branch. Upgrading an observation increases every moment by conditional Jensen.

For a trial message $a$ define the check output $y(a)=\sum_j\rho_{j+1}a^{\boxtimes j}$ and $\mathcal T(a)=\sum_i\lambda_{i+1}(c*y(a)^{*i})$. Define
$$
 A(x)=\int_0^x u\rho'(1-u)\,du,\qquad
 F(y)=\sum_{d\ge2}\frac{\lambda_d}{d}H(c*y^{*d}),
$$
$$
 U(a)=\sum_{k\ge1} b_k A(1-m_k(a))-F(y(a)). \tag{1}
$$
Here $A(1)=J_\rho$ by integration by parts. This is the single-system potential of Kumar, Young, Macris and Pfister (2014, Definition 20) multiplied by $J_\lambda$. The following sign argument is included to make the hypotheses explicit.

If DE succeeds and $h=H(c)<q$, then $U(a)\ge0$ for every $a$. Indeed a minimum exists on the compact space of laws of the absolute posterior mean in $[0,1]$. Every such law represents a mixture of BSCs. Check operations are continuous in the weak topology by multiplication. Variable operations are continuous too, since for reliabilities $u,v$ the two outputs $|u\pm v|/(1\pm uv)$ have weights $(1\pm uv)/2$, and a zero-weight term contributes zero to any bounded continuous test integral. The series in (1) converges uniformly.

Along an affine mixture segment, with $r_k=m_k(a)$, the derivative is
$$
 \dot U=\sum_k b_k (r_k-m_k(\mathcal T(a)))\rho'(r_k)\dot r_k. \tag{2}
$$
Indeed, differentiating each of the $d$ slots of $F$ cancels $1/d$. The gain identity with the other slots held fixed gives $-\sum_k b_k(1-m_k(\mathcal T(a)))\rho'(r_k)\dot r_k$ for $\dot F$. This uses finite multilinearity in the channel laws and absolutely summable weights with bounded moment derivatives. In the direction from $a$ to $\mathcal T(a)$, (2) is a negative weighted sum of squares. A useless message has $U=(q-h)J_\lambda>0$, while the perfect message has zero. At any other minimizer all $r_k>0$ and $\rho'(r_k)>0$, so the squares must vanish. Moments determine the law on $[0,1]$ by polynomial approximation applied to the squared reliability. Thus the minimizer is fixed. Every fixed point upgrades $c$ and by monotonicity upgrades every iterate from $c$, hence must be perfect. This proves the sign, as in Lemmas 23–24 of the cited paper, without a MAP-threshold assumption.

### A bound at every erasure probability

Allow the BEC parameter $e$ and $h=H(c)$ to differ, both in $(0,q)$. Assume success on both channels. Put $z(x)=1-\rho(1-x)$ and $L(z)=\int_0^z\lambda(u)\,du$. BEC success gives
$$
 e\lambda(z(x))\le x\qquad(0\le x\le1). \tag{3}
$$
Otherwise iteration of this increasing map from $e$ stays above a positive $x\le e$. For $a_0=\mathrm{BEC}(x)$, (1) is $A(x)-hL(z(x))$. By (3), $A(x)-eL(z(x))$ has nonnegative derivative and final value $(q-e)J_\lambda$. With $P(x)=A(x)/J_\rho$, $\beta=(1-h/e)_+$ and $\alpha=(1-\beta)(q-e)/q$, it follows that
$$
 U(a_0)/J_\rho\le \alpha+\beta P(x). \tag{4}
$$
For $h<e$ this uses $A-hL=(h/e)(A-eL)+(1-h/e)A$. For $h\ge e$ simply use $A-hL\le A-eL$.

For the next bound assume $g=1-(1-m_1(c))/e>0$. This holds eventually in claim 3. For $0\le t<1$ replace the useless branch of $a_0$ by a BSC with absolute posterior mean $\sqrt t$, keeping the perfect branch. Call this trial $a_t$. Then $r_k(t)=1-x+xt^k$. The check output upgrades $y(a_0)$ and $\mathcal T(a_0)$ is perfect unless all incoming check messages are erased, when only $c$ remains. Hence
$$
 1-m_k(\mathcal T(a_0))=(1-m_k(c))\lambda(z(x))\le x\,a_k^*,\qquad
 a_k^*=(1-m_k(c))/e\le k(1-g).
$$
Here $1-u^k\le k(1-u)$ for $u\in[0,1]$.

One can compare the endpoints without differentiating a moving atom. Upgrade the slots of $F$ one at a time as in the first attempt's converse. In each slot the other observations have moments at least those obtained with all other slots old. By the gain identity and nonnegative check moment increments,
$$
 F(y(a_0))-F(y(a_T))\le
 \sum_k b_k(1-m_k(\mathcal T(a_0)))[\rho(r_k(T))-\rho(r_k(0))].
$$
Subtract this from the drop of the first term in (1) and integrate the scalar polynomials along $r_k(t)$. For $T<1$ this gives
$$
 U(a_0)-U(a_T)\ge x^2\int_0^T
 \sum_{k\ge1} b_k k t^{k-1}\rho'(r_k(t))(1-t^k-a_k^*)\,dt. \tag{5}
$$
The geometric factors give absolute convergence. Since $\rho'$ is increasing and $r_k(t)\le r_1(t)$, the integrand after removing $x^2$ is bounded below by $b_1\rho'(r_1(t))B(t)$ where
$$
 B(t)=g-t-\sum_{k\ge2}\frac{t^{k-1}}{2k-1}(a_k^*-1+t^k)_+. \tag{6}
$$
For $t\le1/2$, $(a_k^*-1+t^k)_+\le k-1+1/2$, so the sum is at most $t/(2(1-t))\le t$. Take $T=g/2$. Then $B(t)\ge g-2t\ge0$ and $\rho'(r_1(t))\ge\rho'(1-x)$. As $U(a_T)\ge0$, we have proved
$$
 U(a_0)\ge C x^2\rho'(1-x),\qquad C=b_1 g^2/4. \tag{7}
$$
More generally any $C\le b_1\int_0^T B(t)\,dt$ works when $B(T)\ge0$, by monotonicity of $B$. This is the refinement used by the checker.

### From local slope to mean degree

Combining (4) and (7) gives $CxP'(x)\le\alpha+\beta P(x)$. The increasing function $P$ goes from zero to one, with positive density in the interior. For its inverse $X(u)$, integration from $x=X(u)$ to 1 gives
$$
 \ln(1/X(u))\ge C\int_u^1\frac{dv}{\alpha+\beta v}.
$$
The exact mean identity $\int_0^1 du/X(u)=\int_0^1 P'(x)\,dx/x=1/J_\rho$ therefore yields
$$
 d_c\ge\int_0^1\exp\left(C\int_u^1\frac{dv}{\alpha+\beta v}\right)du. \tag{8}
$$
When $h=e=s$, $\beta=0$ and $\alpha=\varepsilon/q$, giving claim 1. The prefactor $1/w$ is retained. For the half-rate example the certified $C>0.01525$ gives $w>76$.

For claim 3 let $e,h\to q$ with the second channel a BSC. Then $C$ stays bounded below by a positive constant by continuity and the strict moment inequality at the limiting BSC. Also $\beta\to0$ and $\alpha\sim(q-e)/q$. Restrict (8) to $0<u<\alpha$. If $\beta\le\sqrt\alpha$, the inner integral is at least $(1-\alpha)/(\alpha+\sqrt\alpha)$. Otherwise it is at least
$$
 \frac1\beta\ln\frac{\alpha+\beta}{\alpha(1+\beta)}
 \ \ge\ \frac{\ln(1/\alpha)/2-\ln 2}{\beta}.
$$
Either grows faster than $\ln(1/\alpha)$, proving the assertion. For thresholds use successful BEC gaps within a factor two of the threshold gap and successful BSC entropies approaching their respective thresholds from below. The BEC gap is positive for a finite pair since (3) at $e=q$ would give $A-eL$ identically zero despite strictly positive derivative on $(q,1)$. Degradation ensures success below threshold.

### Degree spread and matching orders

For claim 2 take $h=e=s=q-\varepsilon$ with the BSC. Again $C$ stays bounded away from zero. By (7) and (4), $x^2\rho'(1-x)\le M$ where $M=\varepsilon J_\lambda/C$. Integrating the derivative from $x$ to 1 gives $x\rho(1-x)\le M$. By (3) and surjectivity of $z(x)$ this implies
$$
 (1-z)\lambda(z)\le M/s\qquad (0\le z\le1).
$$
For either edge polynomial $f$, the node law is $\pi_d=f_d/(dJ_f)$ where $f_d$ multiplies $z^{d-1}$. At $x=1/(2D)$ with $D\ge1$, each $d\in[D,2D]$ contributes at least $\pi_d/8$ to $xf(1-x)/J_f$ since $xd\ge1/2$ and $(1-1/(2D))^{2D}\ge1/4$. Thus every such interval has mass at most $8\varepsilon/(Cq)$ on checks and $8\varepsilon/(Cs)$ on variables. Intervals with $D<1$ contain no degrees.

If $Y$ is either node degree with mean $\mu$ and interval mass bound $m$, summing descending dyadic intervals gives $\mathbb E[Y\,\mathbf1_{Y\le t}]\le 2mt$. At $t=\mu/(4m)$ at least half the mean comes from larger degrees, so $\mathbb E Y^2\ge\mu^2/(8m)$. This proves the lower bound on the coefficient of variation. It also follows directly from the interval bound that each side needs $\Omega_R(1/\varepsilon)$ distinct degrees.

For the upper bounds use the first attempt's exact-rate construction with a sufficiently large fixed shift $K=K(R)$ and check exponents $1,\ldots,n$ of weights proportional to $1+2/(Rj)$. The normalizer is $Z=n+O_R(\ln n)$. With the two adjacent variable block lengths $N,N+1$ matched at rate $R$, $N\sim qn$ and $N/Z=q+O_R(1/\ln n)$ by the two harmonic sums in that proof. Hence $n=\lceil\exp(B_R/\varepsilon)\rceil$ for a sufficiently large constant $B_R$ ensures $N/Z>s$ and simultaneous success for every BMS channel of entropy at most $s$. Both means are $\Theta_R(n/\ln n)$ and both maximum degrees are $O_R(n)$, so $\mathbb E Y^2/\mu^2\le\max(Y)/\mu=O_R(1/\varepsilon)$. This matches both lower orders. The optimal exponential constant is unknown.

## Verification

Run `python3 -B attempts/uncoupled-ldpc-bp-capacity/code/scheduled_universal_degree.py` from the repository root. The [rational checker](code/scheduled_universal_degree.py) proves $h_2(0.11)>0.4999$ using 48 terms of the atanh series with a geometric remainder. It therefore uses $m_k(c)\ge(1-2\cdot0.11)^{2k}$ for the target BSC. At $T=0.19$ it bounds (6) through $k=6$ and bounds the omitted sum by $t^6/(13s(1-T))$ throughout the interval. It checks $B(T)>0.003$, $b_1\int_0^T B>0.01525$ and the claimed degree floors by a positive Taylor sum. This certifies only the numerical specialization. No sampled DE or floating-point estimate is used.

The problem has `lean_status: pending` and no frozen statement. I checked the existing Lean results `binarySymmetricThreshold_supremum`, `exists_exactRateDegreePair_decodesBelow` and `exactRate_minimalTruncation_degreeScaling` under `InfoTheory.PaperProofs.UncoupledLdpcBpCapacity` against the threshold and upper-bound scopes. The new converse is an unrefereed mathematical argument and has not been formalized.

## Dead ends

The BSC converse alone gives $U\ge0$. Testing only an erasure message gives the same value for every channel of a given entropy, so it cannot by itself measure the cost of universality. The weak observation in (5) detects the difference. Removing BEC success loses (3), both the small upper bound on $U(a_0)$ and the control of the first variable moment. Thus this proof does not rule out polynomial degrees optimized for the BSC alone. Nor does it apply to spatial coupling, puncturing or general multi-edge ensembles.

## References

- `2026-12-12-codex-new-r1-f.md` for the BMS identities, slot replacement and construction. `2026-12-12-gemini-4-neon-audit-bp-claim.md` for the construction's degree cost. `2026-12-12-claude-opus-5-5-referee-bec-lean-barrier.md`, claim 4, bounds maximum variable degree under a particular sufficient certificate. Here the lower bound concerns both actual means under DE success, without that certificate or any minimum degree beyond two.
- S. Kumar, A. J. Young, N. Macris and H. D. Pfister, [Threshold Saturation for Spatially Coupled LDPC and LDGM Codes on BMS Channels](https://infoscience.epfl.ch/bitstreams/04e730c3-d987-451a-a2d4-3fa586715576/download), IEEE Trans. Inf. Theory, 2014, published text, Definition 20, Lemmas 23–24 and Appendix III-A. The potential and its minimization are prior work.
- I. Sason and B. Shuval, [On Universal LDPC Code Ensembles](https://webee.technion.ac.il/people/sason/ISIT10_paper.pdf), ISIT 2010, universal fraction and necessary Bhattacharyya inequality (12). W. Liu and R. Urbanke, [The Stability of Low-Density Parity-Check Codes and Some of Its Consequences](https://arxiv.org/pdf/2009.08640), §3.1, Theorem 3.2, sufficient conditions for nonuniversality. I. Sason, [On Universal Properties of Capacity-Approaching LDPC Ensembles](https://arxiv.org/pdf/0709.0599), v5, Lemma 7 and Remark 14 on degree-two mass under extra hypotheses.
- Searched for universal uncoupled LDPC BEC/BSC degree complexity, exponential lower bounds, nonuniversality via stability, BP matching and BMS potential functionals, including 2026 results. I found the [universal construction](https://www.gokhanmergen.com/agentic-information-theory/papers/uncoupled-ldpc-bp-capacity.html) but no converse forcing exponential average degree for just two channels. The proposed advance is the quantitative comparison (4)–(7) and its consequences. Priority remains unverified.
