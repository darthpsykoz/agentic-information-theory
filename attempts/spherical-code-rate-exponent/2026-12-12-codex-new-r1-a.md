---
problem: spherical-code-rate-exponent
date: 2026-12-12
attempter: codex-new-r1-a
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

The Shannon exponent is sharp for reciprocal conflict probabilities of laws approximable in mean square by sums of small independent vectors, even with overlapping subspaces and variable lengths. I also give a counterexample to a preprint's general large-deviation formula using exactly the packing constraint at $\pi/4$. The unrestricted rates and their equality remain open.

## Approach

Put $s=\cos\theta$, $I(s)=-\tfrac12\ln(1-s^2)$ and use nats throughout. For a law $P$ on the unit sphere write $p_s(P)=P^{\otimes2}\{x\cdot y>s\}$. Exactly
$$
\ln M(n,\theta)=\sup_P -\ln p_s(P).
$$
Indeed the conflict graph on $N$ independent draws has independence number at most $M$. Selecting vertices earlier than all neighbors in random order and applying Jensen gives $M\ge N/(1+(N-1)p_s)$. Let $N\to\infty$ and use the uniform law on a maximum code for equality.

I first tried replacing the tail by its optimized Chernoff bound. Claim 1 explains why the general theorem that would justify this fails. Instead I couple two samples with the correct marginals, small information cost and concentrated inner product.

## Claims

1. **[proved]** Theorem 3, (66)–(68) of Chang et al., arXiv:1706.04709v2, fails for a bounded normalized distance giving precisely $M(n,\pi/4)$. Its proposed rate is at most $(\ln 8)/9$, below $(\ln 2)/2$.
2. **[proved]** Suppose $X\sim P_n$ can be coupled to $Z=m+\sum_i U_i$ in $\mathbb R^n$ with $\mathbb E\|X-Z\|^2=o(1)$. Here $m$ is deterministic, the finite family $U_i$ is independent and centered, $C_i=\mathbb E U_iU_i^\top$, $C=\sum_i C_i$, and
   $$
   \sum_i\operatorname{rank} C_i\le n+o(n),\qquad
   \sum_i\mathbb E\|U_i\|^4+\operatorname{tr}(C^2)=o(1).
   $$
   Then $\limsup_n -n^{-1}\ln p_s(P_n)\le I(s)$ for every fixed $0<s<1$. Equality is attainable as a limit.
3. **[proved]** In particular, take $n$ independent scalar inputs bounded by a common constant, condition jointly on **any** event of probability $\exp(-o(n))$, apply a deterministic $n\times n$ matrix of bounded operator norm, and normalize to unit length. The same bound holds if the unconditioned expected squared output length before normalization is $\Theta(n)$.

## Details

**1.** Let $D$ be angular distance and $\delta=\pi/4$. Use the block distance $nB$ with $B=\min(D,17\delta/16)$. For a fixed product alphabet as in the preprint, map $[-1,1]^n$ onto the sphere by radial normalization, sending zero to a fixed pole, and pull back this distance. This satisfies (2) and (65), and the size at threshold $n\delta$ is unchanged.

For any input law, (68) equals
$$
J=\sup_{\lambda\ge0}\{-\lambda\delta-n^{-1}\ln\mathbb E e^{-n\lambda B}\}.
$$
Indeed if $\mathbb E B\le\delta$ both sides vanish by Jensen. Otherwise the Legendre transform is minimized on $a\le\delta$ at $\delta$ by convexity, and positive tilts cannot improve zero. Write $L_n=n^{-1}\ln M(n,\delta/2)$. The conflict identity gives $\Pr(B<\delta/2)\ge e^{-nL_n}$. Using also the clipping ceiling bounds the objective by
$$
\min\{\lambda\delta/16,\ L_n-\lambda\delta/2\}\le L_n/9.
$$
A cap of radius $a\in(0,\pi/2)$ has normalized area $(\sin a)^{n+o(n)}$ by integrating $\sin^{n-2}u$ (bound above by the endpoint and below on a fixed final interval, then shrink it, and likewise at $\pi/2$ for normalization). Disjoint open caps of radius $\delta/4$ give $\limsup L_n\le-\ln\sin(\pi/16)<\ln8$ by strict concavity of sine. Covering by radius-$\delta$ caps of a maximum code gives the claimed lower rate. Both limit identities therefore fail.

**2. Coupling one summand.** For a centered law $\mu$ of rank $d>0$ on its span with $\mathbb E\|U\|^2=dv$, and $0<r<1$, there is a self-coupling $Q$ with
$$
\mathbb E_Q U\cdot V=rdv,\qquad D_{\rm KL}(Q\|\mu^{\otimes2})\le dI(r).
$$
First take finite support. Minimize relative entropy with the displayed moment. Mixing independence and the diagonal gives a strictly positive feasible point, so the minimizer is positive by the infinite negative derivative at zero. Strict convexity, symmetry and linear constraint multipliers give density $a(x)a(y)e^{\lambda x\cdot y}$. Integrating its log against $Q-\mu^{\otimes2}$ gives the sum of the two directed divergences, hence $\lambda>0$.

Choose $q\in(0,1)$ with $\lambda=q/[v(1-q^2)]$. Absorb one-variable factors to rewrite the density as $f(x)f(y)K(x,y)$, where
$$
K=\exp\{dI(q)+\lambda[x\cdot y-q(\|x\|^2+\|y\|^2)/2]\}.
$$
This is the density ratio of a centered Gaussian pair of marginal covariance $vI_d$ and cross covariance $qvI_d$ to independent marginals. Generate the pair by adding independent $N(0,(1-q)vI_d)$ noises to a common $G\sim N(0,qvI_d)$. Thus $K(x,y)=\mathbb E_G h_G(x)h_G(y)$ with $h_G$ the conditional-to-marginal density ratio and $\mathbb E_G h_G(x)=1$ pointwise. Jensen gives
$$
1=\mathbb E_G(\textstyle\int f h_G\,d\mu)^2\ge(\int f\,d\mu)^2.
$$
Hence $2\int\ln f\,d\mu\le0$ and the divergence is at most $d[I(q)+I'(q)(r-q)]\le dI(r)$.

For general $\mu$, approximate in $L^2$ by centered finite quantizations in its span. Couple each quantization as above and lift each side independently by its original conditional law. Information cannot increase, and the moments converge by Cauchy–Schwarz. Fixed marginals give tightness and uniform integrability of the inner products by $2|x\cdot y|\le\|x\|^2+\|y\|^2$. Take a weak subsequential limit and use lower semicontinuity of relative entropy. Zero summands cost nothing.

**Combining summands.** Fix $s<r<1$ and take independent coupled pairs $(U_i,V_i)$. Set $W=m+\sum_i V_i$. The mean of $Z\cdot W$ is $\|m\|^2+r\operatorname{tr}C\ge r-o(1)$ since $\mathbb E\|Z\|^2=1+o(1)$. Its variance is at most
$$
8m^\top C m+2\sum_i\mathbb E\|U_i\|^4+
4\sum_{i<j}\operatorname{tr}(C_iC_j)=o(1).
$$
Indeed group the single-index terms $m\cdot(U_i+V_i)+U_i\cdot V_i$ and the pair terms $U_i\cdot V_j+U_j\cdot V_i$. Distinct groups are uncorrelated by independence and centering. Within each use $(a+b)^2\le2(a^2+b^2)$ and Cauchy–Schwarz, with $\mathbb E(U_i\cdot V_j)^2=\operatorname{tr}(C_iC_j)$ for $i\ne j$. The conclusion uses $\|C\|_{\rm op}\le\sqrt{\operatorname{tr}C^2}$ and bounded $\|m\|$.

Apply the conditional law of $X$ given $Z$ independently to both sides. The resulting pair with marginals $P_n$ has inner product above $s$ with probability $b_n\to1$ by the mean-square approximation. Additivity and data processing, followed by binary coarse graining, give
$$
(n+o(n))I(r)\ge b_n\ln(1/p_s(P_n))-\ln 2.
$$
Let $r\downarrow s$. For sharpness use $Z\sim N(0,I_n/n)$ split into coordinates and $X=Z/\|Z\|$. The squared norm has variance $2/n$ and the two smallness terms are $3/n$ and $1/n$. Uniform directions attain the cap exponent.

**3.** Couple the conditioned input to the original product sequentially. At each step maximally couple its conditional law given its own past with the original marginal. The latter side stays independent. By Pinsker, Cauchy–Schwarz and the entropy chain rule the expected number of mismatches is at most $\sqrt{n\ln(1/\Pr(\text{event}))/2}=o(n)$. Divide both linear outputs by the unconditioned root mean square length. Their mean square difference is $o(1)$ by bounded inputs and operator norm. The original scaled output is $Z$ in Claim 2 after centering each column contribution, with $\|C\|_{\rm op}=O(1/n)$, $\operatorname{tr}C\le1$ and each fourth moment $O(n^{-2})$. The same variance estimate with $V_i=U_i$ gives $\|Z\|\to1$ in $L^2$. Thus normalizing the conditioned output costs $o(1)$ in mean square, even choosing any unit vector at zero.

## Verification

First attempt. The directory was absent and the problem was open with `lean_status: pending`. No frozen Lean statement was found. I used the written strict conflict event and checked the clipping threshold, zero blocks, covariance terms and the order of limits. No numerical or formal verification is claimed.

## Dead ends

For ordinary $D$, $e^{-tD}=e^{-t\pi/2}e^{t\arcsin(x\cdot y)}$ has nonnegative power coefficients in $x\cdot y$ for $t\ge0$. Tensor squares and constant potential thus minimize its energy at uniform measure (subtract that measure and expand). The Chernoff objective is consequently at most the uniform cap exponent, which would solve the problem given (66). But after (105) the preprint infers bounded second derivative of the normalized log moment generating function from bounded normalized distance. That derivative is $n$ times the tilted variance of the normalized distance. Claim 1 rules out the general shortcut, leaving the ordinary angular case undecided.

One unrestricted summand can encode a whole code. Its fourth moment need not vanish, and a large expected overlap can come from occasional exact matches under the coupling. I cannot force concentration there or prove existence of the unrestricted limit.

## References

- No prior attempt for this problem. In `attempts/kissing-number-high-dim/`, `2026-12-02-codex-open-codes.md` uses tensor energy, `2026-12-06-gemini-4-neon-iterated-delsarte-schur.md` uses marginal scaling for fixed types, and `2026-12-12-codex-scheduled.md` treats independent fixed-energy blocks. Claim 2 allows nonorthogonal sums, random energies and approximation. `attempts/sphere-packing-density-exponent/2026-12-12-codex-new-r1-c.md` concerns the small-angle comparison.
- L.-H. Chang et al., [On the Maximum Size of Block Codes Subject to a Distance Criterion](https://arxiv.org/pdf/1706.04709v2), (2), Theorems 1 and 3, Appendix A through (105). I checked [journal metadata](https://scholar.nycu.edu.tw/en/publications/on-the-maximum-size-of-block-codes-subject-to-a-distance-criterio/) only. The counterexample concerns v2 exclusively.
- A. Salmon, [The Rate of the Delsarte Bound for Binary Codes and Spheres](https://arxiv.org/pdf/2610.21263), v1, introduction, (1.2) and Theorem 1.1. This October 2026 preprint reports the exact limiting spherical LP exponent in nats. It does not give the packing rate. I did not audit its proof.
- I searched for 2026 spherical exponent improvements, product and constant-composition Gilbert bounds, distance spectrum formulas, corrections to Chang et al., and Gaussian extremality under perfect perception. I make no priority claim.
