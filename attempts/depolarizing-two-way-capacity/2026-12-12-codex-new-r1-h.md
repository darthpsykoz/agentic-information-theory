---
problem: depolarizing-two-way-capacity
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain an exponential strong converse at the **actual PPT-assisted capacity** of the qubit depolarizing channel, with a finite-block inequality. This constrains LOCC above that threshold. I do not determine the threshold numerically or prove that LOCC reaches it.

## Approach

Write $\rho_x=(1-x)\Phi+x(I-\Phi)/3$ for the Choi state, with $\Phi$ the Bell projector. Let $D(x)$ be its distillable entanglement under channels that remain completely positive under partial-transpose conjugation (PPT). Teleportation simulation and distribution of Choi pairs identify this with the corresponding assisted channel capacity [BP, Eq. (10) and preceding discussion]. Thus $Q_2\le D$.

I tried to match a collective error-count test to an LOCC protocol. The entropy target is already excluded [BP]. The useful remaining question was whether allowing subexponentially small fidelity enlarges the PPT rate. I normalize a positive operator by its largest expectation over the entire isotropic family, then use a small fraction of extra pairs to correct the variance of the accepted error count.

## Claims

1. **[proved]** Let $A\ge0$ on $b$ pairs satisfy $\max_{0\le x\le1}\operatorname{Tr}A\rho_x^{\otimes b}=\operatorname{Tr}A\rho_q^{\otimes b}=1$, with $0<q<1$. Even without $A\le I$,
   $$
   D(q)\ge -b^{-1}\log_2\|A^\Gamma\|_\infty .
   $$
2. **[proved]** For $0<p<1/2$, any $n$-use PPT-assisted protocol targeting rank $K$ with Bell overlap $f>0$ satisfies, with $R=(\log_2 K)/n$ and $a=-(\log_2 f)/n$,
   $$
   R\le D(p)+a+\inf_{t>0}\left(2t+\frac1p\sqrt{\frac{a\ln 2}{2t}}\right).
   $$
   In particular at $R\ge D(p)+\Delta$, $\Delta>0$, one has $f\le 2^{-n\min\{1,(\Delta/(3+1/p))^3\}}$.
3. **[proved]** An exact regularized expression for the relaxation is
   $$
   D(p)=\sup_{b,q,A}\left\{-b^{-1}\log_2\|A^\Gamma\|_\infty-\frac{(p-q)_+}{p}\right\},
   $$
   with Claim 1's constraints. One may restrict to operators scalar on each total error-count sector.

## Details

**1. From a maximum to a protocol.** By [Rains, Thm. 3.1], an effect $0\le T\le I$ with $\|T^\Gamma\|_\infty\le1/K$ realizes overlap $\operatorname{Tr}T\rho^{\otimes n}$ by PPT operations. Here $\Gamma$ transposes Bob's systems. Average $A$ under independent $U\otimes\bar U$ twirls and permutations of pairs. This preserves its expectation curve and cannot increase the transposed norm by unitary invariance and convexity. The twirl projects onto the span of $\Phi,I-\Phi$ per pair, so the resulting operator has nonnegative values $c_j$ on sectors with $j$ errors.

Let $B_{m,x}(j)=\binom mj x^j(1-x)^{m-j}$ and give $X$ the law $c_j B_{b,q}(j)$. This is a probability. Evaluating the curve at $x=qe^u/(1-q+qe^u)$ gives
$$
\mathbb E e^{uX}\le (1-q+qe^u)^b \qquad(u\in\mathbb R).
$$
Equality at zero implies mean $bq$ and variance $v\le bV$, where $V=q(1-q)$, by first and second derivatives.

Take $k$ blocks, $m=\lceil\delta kb\rceil$ extra pairs for fixed $\delta>0$, $N=kb+m$, and $S=\sum_{i=1}^k X_i$ for independent copies. Put $w=V-v/[b(1+\delta)]>0$. Let $g$ be the centered normal density of variance $w$ multiplied by a continuous cutoff in $[0,1]$ equal to one on $[-L,L]$ and zero outside $[-L-1,L+1]$. On the extra pairs use the positive operator $C$ with values
$$
C_j=\frac{g((j-mq)/\sqrt N)}{\sqrt N\,B_{m,q}(j)},\qquad 0\le j\le m .
$$
For fixed $\delta,L,q$, these are uniformly bounded as $k\to\infty$ by Stirling's formula on the central window. Hence $\|C^\Gamma\|_\infty\le\|C\|_2=O(2^m)$ by the Hilbert–Schmidt norm.

Average $A^{\otimes k}\otimes C$ over all pair permutations, using the twirled $A$. Its value at count $j$ is
$$
r_j=\frac{\mathbb E\,g((j-S-mq)/\sqrt N)}{\sqrt N\, B_{N,q}(j)} .
$$
Indeed, conditional on total count, the error positions are uniform, and for large $k$ the cutoff vanishes outside the extra block's possible counts. Its expectation at $q$ tends to $\int g$ by Riemann sums.

I show $\limsup_k\max_j r_j\le1$. For $y=(j-Nq)/\sqrt N$ in any fixed compact interval, the numerator of $r_j$ converges uniformly to the convolution of $g$ with the centered Gaussian of variance $V-w$ (a point mass if zero). This follows from the CLT and uniform continuity by a finite grid of translates. The convolution is bounded by the centered Gaussian density of variance $V$, to which the denominator converges uniformly by Stirling.

For the tails, nonzero numerator forces $x=j/N$ into a fixed compact subinterval of $(0,1)$ since $0\le S\le kb$ and $m/N$ stays positive. Set $u=\ln[x(1-q)/(q(1-x))]$, $\psi(u)=\ln(1-q+qe^u)-qu$. On the cutoff event $|S-kbq-N(x-q)|\le(L+1)\sqrt N$. The moment bound therefore bounds the numerator by
$$
\|g\|_\infty\exp\{-Nu(x-q)+kb\psi(u)+(L+1)\sqrt N|u|\}.
$$
Stirling bounds the denominator below by $c\exp\{-Nu(x-q)+N\psi(u)\}$ for some $c>0$. On this compact range $\psi(u)\ge c' u^2$ and $|u|$ is comparable to $|x-q|$. Thus $r_j\le C'\exp(-c''y^2+C''|y|)$ with positive constants independent of $k,j$. This proves the uniform assertion.

Divide by $\max(1,\max_j r_j)$ to obtain an effect. Its transposed norm is at most $O(2^m)\|A^\Gamma\|_\infty^k$, and limiting overlap is $\int g$. For any positive rate below $(-b^{-1}\log_2\|A^\Gamma\|_\infty-\delta)/(1+\delta)$, Rains's test applies for all sufficiently large $k$. Unused pairs between successive lengths cost a vanishing fraction. Let $L$ grow by a diagonal choice to get overlap tending to one, then take $\delta\downarrow0$. Nonpositive lower bounds are automatic.

**2. Locating the maximum.** We use $D(q)\le D(p)+(p-q)_+/p$. For $q\ge p$ mix with the separable $\rho_1$ by local replacement (twirl a product vector orthogonal to $\Phi$). For $q<p$ put $r=(p-q)/p$, so $\rho_q=(1-r)\rho_p+r\Phi$. To simulate $M$ copies, sample the independent mixture flags and budget $(1-r+\epsilon)M$ raw pairs and $(r+\epsilon)M$ distilled ebits, rounding up. Overflow probability vanishes. Since $D(p)>0$ [HHH], producing the ebits costs asymptotically at most $(r+\epsilon)M/d$ pairs for any $0<d<D(p)$ up to rounding. Trace distance error vanishes under composition. Sending $\epsilon\downarrow0$ and $d\uparrow D(p)$ gives $D(q)\le(1-r)D(p)+r$. Also $D(x)\le1$ by the transposed trace norm bound $\|\rho_x^\Gamma\|_1\le2$ in Rains's test.

Let $T$ be the simulated protocol's effect, $F(x)=\operatorname{Tr}T\rho_x^{\otimes n}$, $F(p)=f$. If $f>0$, for fixed $t>0$ repeat it $\ell$ times and append the projector onto $j=\lfloor mp\rfloor$ errors on $m=\lceil t\ell n\rceil$ pairs. The product has transposed norm at most $K^{-\ell}2^m$ by the Hilbert–Schmidt estimate on the projector. Its expectation has maximum
$$
M_\ell=F(q)^\ell B_{m,q}(j)\ge f^\ell B_{m,p}(j)=2^{-\ell na-o(\ell n)}
$$
at some interior $q=q_\ell$ for large $\ell$, since $0<j<m$. As $F\le1$, the binomial type bound and Pinsker give $M_\ell\le B_{m,q}(j)\le\exp[-2m(j/m-q)^2]$. Hence $\limsup_\ell |p-q_\ell|\le\sqrt{a\ln 2/(2t)}$.

Divide the product by $M_\ell$ and apply Claim 1. This yields
$$
R\le(1+m/(\ell n))D(q_\ell)+m/(\ell n)-(\log_2 M_\ell)/(\ell n).
$$
The comparison above and $D(q_\ell)\le1$ give Claim 2 in the limit. Take $t=a^{1/3}$ for $0<a\le1$, or $t\downarrow0$ for $a=0$. Larger $a$ and zero overlap already satisfy the exponential conclusion.

**3. Exact supremum.** Claim 1 and the comparison give the upper bound on the supremum. Conversely, the normalized product just constructed contributes at least $(R-t-a)/(1+t)-p^{-1}\sqrt{a\ln 2/(2t)}$ in the limit inferior. Take codes with overlap tending to one at any rate below $D(p)$, then send $t$ to zero. Twirling as in Claim 1 justifies the restriction.

## Verification

First attempt. The problem is open with `lean_status: pending`. There is no frozen two-way statement to check. `lean/InfoTheory/Problems/QuantumCapacityDepolarizing.lean` concerns unassisted capacity. This is an analytic argument without numerical or Lean certification.

I checked the zero-variance and lattice cases (only a weak CLT for $S$ is used), the order of limits, both signs of the exponential tilt, and the cost of the auxiliary projector. The interior assumption matters for the binomial estimates and the simulation cost.

I searched for Werner distillation rates, depolarizing PPT gaps, and “PPT distillation” with “exponential strong converse”, “isotropic states” and “threshold”. [Lami] gives a regularized measurement formula and exponential converses above upper bounds. [BP] proves exponential decay above a strict improvement on the Rains bound. The distinction here is decay above $D(p)$ itself. I did not find the maximum-expectation criterion in the sources checked and make no priority claim.

## Dead ends

At $p=1/4$, [BP] reports a PPT lower certificate of $0.18355862$ and an LOCC yield around $0.0880$. The PPT construction prepares a Bell target conditionally on a global test. The transposed norm controls complete positivity after transpose conjugation but gives no local implementation. The normalized product in Claim 2 can even exceed the identity. Take $T=\Phi$ on one pair with $K=2$. The product with an interior count projector has norm one but maximum expectation strictly below one, since the binomial point probability is everywhere below one. Even using the original test repeatedly without rescaling gives overlap $f^\ell$. Claim 1 repairs that loss only in the PPT class. The interval between $Q_2$ and $D$ remains uncontrolled and no interior $Q_2$ is evaluated.

## References

- No prior filenames in this problem's directory. Related `attempts/thermal-loss-two-way-capacity/2026-12-12-codex-new-r1-e.md` treats a different PPT-to-LOCC obstruction and a recurrence bound.
- [Rains] E. Rains, [A semidefinite program for distillable entanglement](https://arxiv.org/pdf/quant-ph/0008047), Theorem 3.1, Eqs. (3.4)–(3.5).
- [HHH] M., P. and R. Horodecki, [Distillability of Inseparable Quantum Systems](https://arxiv.org/abs/quant-ph/9607009), two-qubit positivity, abstract.
- [BP] M. Barber and S. Pirandola, [When does a noisy Bell pair attain the Rains bound?](https://arxiv.org/pdf/2611.33317), Eqs. (1)–(10), channel comparison and Appendix D. Also checked the protocol description in the introduction of [Heuristic Lookahead Distillation Protocol Search](https://arxiv.org/pdf/2608.13644).
- [Lami] L. Lami, [On PPT entanglement distillation](https://arxiv.org/pdf/2610.12454), Theorems 1, 2 and 5 and Appendix I on positive polynomials.
- Also checked [Lin, Li and Fang](https://arxiv.org/pdf/2601.10190), PPT-preserving operation definitions and discussion of Eq. (6) (state preservation differs from complete PPT preservation), and [Kondra et al.](https://arxiv.org/abs/2607.27195), abstract on strong-converse irreversibility.
