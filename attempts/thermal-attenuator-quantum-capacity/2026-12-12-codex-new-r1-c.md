---
problem: thermal-attenuator-quantum-capacity
date: 2026-12-12
attempter: codex-new-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain a sharp threshold for positive coherent information from widely separated mixtures of pure Gaussian states with bounded squeezing. The converse allows entanglement across modes, different covariances and growing alphabets. The unrestricted boundary remains open, and a known Fock-space example beats this restricted threshold.

## Approach

Write $a=\eta$, $t=1-a$, $u=2N_B+1>1$, $z=\sqrt{u^2-1}$ and
$$
a_0=\frac{u}{u+1},\qquad a_* = a_0+\frac{u-1}{4u(u+1)}.
$$
I first tried to prove positivity everywhere above antidegradability by generalizing the two displaced squeezed states of Mele et al. [M, Theorem 2]. Instead, a single linear combination of the two environmental quadratures per signal quadrature gives a converse at precisely their $a_*$. The comparison concerns Gaussian overlaps and needs no physical implementation of the linear combination.

## Claims

1. **[proved]** The known region $a\le a_0$ gives exact zeros, including $(\eta,N_B)=(3/4,1)$. Thus the literal single-point criterion already has known answers.
2. **[proved]** For $a_0\le a\le a_*$, every pair of pure multimode Gaussian inputs with distinct means has a strictly larger displacement exponent at the purified environment than at Bob for every power $0<s<1$, as defined below.
3. **[proved]** Fix $1/2<a\le a_*$ and $1\le S<\infty$. For a mixture of $r\ge2$ pure $m$-mode Gaussian states with covariances between $S^{-1}I$ and $SI$ (vacuum $I$), let $d$ be the minimum Euclidean distance between means and $p_{\min}>0$ the minimum prior. For some finite $C=C(a,u,S)$,
   $$
   d^2\ge C(m+\ln(1/p_{\min}))\quad\Longrightarrow\quad
   I_c(\rho,\mathcal E_{a,N_B}^{\otimes m})<0 .
   $$
   Conversely, for each $a>a_*$, [M, Sec. III A, (S125)–(S147)] gives fixed finite squeezing and a binary one-mode mixture with positive coherent information for all sufficiently large $d$. Sharpness allows $S$ to depend on the channel.

## Details

**Zero region (Claim 1).** At $a=a_0$ a quantum-limited amplifier of gain $2a_0$ followed by half loss has covariance action $V\mapsto a_0 V+a_0 I$ and mean multiplier $\sqrt{a_0}$, exactly the specified Gaussian channel. The two splitter outputs agree up to phase, so no cloning gives zero capacity. Lower $a$ follows by postprocessing with transmissivity $a/a_0$ at the same bath temperature. This postprocessing also preserves the strict upper bound on coherent information in Claim 3 by data processing, so henceforth take $a\ge a_0$.

**Displacement comparison (Claim 2).** For output $Y=B,E$ and pair $i,j$ let $Y_i(s)$ denote the covariance of the normalized $s$-power of output state $\rho_{Yi}$. By Pirandola–Lloyd [PL, Theorem 2],
$$
\operatorname{Tr}\rho_{Yi}^s\rho_{Yj}^{1-s}
=F_Y(s)e^{-D_Y(s)},\qquad
D_Y(s)=\tfrac12\Delta_Y^T[Y_i(s)+Y_j(1-s)]^{-1}\Delta_Y,
$$
where $F_Y$ is the overlap at zero means. For input difference $\Delta$, $\Delta_B=\sqrt a\Delta$ and $\Delta_E=(-\sqrt t\Delta,0)$, including the bath purifier.

Use coordinates on $E$ with the purifier momenta sign-reversed **after** taking powers. Put $c=(u-1)/(\sqrt a z)$ and $L=(I,-cI)$. I show
$$
L[E_i(s)+E_j(1-s)]L^T\prec (t/a)[B_i(s)+B_j(1-s)]. \tag{1}
$$
Indeed, diagonalize each pure input separately by a passive transformation (its reciprocal covariance eigenvalues pair under the symplectic form). The lost modes transform identically and the purifiers by the conjugate passive transformation, identical in the sign-reversed coordinates since the bath-purifier correlation is $z\,\mathrm{diag}(1,-1)$ per mode. Thus $L$ intertwines the transformations. It suffices to bound each **individual** difference by a scalar matrix before adding.

For one input variance $v$ and conjugate variance $1/v$ the Bob variances and the two environmental blocks in physical coordinates are
$$
b=av+tu,\quad b'=a/v+tu,\qquad
X=\begin{pmatrix}tv+au&\sqrt a z\\\sqrt a z&u\end{pmatrix},\quad
P=\begin{pmatrix}t/v+au&-\sqrt a z\\-\sqrt a z&u\end{pmatrix}.
$$
Here the chosen quadrature is position, with the conjugate case obtained by swapping $v,1/v$ and reversing the purifier sign. Put $w=\sqrt{bb'}>1$. The environmental symplectic eigenvalues are $w,1$ since $XP$ has trace $w^2+1$ and determinant $w^2$. For either system with covariance $V$ and symplectic form $\Omega$, the normalized power has covariance
$$
(1+\ell)V-\ell\Omega V^{-1}\Omega^T,\qquad
\ell=\frac{w\coth(s\,\mathrm{arccoth}\,w)-w^2}{w^2-1}.
$$
This follows in Williamson coordinates from [PL, (54)–(55)] since it fixes $1$ and sends $w$ to $w\coth(s\,\mathrm{arccoth}\,w)$. With $x=\mathrm{arccoth}\,w$, integrating $x/\sinh^2(rx)$ over $s\le r\le1$ and using $\sinh(rx)\le r\sinh x$ gives $\ell\ge wx(1/s-1)>1/s-1$.

The chosen diagonal entry of $LE_i(s)L^T-(t/a)B_i(s)$ is $(1+\ell)A-\ell R$ with
$$
\begin{aligned}
A&=(1,-c)X(1,-c)^T-tb/a=2(a-a_0)/a\le c^2/(2u),\\
R&=(1,-c)P^{-1}(1,-c)^T-t/(ab')\\
 &=c^2/u+\frac{1}{u(tu/v+a)}-\frac{t}{a(a/v+tu)}\ge c^2/u.
\end{aligned}
$$
Here $u-c\sqrt a z=1$, and clearing denominators in the last two terms gives numerator $(a^2-t^2u^2)/v$. Thus the entry is strictly below $(2-1/s)c^2/(2u)$. Adding the bound for $1-s$ proves (1) by $1/s+1/(1-s)\ge4$. For $M>0$, $h^TM^{-1}h\ge (Lh)^T(LML^T)^{-1}Lh$ by least squares. Applying this with (1) proves $D_E(s)>D_B(s)$.

**From overlaps to coherent information (Claim 3).** All constants below are uniform in the ensemble for fixed $a,u,S$. Write $h=\|\Delta\|$ for each pair and $J_{ij}=\max_s D_B(s)$. Then
$$
k h^2\le J_{ij}\le K h^2,\qquad
D_E(s_{ij})\ge J_{ij}+\delta h^2
$$
for positive constants $k,K,\delta$ and any maximizing $s_{ij}$. Indeed $w$ ranges over a compact subset of $(1,\infty)$ and Bob's power covariance equals $B_i(1)\coth(s\,\mathrm{arccoth}\,w)/w$ on each diagonalized mode. Hence $D_B/h^2$ vanishes uniformly at both endpoints and is uniformly positive at $1/2$. Maximizers lie in a fixed compact interior interval. There (1) has a uniform strict margin by the scalar bound and compactness, and all power covariances have bounded norm and inverse norm. Inverting (1) therefore gives the asserted gap.

Let $J=\min_{i<j}J_{ij}$, so $kd^2\le J\le Kd^2$. Denote optimal label error by $e_Y$. We derive
$$
e_B\ge p_{\min}\exp[-J-O(m+d)],\qquad
e_E\le \exp[-J-\delta d^2+O(m+\ln r+\ln(2+d))]. \tag{2}
$$

For Bob take a minimizing pair, so $h\le\sqrt{K/k}\,d$. For eigenvalues $\lambda,\mu$ of its two states with eigenvectors $f,g$, put $P_{\lambda\mu}=\lambda|\langle f,g\rangle|^2$ and $Q_{\lambda\mu}=\mu|\langle f,g\rangle|^2$, indexing with multiplicities. Bob's states are faithful. Restricting to this pair gives $e_B\ge(p_{\min}/2)\sum\min(P,Q)$ by the binary argument for [Li, (5)]. To see it also in infinite dimension, split $\langle f,g\rangle$ across a binary test projection and its complement, bound the squared sum by twice the sum of squares and sum using completeness, weighting each term by its corresponding error eigenvalue. The optimal binary test is projective.

Tilt by $P^sQ^{1-s}/Z(s)$ at $s=s_{ij}$, where $Z=F_B e^{-D_B}$. Under this law $\ln(P/Q)$ has mean $(\ln Z)'=O(m)$ and variance $(\ln Z)''=O(m+h^2)$. Indeed the moment generating function is $Z(s+y)/Z(s)$ locally and $D_B'=0$ at the maximum. The power matrices and first two derivatives are uniformly bounded in operator norm on the interior interval by the mode formula. Differentiating the inverse thus costs $O(h^2)$ in $D_B$. In [PL, (53)] the log prefactor and its first two derivatives are $O(m)$ by the sum of bounded single-mode terms and the log determinant trace formula in dimension $2m$. Chebyshev gives tilted mass at least half on $|\ln(P/Q)|\le O(m+h)$. There $\min(P,Q)\ge P^sQ^{1-s}\exp[-O(m+h)]$, proving the first bound.

For Eve discard eigenvalues below $e^{-M d^2}$ from each conditional state, with $M>2(K+\delta)$. Lost trace is at most $e^{-M d^2/2}\operatorname{Tr}\sqrt{\rho_{Ei}}\le e^{-M d^2/2+O(m)}$ by equality of conditional spectra with Bob and bounded thermal parameters. Round remaining eigenvalues up to powers of two, increasing them by at most a factor two. On the joint finite span apply [Li, Theorem 2] to these matrices times their priors. There are $T=O(1+d^2)$ distinct eigenvalues per matrix. The error is bounded by $10(r-1)^2T^2$ times the sum over pairs of spectral minima weighted by squared overlaps. Each pair contributes at most twice its original unweighted power overlap at $s_{ij}$, since $\min(x,y)\le x^s y^{1-s}$, and grouping eigenvectors preserves the sum. This is at most $2e^{-J-\delta d^2}$ by $F_E\le1$ (Hölder). Extend the test arbitrarily off the span and add the lost trace, obtaining (2).

Finally purity gives $I_c=H(X_{\rm label}|E)-H(X_{\rm label}|B)$ [M, (15), same cancellation for any alphabet]. Here $X_{\rm label}$ is the component index. The latter entropy is at least $-\log_2(1-e_B)$ [FAR], the former at most $h_2(e_E)+e_E\log_2(r-1)$ by measurement and Fano. Since $\ln r\le\ln(1/p_{\min})$, increasing $C$ makes the lower bound in (2) at least $e^{-J-\delta d^2/4}$ and the upper bound at most $e^{-J-3\delta d^2/4}$. Fano costs only a polynomial factor in $d$ at that upper bound. This proves strict negativity.

## Verification

First attempt. The problem is open with `lean_status: pending`, so there is no frozen statement to check. I used the written unassisted question. I rechecked the inverse block with both purifier signs, equality $a=tu$, and $a=a_*,s=1/2$ where strictness needs $w\,\mathrm{arccoth}\,w>1$. The vacuum bath would give $c=0$ and is excluded. No numerical estimate enters the proof.

## Dead ends

A capacity converse from (1) fails because the comparison controls the displacement term alone. At $N_B=1$, $a_*=19/24$, yet [M, Sec. III D] certifies positivity at $0.7841<19/24$. The argument does not cover coherent superpositions as components, arbitrarily growing squeezing or mixtures with nearby means. Neither an exact positive value nor the unrestricted $N_B^*(\eta)$ follows.

## References

No earlier file in this problem. Related checks included `attempts/quantum-capacity-depolarizing/2026-12-03-codex-attack-depolarizing.md` (Dicke transfer) and `attempts/thermal-loss-two-way-capacity/2026-12-12-codex-new-r1-e.md` (assisted protocols). Web searches covered thermal-attenuator positivity, squeezed-state Chernoff thresholds, non-Gaussian codes and multiple quantum testing. I found the achievability direction in [M], but did not locate this uniform converse. No priority claim.

- [M] Mele et al., [Bosonic quantum communication beyond the thermal threshold](https://arxiv.org/pdf/2607.27449v2), Nov. 19 revision, Theorems 1–3 and supplemental Sec. III A, especially (S125) and the large-squeezing limit. The explicit $0.7841$ comparison is as reported on p. 4. This revision settles the catalog's related question (ii).
- [PL] Pirandola and Lloyd, [Computable bounds for the discrimination of Gaussian states](https://arxiv.org/pdf/0806.1625), Theorem 2.
- [Li] Ke Li, [Discriminating quantum states: the multiple Chernoff distance](https://arxiv.org/pdf/1508.06624), Theorem 2 and (5).
- [FAR] Furrer, Åberg and Renner, [Min- and Max-Entropy in Infinite Dimensions](https://arxiv.org/pdf/1004.1386), (33) and discussion of (43).
- Lin, [Tighter bounds on the quantum capacity of the additive Gaussian noise channel](https://arxiv.org/pdf/2612.04887), abstract and squeezed-cat discussion, a distinct additive-noise model.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
