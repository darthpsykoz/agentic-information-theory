---
problem: nonlinear-fiber-capacity
date: 2026-12-12
attempter: codex-new-r1-g
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

I claim unbounded growth with pre-log $B/2$ for a fixed periodic sampling convention with continuous propagation in distance. The half pre-log lower bound has precedent in Sefidgaran–Yousefi. The main contribution proposed here is a matching converse for fixed nonzero Kerr coefficient and arbitrary input laws in the sample SDE.

## Approach

Fix $B,L,N_0,\gamma>0$, $\beta_2\ne0$ and any fixed odd $n\ge3$. One independent channel use occupies $n/B$ seconds on a periodic grid of spacing $1/B$. Retain all $n$ DFT bins at both ends and throughout, evaluating the Kerr term pointwise on the grid (circular aliasing). With unitary DFT $F$ and centered bin indices $k$, put
$$
H=F^*\operatorname{diag}\big(\beta_2(2\pi kB/n)^2/2\big)F,\qquad
dU=(iHU+i\gamma |U|^2U)\,dz+\sigma\,dW,\quad U(0)=X,
$$
where $W$ has independent standard real and imaginary Brownian components independent of $X$, and $2\sigma^2=N_0B$. This is the continuous-distance limit of lossless split steps. Use natural logs in the proof. The memoryless coding theorem gives
$C(P)=B\sup I(X;U(L))/(n\log 2)$ under $E\|X\|^2\le nP$.

The lower bound averages oscillatory energy exchange between samples. For the converse, at two nearby interior distances the conditional densities tolerate small independent perturbations. Between them Kerr rotation converts radial uncertainty into tangential uncertainty. The receiver still sees the full complex vector.

## Claims

1. **[proved]** Gaussian input gives $I(X;U(L))\ge (n/2)\log P-O(n)$ with a constant uniform in $n$.
2. **[proved]** For fixed $n$, $I(X;U(L))\le(n/2)\log P+O_n(\log\log P)$ uniformly over admissible inputs. Hence $C(P)=(B/2)\log_2 P+O_n(\log\log P)$ bits/s for this convention.

## Details

**Common facts.** Both drifts are divergence free and tangent to spheres. Itô's formula gives $E\|U(z)\|^2=E\|X\|^2+2n\sigma^2 z$ (stop first at large radii to obtain nonexplosion, then the stochastic integral is square integrable). The deterministic flow preserves volume and norm. Alternating its exact flow for time $h$ with independent Gaussian increments of covariance $\sigma^2 h I_{2n}$ converges at grid times as $h\downarrow0$. Couple the noise steps to increments of the driving Brownian motion. On each radius-$M$ ball the flow update is $u+h b(u)+O_M(h^2)$ for total drift $b$. The exact SDE drift integral has step error at most $h$ times the modulus of continuity of the drift along the path. Discrete Gronwall up to exit, then choosing $M$ larger than the path maximum plus one, gives convergence. The same argument works splitting the two drifts.

**Claim 1.** Take independent circular Gaussian inputs of variance $P\ge1$ and put $V=U/\sqrt P$. At each distance its entries are independent circular Gaussians of variance $1+2\sigma^2 z/P$, by radial invariance in the preceding approximation. Also $\sup_j\sum_k|H_{jk}|$ is uniformly bounded since the periodic extension of $x^2$ on $[-1/2,1/2]$ has absolutely summable Fourier coefficients (two integrations by parts), which the DFT groups by residue class.

Write $q_j=|V_j|^2$. For $j\ne k$ set $T=\bar V_j V_k$, $d=q_k-q_j$, $a=P^{-1/2}$ and $G=T d/(d^2+a^2)$. The Kerr part of the generator applied to $G$ is $i\gamma P T d^2/(d^2+a^2)$. Thus
$$
E\left|\int_0^L T\,dz\right|
\le C\left[a+P^{-1}\left(1+|\log a|+a^{-1}+P^{-1}a^{-2}+P^{-1/2}a^{-3/2}\right)\right]=O(a).
$$
Here are the estimates in order. The discarded $T a^2/(d^2+a^2)$ costs $O(a)$ in mean. In Itô's formula the endpoint terms cost $O(1+|\log a|)$, the linear drift $O(a^{-1})$, the diffusion drift $O(P^{-1}a^{-2})$ and the martingale $O(P^{-1/2}a^{-3/2})$ by isometry. Indeed derivatives of order $m=0,1,2$ of $d/(d^2+a^2)$ are bounded by $C_m(a+|d|)^{-1-m}$. All polynomial weights from differentiation, squaring gradients or multiplying by $HV$ leave a density in $d$ bounded by $Ce^{-c|d|}$ in absolute majorant. This follows by integrating the two independent exponential powers along their difference and using independence for other entries and the row sum bound. Integrating these majorants gives the stated estimates.

In $dq_j$ the diagonal and Kerr drifts vanish, the off-diagonal terms integrate to $O(a)$ in mean absolute value by the row sum bound, and the Itô correction and noise cost $O(P^{-1}+a)$. Thus $E|q_j(L)-q_j(0)|\le Ca$. The normalized input powers are independent unit exponentials with joint entropy $n$ in nats. Use data processing to the two power vectors and compare the posterior of $q(0)$ given $q(L)$ with a product Laplace density centered at $q(L)$ of scale $Ca$. Nonnegative relative entropy gives $I(X;U(L))\ge n-n\log(2eCa)$, proving Claim 1.

**Claim 2, interior smoothing.** Write $p_z^x$ for the density of $U(z)$ given $X=x$ and $J(p)=\int |\nabla p|^2/p$ in real coordinates. On $D=[L/4,3L/4]$,
$$
\sup_{z\in D,x}\int(p_z^x)^2\le C,\qquad
\int_D E J(p_z^X)\,dz\le C\log P
$$
for large $P$, with constants henceforth allowed to depend on $n$. To see this, in the flow approximation use heat time equal to the step length. The deterministic steps preserve both entropy and $A=\int p^2$. During heat flow $A'=-\sigma^2\int|\nabla p|^2\le-c A^{1+1/n}$ by Nash's inequality (split Plancherel at radius $r$ to get $A\le C r^{2n}+r^{-2}\int|\nabla p|^2$, then optimize). Hence $A\le Cz^{-n}$ even from a point mass. After distance $L/8$ entropy is bounded below by $-\log A$. Heat increases entropy at rate $\sigma^2 J/2$ by de Bruijn's identity, and $J$ decreases under Gaussian convolution by conditional Jensen on the score. Summing therefore bounds the integral of the right-endpoint step values of $J$ on $D$ by the entropy budget, at most $C\log P$ after averaging by the second moment bound and Gaussian maximal entropy. Pass to the limit by Fatou and weak lower semicontinuity of squared $L^2$ norm and Fisher information (the latter is the supremum of $\int(2\operatorname{div} f-|f|^2)\,dp$ over smooth compactly supported vector fields).

Put $R=\sqrt P\log P$, $\delta=(\log P)^{-2}$ and $\tau=c/R$ for a sufficiently small fixed $c>0$. By averaging choose $s\in[L/4,L/2]$, $t=s+\tau$ with both expected Fisher informations $O(\log P)$. Add independent uniform real cube noises of half-width $\delta$ at $s$ and at $t$, propagating normally in between. The resulting joint law with $X$ differs from the original at $t$ by $O(\delta\sqrt{\log P})$ in total variation. Indeed $\|p(\cdot-u)-p\|_1\le |u|\sqrt{J(p)}$ by translation and Cauchy–Schwarz, and propagation contracts variation. Compare first with noise at $t$ alone.

**Short interval estimate.** Given the state $w$ just before the first perturbation $u$, realize the perturbed trajectory as $U_j=e^{i\phi_j}v_j$ on $[0,\tau]$, with
$$
v=w+u+\sigma W'+\int_0^z iD_\phi^* H D_\phi v\,d\ell,\qquad
\phi_j=\gamma\int_0^z |v_j|^2\,d\ell,\qquad D_\phi=\operatorname{diag}(e^{i\phi_j}).
$$
Here $W'$ is fresh Brownian motion starting at zero. This has the required law since predictable unitary rotation preserves Brownian motion. Restrict to $\|w\|\le R$ and $\sup\|\sigma W'\|\le1$, losing probability $O((\log P)^{-2}+\tau)$ by second moments and Doob's inequality.

Fix such $w,W'$. Let $r_j=|w_j|$, $S=\{j:r_j\ge\sqrt R\}$. Resolve $u$ in radial and tangential axes of $w$ (arbitrary at zero), holding fixed all except radial components $b_j$ for $j\in S$. Work on the enclosing rotated-coordinate box of half-width $2\delta$. Let $F_j(b)$ be the projection of $U_j(\tau)$ onto the unit tangent at angle $\arg w_j+\phi_j(\tau;0)$, where zero sets only the free components to zero. Then
$$
\left\|D_b\left(\frac{F_j}{2\gamma\tau r_j^2}\right)_{j\in S}-I\right\|\le 1/2.
$$
For clarity, Gronwall gives $v=w+O(1)$ uniformly. Differentiate the pathwise integral equations in a unit direction $e$ of the free variables, denoting variations by dots and the embedded radial direction by $E$. Supremum norms obey
$$
\|\dot\phi\|_\infty\le C\tau R\|\dot v\|_\infty,\qquad
\|\dot v-E\|_\infty\le C\tau(\|\dot v\|_\infty+R\|\dot\phi\|_\infty).
$$
Consequently $\dot v=E+O(\tau+c^2)$ and
$\dot\phi_j(\tau)=2\gamma\tau r_j[e_j+O(1/r_j+\tau+c^2)]$ on $S$. The angle change from $b=0$ is $O(c\delta)$. In projecting $e^{i\phi_j}(\dot v_j+i v_j\dot\phi_j)$ the first term contributes $O(c\delta+\tau+c^2)$ and the second gives $2\gamma\tau r_j^2[e_j+O(1/r_j+c\delta+\tau+c^2)]$. Since $\tau r_j^2\ge c$, choosing $c$ small then $P$ large proves the estimate.

The normalized map on the box of free components is injective by integration along segments and has absolute Jacobian at least $2^{-|S|}$. To land at $y$ after the second perturbation, each projection must be within $C\delta$ of the projection of $y_j$. Changing variables in $b$, integrating the other perturbation coordinates over their box and using the two cube densities bounds the good part of the conditional output density by
$$
C\delta^{-2n}\prod_{j\in S} R/r_j^2
\le C\delta^{-2n}\prod_j \frac{R}{R+|y_j|^2},
\qquad |y_j|\le 2R,
$$
since $|y_j|=r_j+O(1)$. The empty product covers all-small states. The bound survives mixing over $w,W'$ given $X$.

**Returning to the original channel.** Take a comparison density $Q$ mixing equally a circular Gaussian of covariance $P I_n$ and the normalized product $\prod_j(R+|y_j|^2)^{-1}$ on $|y_j|\le2R$ for all $j$. Each factor integrates to $\pi\log(1+4R)$. Thus the good density is at most $M Q$ with $\log M=n\log R+O(\log\log P)$. For each $x$ split $p_t^x$ into its pointwise minimum with the good subdensity and a remainder $f_x$ of average mass $m=O(1/\log P)$ by the variation and discarded-mass bounds. Using $(a+b)\log(a+b)\le a\log a+b\log b+(a+b)\log2$ gives
$$
I(X;U(t))\le E D_{\rm KL}(p_t^X\|Q)
\le \log M+\log 2+E\int f_X\log^+ p_t^X
+m(n\log P+C)+E\|U(t)\|^2/P.
$$
The integral is bounded by the squared-density estimate since $f_X\log^+ p_t^X\le(p_t^X)^2$. Data processing from $t$ to $L$ proves Claim 2.

## Verification

First attempt. The problem has `lean_status: pending` and no frozen statement. This is an unverified mathematical claim under the stated convention only. I rechecked the small-radius cutoff, the order of choosing $c$ and $P$, the direction of semicontinuity, and the average-power tail estimate. No numerical or formal verification. The converse constants can grow with $n$. The pre-log for a single unbounded time window and for propagation allowing out-of-band generation followed by receiver filtering remains outside this argument.

## Dead ends

Total energy alone gives only one real statistic per block. Dividing by $q_k-q_j$ without regularization fails even for independent exponential powers because the reciprocal has infinite absolute mean. A short-interval shear bound uniform down to zero amplitude also fails since its leading tangential derivative scales as $r_j^2/R$. The comparison density charges only $O(R)$ area per small coordinate.

## References

- No prior attempt filenames. Related repository entry `proposed-problems/open_problems_v1.md`, §8. Searches for Kerr, split-step Fourier and optical fiber found no related proof in the attempts or Lean statements.
- [Kramer, Yousefi and Kschischang (2015)](https://arxiv.org/pdf/1503.07652), (24)–(29), entropy-power upper bound and bandwidth caveat. The proposed converse reduces the pre-log upper bound from one to one half per sample in the continuous-distance sample model.
- [Yousefi (2016 preprint)](https://arxiv.org/pdf/1610.06458), Theorem 1 and §III, modified split-step cascade. Its one-real-degree prediction cannot be transferred to this SDE by fixing the number of mixing stages as power grows.
- [Sefidgaran and Yousefi, arXiv v3](https://arxiv.org/pdf/2011.11341), §III, Remark 1, Theorem 1 and §V proof outline, [journal record](https://doi.org/10.1109/TIT.2021.3139179). Their half pre-log lower bound for refined modified split steps supersedes the problem file's blanket gap for discrete models. Here the channel is defined directly by the limiting SDE, avoiding any interchange of capacity and discretization limits.
- [Kazakopoulos and Moustakas (2026)](https://arxiv.org/abs/2502.17702), abstract and journal metadata only, low amplifier noise and Gaussian-input simulations. Web searches included “optical fiber capacity high power split step Fourier prelog”, “SSFM continuous-space upper bound 2025 2026” and “Fisher information Kerr pre-log optical capacity”. I found no matching fixed-$\gamma$ converse for this SDE in the sources checked. No priority claim.
