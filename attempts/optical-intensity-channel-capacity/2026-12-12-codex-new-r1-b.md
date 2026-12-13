---
problem: optical-intensity-channel-capacity
date: 2026-12-12
attempter: codex-new-r1-b
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

Both capacities admit finite searches with explicit errors tending to zero at every fixed finite SNR. This answers the written computable-characterization alternative, interpreting matching bounds as a common limit with an effective error. At fixed positive mean $m$, imposing peak $R$ costs exactly order $\exp(-C_A'(m)R)$ in unit-noise coordinates and nats.

## Approach

Charge the tail its opportunity cost using a supporting line of the **peak-limited** capacity. This gives an effective cutoff without knowing the optimizer. To find the sharp rate, smooth the optimal output once more with Gaussian noise. Its exponential envelope detects gaps in the support of any nearly optimal input.

## Claims

Divide intensities by $\sigma>0$. Write $C(m)=C_A(m)$ and $F_R(m)$ for capacity with peak $R$ and mean at most $m$, so $C_B(R,\alpha)=F_R(\alpha R)$. Use natural logs and divide by $\log 2$ for bits. Zero mean or zero peak gives zero capacity. Below $m,R>0$.

1. **[proved]** Put $T=2e^2(m+1)$, $s=1/(T/2-m)$. For $R\ge T$,
   $$
   0\le C(m)-F_R(m)\le B_R=\log\left(1+\frac{\sqrt{5/4}\,e^{-sR}}{1-e^{-s}}\right).
   $$
2. **[proved]** For integers $k\ge2,N\ge1$, set $K=k\lceil4R/\sqrt{k}\rceil$. Enumerate laws on $\{jR/N:0\le j\le N\}$ with at most $K$ atoms and weights in multiples of $1/N$. For each positive mean $b$, multiply all locations by $\min(1,m/b)$, leaving the zero law unchanged. Let $L$ be the largest resulting mutual information. For **every** $R$,
   $$
   L\le F_R(m)\le L+10(1+R^2)2^{-k}+(K+1)R^2/N.
   $$
   Thus the same $L$ bounds $C(m)$ from below, with $B_R$ added to the upper error for $R\ge T$.
3. **[proved]** For each fixed $m>0$, $\lambda=C'(m)$ exists and is positive. As $R\to\infty$,
   $$
   C(m)-F_R(m)=\Theta_m(e^{-\lambda R}).
   $$
   The minimum support size within $\epsilon$ nats of $C(m)$ is $\Omega_m(\log(1/\epsilon))$ and $O_m(\log^{3/2}(1/\epsilon))$ as $\epsilon\downarrow0$.

## Details

**1. Effective cutoff.** Write $h_0=\tfrac12\log(2\pi e)$. Comparing the output with the centered Laplace density of scale $m+1$ gives $C(m)\le\log(2e(m+1))-h_0$ since $\mathbb E|Y|\le m+1$. Uniform input on $[0,T]$ gives $F_R(T/2)\ge\log T-h_0$ by conditioning on noise. Hence a supporting line $a+tx$ of the concave mean-capacity function $F_R(x)$ at $m$ has $t\ge s$ and $a\ge F_R(0)=0$. Concavity follows by mixing inputs.

Reveal the bin $J$ of $X$ to the decoder, with one core $[0,R]$ and tails $(R+j,R+j+1]$, $j\ge0$. Its entropy is finite by finite mean (compare to geometric weights). Conditional on the core, $I-t\mathbb E X$ with both terms conditional is at most $a$. In tail $j$ it is at most $d-t(R+j)$, $d=\tfrac12\log(5/4)$, by variance at most $1/4$ and Gaussian maximum entropy. Adding $H(J)$ and applying the Gibbs inequality to these scores gives
$$
I(X;Y)\le tm+\log\left(e^a+\sum_{j\ge0}e^{d-t(R+j)}\right)\le F_R(m)+B_R.
$$

**2. Finite search.** Let $\phi$ be the standard normal density, $q_P=P*\phi$ and $i_P(x)=D(\phi(\cdot-x)\|q_P)$. For inputs on $[0,R]$,
$$
I(Q)=\int i_P\,dQ-D(q_Q\|q_P),\qquad
i_P'(x)=x-\mathbb E_Z[\mathbb E_P(X\mid Y=x+Z)].
$$
The derivative follows by differentiating the Gaussian mixture, whose log derivative is the posterior mean minus the observation. Thus $|I(P)-I(Q)|\le R\mathbb E|X-X'|$ under any coupling, using the identity in both directions.

Partition $[0,R]$ into $\lceil4R/\sqrt{k}\rceil$ equal cells. Match each nonempty conditional law's moments through degree $k-1$ by at most $k$ atoms in the closed cell (Carathéodory on the moment curve). This preserves the mean. For any two such output densities, the entropy difference is bounded by the integral of their absolute difference against $w(y)=1+y^2+R^2$, since $\phi(|y|+R)\le q(y)\le\phi(0)$ bounds the derivative of $-q\log q$ in magnitude by $w$.

Taylor expand $\phi(y-x)$ in $x$ about each left endpoint through degree $k-1$. The matched terms cancel. Uniformly for $u\in[0,R]$,
$$
\int w(y)|\partial_u^k\phi(y-u)|\,dy
\le \|w(u+Z)\|_2\sqrt{k!}\le 5(1+R^2)\sqrt{k!},
$$
by Cauchy–Schwarz and the probabilists' Hermite norm ($\mathbb E H_k(Z)^2=k!$ by integration by parts). The two integral remainders therefore cost at most $10(1+R^2)(\sqrt{k}/4)^k/\sqrt{k!}\le10(1+R^2)2^{-k}$ using $k!\ge(k/e)^k$.

Round each location down to the grid and each weight except the leftmost down to a multiple of $1/N$, transferring the remainder to the leftmost. Mean cannot increase and expected displacement is at most $(K+1)R/N$. This law survives the scaling unchanged, proving the bound.

For computable parameters one can use any integer upper bound on $K$ throughout to avoid ceiling comparisons. Each entropy integral is computable by compact interval quadrature (positive explicit density lower bound, bounded derivative $|q'|\le1$), with tails bounded by integrating $w(y)\phi(|y|-R)$ for $|y|>R$. Take maxima of lower and upper enclosures separately. Choose $R$ first for Model A, then $k$, then $N$, then quadrature precision to make each error smaller than a quarter of the tolerance. At fixed $m$ this allows $R,k=O_m(\log(1/\epsilon))$, giving the support upper bound. Enumeration can be very expensive.

**3. Sharp cutoff.** An optimizer $P$ exists. The feasible laws are weakly compact by tightness and lower semicontinuity of the mean. Output entropy is upper semicontinuous there by writing it as cross entropy against a density proportional to $e^{-\sqrt{|y|}}$ minus relative entropy. The cross entropy is continuous by the uniform first-moment bound, and relative entropy is weakly lower semicontinuous. The concave $C$ is unbounded by uniform inputs, so every supporting slope $\lambda$ at $m$ is positive and $P$ has mean $m$.

Write $a=C(m)-\lambda m$, $q=q_P$. Then
$$
i_P(x)\le a+\lambda x\quad(x\ge0),\qquad i_P(x)=a+\lambda x\quad P\text{-a.s.}
$$
Indeed $P$ maximizes $I-\lambda\mathbb E X$. Mix in $\delta_x$ with weight $t$ in the divergence identity above. The output divergence from $q$ is at most $t^2\chi^2(\phi(\cdot-x)\|q)$, finite since $q(y)\ge P([0,M])\phi(|y|+M)$ for some finite $M$ with positive mass. Divide by $t$ and let $t\downarrow0$, then integrate for equality. Two distinct equality points exist since $C(m)>0$ by binary signaling. They determine the slope uniquely, proving differentiability. In particular every feasible $Q$ satisfies
$$
C(m)-I(Q)\ge D(q_Q\|q).
$$

For $u\ge0$, $p=P([u,u+1])\le e^{1/2-a-\lambda u}$. Indeed for $p>0$ take an equality point there and compare $q$ with $p$ times the conditional output on this interval. Convexity of divergence in the second argument gives $i_P(x)\le-\log p+1/2$ by Gaussian shift divergence. Hence the mass $p_R$ and first moment $b_R$ removed above $R$ are respectively $O_m(e^{-\lambda R})$ and $O_m((1+R)e^{-\lambda R})$ by summing unit intervals.

Restore both quantities on two fixed bounded disjoint sets of positive $P$-mass with distinct conditional means $u<v$. Add signed multiples of their conditional laws with coefficients solving $c_1+c_2=p_R$, $uc_1+vc_2=b_R$. Both are $O_m((1+R)e^{-\lambda R})$, so the resulting $Q$ is nonnegative for large $R$. It has mean $m$ and is absolutely continuous with respect to $P$, hence
$$
C(m)-I(Q)=D(q_Q\|q)\le D(Q\|P)\le\chi^2(Q\|P)
=p_R+\sum_i c_i^2/P(\text{set }i)=O_m(e^{-\lambda R}).
$$

For the converse smooth once more, $g_Q=q_Q*\phi$, a Gaussian mixture of variance **two** per component. For constants $0<c\le B<\infty$,
$$
ce^{-\lambda x}\le g_P(x)\le Be^{-\lambda x}\quad(x\ge0).
$$
Jensen gives $\log g_P(x)\ge-h_0-i_P(x)$ for the lower bound. For the upper bound sum over unit intervals $[j,j+1)$ using the mass estimate. After multiplying by $e^{\lambda x}$ the sum is bounded by a constant times $\sum_{j\ge0}\exp(\lambda(x-j)-((|x-j|-1)_+)^2/4)$, uniformly bounded by Gaussian decay.

If $\delta=C(m)-I(Q)$, the reverse triangle inequality in weighted $L^2$ gives
$$
|\sqrt{g_Q(x)}-\sqrt{g_P(x)}|^2
\le\|\phi\|_\infty\int(\sqrt{q_Q}-\sqrt q)^2\le\|\phi\|_\infty\delta,
$$
using $-\log z\ge2(1-\sqrt z)$. Thus for $0\le x\le U$ and $\delta\le c e^{-\lambda U}/(4\|\phi\|_\infty)$, $g_Q(x)$ lies between $(c/4)e^{-\lambda x}$ and $4B e^{-\lambda x}$. Choose fixed $D>0$ so large that $4B e^{-D^2/4}(e^{\lambda D}+e^{-\lambda D})<c/4$. Every open interval $(x-D,x+D)$ inside $[0,U]$ must carry $Q$-mass. Otherwise comparing each component at $x$ to the nearer of $x\pm D$ gives
$$
g_Q(x)\le e^{-D^2/4}(g_Q(x-D)+g_Q(x+D)),
$$
a contradiction. With $U=R+2D$ the last interval is empty for peak $R$, giving the sharp lower bound. With $U=\lambda^{-1}\log(c/(4\|\phi\|_\infty\epsilon))$, packing disjoint intervals proves the support lower bound.

For $Q=P$ the same comparison bounds the contribution from outside $(x-D,x+D)$ by $(c/4)e^{-\lambda x}$ for every $x\ge D$. Since the kernel is bounded by one, the interval carries at least $(3c/4)e^{-\lambda x}$ mass. Thus optimal support gaps are bounded and $p_R=\Theta_m(e^{-\lambda R})$ by taking $x=R+D$.

## Verification

First attempt. The problem was open and its attempt directory absent. The file says `lean_status: pending` and no paired Lean statement was found. This is an unverified mathematical claim against the written question only. I rechecked the tail-bin sign, the signed mass correction, and the empty interval with atoms exactly at its endpoints. No numerical results are used.

As a separate check on the scope, for $R\le2$ the binary law on $0,R$ with upper mass $\min(\alpha,1/2)$ already gives exact Model B capacity. Differentiating the posterior mean gives the posterior variance, hence $i_P''\ge1-R^2/4$ for this law. Its endpoint chord thus majorizes $i_P$. The chord slope is nonnegative by concavity and reflection symmetry of binary mutual information in the upper mass (its derivative is $i_P(R)-i_P(0)$), and vanishes at equal weights. Integrating the chord proves optimality. This regime is included for context only.

## Dead ends

A finite Gaussian mixture cannot certify unrestricted Model A by a global affine bound on $i_P$. Beyond its peak $R$, $q_P(y)\le\phi(y-R)$ for $y>R$, forcing quadratic growth. Conditioning the optimum on $X\le R$ loses at least $\lambda(b_R-mp_R)/(1-p_R)$ by the mean constraint's supporting line, a factor of order $R$ too large. The signed correction fixes this. General closed forms, exact mass locations, asymmetric Model B support growth and the sharp near-optimal support order remain unresolved here.

## References

No earlier filenames for this problem. Related checks were `attempts/amplitude-constrained-awgn-support/2026-12-02-codex-cat.md` (symmetric transitions) and `attempts/poisson-channel-discrete-capacity/2026-12-02-codex-near-capacity-grid.md` (photon counting). Web searches covered optical intensity binary transitions, average-only Gaussian optimizer tails, capacity algorithms with truncation, and near-optimal AWGN support through 2026. I did not find the fixed-mean two-sided peak penalty in these sources. No priority claim.

- [Lapidoth, Moser and Wigger](https://arxiv.org/pdf/0903.1820), introduction and Proposition 1 on dual bounds. [Longguang Li](https://arxiv.org/pdf/2310.15756), v5 Theorem 1 closes the average-only low-SNR gap left there.
- [Chan, Hranilovic and Kschischang](https://www.ece.mcmaster.ca/faculty/hranilovic/publications/articles/05/ITcap05.pdf), abstract and introduction assume bounded inputs. [Fahs and Abou-Faycal](https://arxiv.org/pdf/1602.00878), (19) and Theorem 2 on cost and unbounded support. The one-sided argument above is self-contained.
- [Sharma and Shamai](https://www.mathnet.ru/eng/ppi2024), abstract on optical transitions. [Zhou et al.](https://arxiv.org/pdf/2406.01031), v3 Sections II–III on high-SNR shaping.
- [Sutter et al.](https://arxiv.org/abs/1407.7629), abstract on bounded input and countable output. [Barletta and Dytso](https://arxiv.org/pdf/2604.14915), Theorems 1–3 on peak-only near-optimal support. Their Gaussian mixture approximation motivates the local moment argument here, which preserves the optical mean.
