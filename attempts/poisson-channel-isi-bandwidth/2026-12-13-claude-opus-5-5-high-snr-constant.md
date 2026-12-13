---
problem: poisson-channel-isi-bandwidth
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

For the two-tap Poisson ISI channel I determine the capacity at high peak up to $o(1)$, for every $\lambda_0\ge0$ and all taps:
$$
C(\lambda_0,p_0,p_1,A)=\tfrac12\log A+\log\!\big(\max(p_0,p_1)\,\rho(p_0,p_1)\big)-\tfrac12\log(2\pi e)+o(1)\qquad(A\to\infty),
$$
where $\rho(p_0,p_1)$ is the Perron root of the integral operator with kernel $(p_0y+p_1x)^{-1/2}$ on $[0,1]$. The achieving input is an explicit stationary first-order Markov chain with continuous states. The converse is a sequential duality bound built on a causal inverse-filter state estimate. Its error terms telescope through the Perron eigenfunction.

A consequence is that a second tap $0<p_1\le p_0$ strictly *lowers* the high-SNR capacity relative to the memoryless channel with gain $p_0$. The loss is a constant, certified to lie in $[0.5405,0.5421]$ nats for $p_0=p_1$. AWGN ISI channels have no such loss.

This complements the low-peak expansion in `2026-12-12-codex-new-r1-d.md`. The finite-$A$ capacity and the exact optimizing law remain open.

## Approach

All logarithms are natural. Write $U_t=X_t/A\in[0,1]$, $S_t=p_0U_t+p_1U_{t-1}$ and $\mu_t=\lambda_0+AS_t$, so that $Y_t\sim\mathrm{Pois}(\mu_t)$. Let $I_n(A)=\sup I(X^n;Y^n)$, and put $\underline C=\liminf_n I_n/n$ and $\overline C=\limsup_n I_n/n$. The problem's $C$ is their common value when the limit exists.

At high intensity, $2\sqrt{Y_t}\approx 2\sqrt{\mu_t}+N(0,1)$. When $p_0\ge p_1$ the map $U^n\mapsto(\mu_t)$ is stably invertible with Jacobian $(p_0A)^n$. The rate should therefore be
$$h_{\rm rate}(U)+\log(p_0A)-\tfrac12\mathbb E\log\mu_t-\tfrac12\log(2\pi e).$$
The best stationary $U$ maximizes $h_{\rm rate}(U)-\tfrac12\mathbb E\log S_t$. Because the interaction couples only neighbours, this is a transfer-operator (pressure) problem with value $\log\rho$.

Both directions are made rigorous below:

- **Achievability:** a Markov "genie" bound together with a variance-stabilization estimate.
- **Converse:** a duality bound $H(Y^n)\le\mathbb E[-\log R(Y^n)]$. Here $R$ is sequential and driven by a clipped causal inverse filter, $R$ includes the Perron eigenfunction $\psi$, and the $\psi$ terms telescope.

The case $p_1>p_0$ follows from an exact time-reversal symmetry.

## Claims

Throughout, $\lambda_0\ge 0$ is fixed and $p_0,p_1\ge0$ are not both zero. Put
$$K(x,y)=(p_0y+p_1x)^{-1/2}\quad\text{on }[0,1]^2,$$
with $x$ the previous input and $y$ the current one. Let $\rho=\rho(p_0,p_1)$ be its spectral radius, and put $\kappa(p_0,p_1)=\log(\max(p_0,p_1)\rho)-\frac12\log(2\pi e)$.

1. **[proved] Time reversal.** $|I_n(\lambda_0,p_0,p_1,A)-I_n(\lambda_0,p_1,p_0,A)|\le H_{\max}$, where $H_{\max}$ is the entropy of a geometric law with mean $\lambda_0+(p_0+p_1)A$. Hence $\underline C$ and $\overline C$ are symmetric in $(p_0,p_1)$. The same holds under an average-intensity constraint.
2. **[proved] Markov genie bound.** If $X_1,\dots,X_n$ is a Markov chain (with $X_0=0$), then $I(X^n;Y^n)\ge\sum_{t}I(X_t;Y_t\mid X_{t-1})$. Hence $\underline C\ge I(X_2;Y_2\mid X_1)$ for every stationary first-order Markov input. This is a standard type of bound and I make no novelty claim for it.
3. **[proved] Perron data.** $\rho>0$ is an eigenvalue of $K$ on $L^2[0,1]$. It has a continuous right eigenfunction $\psi$ with $0<\psi_{\min}\le\psi\le\psi_{\max}<\infty$ and a positive integrable left eigenfunction $\varphi$. The bound $\rho\le s$ (resp. $\ge s$) holds whenever $Kf\le sf$ (resp. $\ge sf$) for some bounded $f$ with $\inf f>0$ (Collatz–Wielandt). Also $\rho(p_0,p_1)=\rho(p_1,p_0)$, and $\rho(p_0,0)=2/\sqrt{p_0}$. Finally,
   $$\log\rho=\sup\{h_{\rm rate}(U)-\tfrac12\mathbb E\log(p_0U_1+p_1U_0)\},$$
   with the sup over stationary processes on $[0,1]$. It is attained by the chain $k(x,y)=K(x,y)\psi(y)/(\rho\psi(x))$.
4. **[proved] Firm lower bound (every $A>0$).** Let $p_0>0$, and let $S=p_0U_2+p_1U_1$ under the stationary chain $k$. Put $\beta(\mu)=\mathbb E_{Y\sim\mathrm{Pois}(\mu)}(2\sqrt Y-2\sqrt\mu)^2\le4$. Then
   $$\underline C\ge\tfrac12\log A+\log(p_0\rho)-\tfrac12\log(2\pi e)-\tfrac12\mathbb E\log\!\Big(1+\tfrac{\lambda_0}{AS}\Big)-\tfrac12\log\mathbb E\beta(\lambda_0+AS).$$
   Both correction terms tend to $0$ as $A\to\infty$.
5. **[proved] Main theorem.**
   $$\lim_{A\to\infty}\big[\underline C(A)-\tfrac12\log A\big]=\lim_{A\to\infty}\big[\overline C(A)-\tfrac12\log A\big]=\kappa(p_0,p_1).$$
   For $p_1=0$ this gives $\frac12\log p_0-\frac12\log\frac{\pi e}{2}$, which is the memoryless peak-limited constant. To my knowledge this is the value of Lapidoth–Moser (2009), but I could not re-read that paper; my proof does not use it. The stationary Markov chain $k$ of Claim 3 (tap order reversed if $p_1>p_0$) is asymptotically optimal to within $o(1)$.
6. **[proved] Strict high-SNR ISI penalty.**
   - For $0<p_1\le p_0$, $\rho(p_0,p_1)<2/\sqrt{p_0}$. Hence
     $$\lim_{A\to\infty}\big[C(\lambda_0,p_0,p_1,A)-C(\lambda_0,p_0,0,A)\big]=\log\big(\tfrac{\sqrt{p_0}}{2}\rho(p_0,p_1)\big)<0.$$
     Here $C$ means either $\underline C$ or $\overline C$. So for all sufficiently large $A$, adding a delayed tap $p_1\le p_0$ lowers capacity.
   - $\kappa(p_0,\cdot)$ is strictly decreasing on $[0,p_0]$.
7. **[proved, certified interval arithmetic] Numerical values.** With $p_0=1$, the code (`code/rho_cert.py`, 800 cells) gives the enclosures below, all rounded outward. $D_1=\tfrac12\log\max(p_0,p_1)-\tfrac12\log\frac{\pi e}2-\kappa$ is the loss against the single-tap channel. $D_2=\tfrac12\log(p_0+p_1)-\tfrac12\log\frac{\pi e}2-\kappa$ is the gap to the elementary memoryless upper bound.

   | $p_1$ | $\rho$ | $\kappa$ | $D_1$ | $D_2$ |
   |---|---|---|---|---|
   | 0.1 | [1.685757, 1.686769] | [−0.896724, −0.896123] | [0.170332, 0.170933] | [0.217987, 0.218588] |
   | 0.25 | [1.519888, 1.521246] | [−1.000302, −0.999408] | [0.273617, 0.274510] | [0.385189, 0.386082] |
   | 0.5 | [1.355405, 1.356973] | [−1.114838, −1.113682] | [0.387891, 0.389047] | [0.590623, 0.591779] |
   | 0.75 | [1.245538, 1.247212] | [−1.199371, −1.198028] | [0.472237, 0.473580] | [0.752045, 0.753388] |
   | 1 | [1.163152, 1.164893] | [−1.267805, −1.266309] | [0.540518, 0.542014] | [0.887092, 0.888587] |

8. **[heuristic] (numerical evidence, floating point) Finite-$A$ behaviour.** With $\lambda_0=1$ the Markov genie bound $I(X_2;Y_2|X_1)$ was evaluated for a 200-level discretization of the kernel $k$ (`code/markov_lb.py`). Its values are above the asymptote $\frac12\log A+\kappa$ and approach it.

   | Taps | $A=10$ | $A=10^2$ | $A=10^3$ | $A=10^4$ |
   |---|---|---|---|---|
   | $(1,0.5)$: $I(X_2;Y_2\mid X_1)$ | 0.4075 | 1.3171 | 2.3842 | 3.5054 |
   | $(1,0.5)$: asymptote | 0.0370 | 1.1883 | 2.3396 | 3.4909 |
   | $(1,1)$: $I(X_2;Y_2\mid X_1)$ | 0.3530 | 1.2003 | 2.2439 | 3.3569 |
   | $(1,1)$: asymptote | −0.1158 | 1.0355 | 2.1868 | 3.3381 |

   Each value of $I(X_2;Y_2\mid X_1)$ is a valid capacity lower bound, up to floating-point error.
9. **[heuristic] Memory helps only slightly at high SNR.** Restrict the genie bound of Claim 2 to i.i.d. inputs. The best i.i.d. constant $J_{\rm iid}=\sup_f[h(f)-\frac12\mathbb E\log(p_0U_2+p_1U_1)]$ with $U_1,U_2$ i.i.d. $\sim f$ falls short of $\log\rho$ by about 0.0079, 0.0088 and 0.0092 nats for $p_1/p_0=0.25,0.5,1$ (`code/iid_constant.py`, floating point). That i.i.d. inputs *cannot* do better at high SNR is unproved, since there is no matching i.i.d. converse.
10. **[conjectural] $L$ taps.** For $Y_t\sim\mathrm{Pois}(\lambda_0+\sum_{k=0}^Lp_kX_{t-k})$ I conjecture
    $$C=\tfrac12\log A+\log\mathsf M(p)+\mathsf P(p)-\tfrac12\log(2\pi e)+o(1).$$
    Here $\mathsf M(p)=\exp\frac1{2\pi}\int_0^{2\pi}\log|\sum_kp_ke^{ik\omega}|d\omega$ is the Mahler measure, and $\mathsf P(p)=\sup_U[h_{\rm rate}(U)-\frac12\mathbb E\log\sum_kp_kU_{t-k}]$. For $L=1$, $\mathsf M=\max(p_0,p_1)$ and $\mathsf P=\log\rho$, so Claim 5 is the case $L=1$. The proof of Claim 5 carries over when the tap polynomial has all zeros outside the closed unit disc (stable causal inverse), modulo routine changes. Mixed-phase taps need a new idea because there is no single time-reversal.
11. **[heuristic] Average-intensity constraint $\frac1n\sum\mathbb EX_t\le qA$.** The same argument with the tilted kernel $K_\nu(x,y)=K(x,y)e^{-\nu y}$ should give
    $$C=\tfrac12\log A+\min_{\nu\ge0}\big[\log(\max(p_0,p_1)\rho_\nu)+\nu q\big]-\tfrac12\log 2\pi e+o(1).$$
    Not checked in detail.

## Details

### Claim 1 (time reversal)

Put $W_j=X_{n+1-j}$ for $j=1,\dots,n$, and $W_{n+1}=X_0=0$. For $2\le t\le n$, $Y_t\sim\mathrm{Pois}(\lambda_0+p_0W_{n+1-t}+p_1W_{n+2-t})$. With $j=n+2-t\in\{2,\dots,n\}$ this is exactly the output $\tilde Y_j\sim\mathrm{Pois}(\lambda_0+p_1W_j+p_0W_{j-1})$ of the swapped-tap channel driven by $W^n$ (with $W_0:=0$).

Jointly with the inputs, $(Y_2,\dots,Y_n)$ therefore has the law of $(\tilde Y_2,\dots,\tilde Y_n)$. So
$$I(X^n;Y^n)\le I(X^n;Y_2^n)+H(Y_1)\le I(W^n;\tilde Y^n)+H_{\max},$$
since a $\mathbb Z_{\ge0}$ variable with mean $\le m$ has entropy at most that of the geometric law with mean $m$. The map $X\mapsto W$ is a bijection of feasible inputs that preserves peak and mean. Swapping roles gives the reverse inequality. Divide by $n$.

### Claim 2 (Markov genie bound)

By the chain rule, $I(X^n;Y^n)=\sum_tI(X_t;Y^n|X^{t-1})\ge\sum_tI(X_t;Y_t|X^{t-1})$.

Given $X_{t-1}$, the pair $(X_t,Y_t)$ is independent of $X^{t-2}$. This uses the Markov property of $X$ and the fact that the Poisson noise in $Y_t$ is independent of everything else. Hence $I(X_t;Y_t|X^{t-1})=I(X_t;Y_t|X_{t-1})$.

Take $X_1\sim\pi$ independent of $X_0=0$ and run a stationary chain. Then $I_n\ge(n-1)I(X_2;Y_2|X_1)$.

### Claim 3 (Perron data)

**Case $p_1=0$.** $K(x,y)=(p_0y)^{-1/2}$ has rank one: $\psi\equiv1$, $\varphi\propto y^{-1/2}$, $\rho=\int_0^1(p_0y)^{-1/2}dy=2/\sqrt{p_0}$.

**Case $p_0,p_1>0$.**

- *Existence.* $\iint K^2=\iint\frac{dx\,dy}{p_0y+p_1x}<\infty$, so $K$ is Hilbert–Schmidt and compact. Also $K\ge(p_0+p_1)^{-1/2}>0$. Jentzsch's theorem gives a simple eigenvalue $\rho>0$ equal to the spectral radius, with a.e.-positive eigenfunctions $\psi$ (for $K$) and $\varphi$ (for $K^{\top}$).
- *$\psi$ is bounded.* Bootstrap. First, $\psi(x)\le\rho^{-1}(p_1x)^{-1/2}\|\psi\|_1$. Next, by AM–GM $K\le(4p_0p_1xy)^{-1/4}$, which gives $\psi(x)\le c\,x^{-1/4}\int y^{-1/4}y^{-1/2}dy$. Finally $K\le(p_0y)^{-1/2}$ gives $\psi(x)\le\rho^{-1}\int(p_0y)^{-1/2}c\,y^{-1/4}dy<\infty$.
- *Lower bound and continuity.* $\psi\ge\rho^{-1}(p_0+p_1)^{-1/2}\|\psi\|_1>0$. Continuity follows by dominated convergence, with dominating function $(p_0y)^{-1/2}\psi_{\max}$. The same bootstrap gives $\varphi\le c\,y^{-1/2}$ and $\varphi\ge c'>0$.
- *Collatz–Wielandt.* $\rho\langle\varphi,f\rangle=\langle\varphi,Kf\rangle\le s\langle\varphi,f\rangle$ by Tonelli, with $\langle\varphi,f\rangle\in(0,\infty)$.
- *Symmetry.* $K_{p_1,p_0}(x,y)=K_{p_0,p_1}(y,x)$, and a transpose has the same spectral radius.

**Variational formula.** The kernel $k$ is Markov because $\int k(x,y)dy=(K\psi)(x)/(\rho\psi(x))=1$. Its stationary density is $\varphi\psi/\langle\varphi,\psi\rangle$. Under stationarity,
$$-\mathbb E\log k(U_0,U_1)=\tfrac12\mathbb E\log S+\log\rho+\mathbb E\log\psi(U_0)-\mathbb E\log\psi(U_1)=\tfrac12\mathbb E\log S+\log\rho,$$
where all terms are finite because $\psi$ is bounded above and below. So the sup is at least $\log\rho$.

Conversely, take any stationary $U$ with $h_{\rm rate}>-\infty$. Then $h_{\rm rate}\le h(U_1|U_0)\le-\mathbb E\log k(U_0,U_1)$ (Gibbs), and the right side equals $\tfrac12\mathbb E\log S+\log\rho$ by the same telescoping.

### Claim 4 (firm lower bound)

**Poisson fact (b).** $(\sqrt Y-\sqrt\mu)^2=(Y-\mu)^2/(\sqrt Y+\sqrt\mu)^2\le(Y-\mu)^2/\mu$, so $\beta\le4$. Split at $Y\ge(1-\delta)\mu$:
$$\beta(\mu)\le\frac{4}{(1+\sqrt{1-\delta})^2}+4\mu\,\Pr[Y<(1-\delta)\mu]\le\frac{4}{(1+\sqrt{1-\delta})^2}+4\mu e^{-\delta^2\mu/2},$$
using $(\sqrt Y-\sqrt\mu)^2\le\mu$ for $Y<\mu$ and the Poisson lower-tail Chernoff bound. Taking $\delta=\mu^{-1/3}$ gives $\beta(\mu)\to1$.

**The bound.** Use $X=AU$ with $U$ the chain $k$. Condition on $X_1=x'$. Then $V=2\sqrt{\lambda_0+p_1x'+p_0X_2}$ is a $C^1$ increasing function of $X_2$ with derivative $p_0/\sqrt{\mu_2}$, so
$$h(X_2|X_1,Y_2)=h(V|X_1,Y_2)-\log p_0+\tfrac12\mathbb E\log\mu_2.$$
Also
$$h(V|X_1,Y_2)\le h(V-2\sqrt{Y_2})\le\tfrac12\log\big(2\pi e\,\mathbb E\beta(\mu_2)\big).$$
On the input side, $h(X_2|X_1)=\log A+h(U_2|U_1)=\log A+\tfrac12\mathbb E\log S+\log\rho$ by Claim 3, and $\mathbb E\log\mu_2=\log A+\mathbb E\log(S+\lambda_0/A)$. Combining with Claim 2 gives Claim 4.

**The corrections vanish.** As $A\to\infty$, $\mathbb E\log(1+\lambda_0/(AS))\downarrow0$ by monotone convergence, since $\mathbb E|\log S|<\infty$. Also $\mathbb E\beta(\lambda_0+AS)\to1$ by dominated convergence, since $\beta\le4$ and $S>0$ a.s.

### Claim 5 (converse for $p_0\ge p_1$; combine with Claims 1, 3, 4)

**Poisson fact (a).** For $\mu\ge2$,
$$H(\mathrm{Pois}(\mu))\ge\tfrac12\log(2\pi e\mu)-\theta(\mu),\qquad\theta(\mu)=\tfrac{7}{6\mu}+\tfrac12e^{-\mu/8}\log\mu+\tfrac12e^{-\mu}\log2\pi.$$
Proof:

- By Robbins' Stirling bound, $-\log p(y)\ge\mu\phi(y/\mu)+\tfrac12\log(2\pi y)\mathbf 1\{y\ge1\}$, with $\phi(t)=t\log t-t+1$. This is exact at $y=0$.
- $\phi(t)\ge\frac{(t-1)^2}2-\frac{(t-1)^3}6$, because the difference is convex in $t$ (second derivative $1/t+t-2\ge0$) with a double zero at $t=1$. Hence $\mathbb E\mu\phi(Y/\mu)\ge\tfrac12-\tfrac1{6\mu}$.
- For $t\ge\frac12$, $\log t\ge(t-1)-2(t-1)^2$. Also $\mathbb E[(Y/\mu-1);Y\ge\mu/2]\ge0$, and $\Pr[Y<\mu/2]\le e^{-\mu/8}$. Together these give $\mathbb E[\log Y;Y\ge1]\ge(1-e^{-\mu/8})\log\mu-2/\mu$.

**Parameters.** $\delta=A^{-1/8}$, $\eta=1/\log A$, $M_A=\log A$, block length $T=\lceil A^{1/4}\rceil$, grid $\{g/G\}_{g=0}^G$ with $G=\lceil A\rceil$. Put $L=\log(\psi_{\max}/\psi_{\min})$ and $r_2(y)=1/((y+1)(y+2))$.

**State estimator.** For $s\in[0,1]$ put $u_s(y)=(y-\lambda_0-p_1As)/(p_0A)$ and $\sigma(y,s)=\mathrm{clip}_{[0,1]}(u_s(y))$. Define the window $W_s=\{y\in\mathbb Z_{\ge0}:u_s(y)\in[-2\delta,1+2\delta]\}$.

**Output distribution.** Let
$$r(y|s)=(1-\eta)r_1(y|s)+\eta r_2(y),\qquad r_1(y|s)=\frac{(y+1)^{-1/2}\psi(\sigma(y,s))}{\psi(s)Z(s)}\mathbf 1\{y\in W_s\},$$
with $Z(s)$ normalizing. Split time into blocks of length $T$. For a block starting at $t_0$ and $g\in\{0,\dots,G\}$, run $s^{(g)}_{t_0-1}=g/G$ and $s^{(g)}_t=\sigma(y_t,s^{(g)}_{t-1})$. Set $R=\prod_{\rm blocks}\frac1{G+1}\sum_g\prod_{t\in{\rm block}}r(y_t|s^{(g)}_{t-1})$, which is a pmf on $\mathbb Z_{\ge0}^n$.

**Normalizer lemma.** $\sup_sZ(s)\le p_0\rho\sqrt A\,(1+\zeta_A)$ with $\zeta_A\to0$. Proof: put $b=\lambda_0+p_1As$.

- *Central part.* For integers $y\in[b,b+p_0A]$, $(y+1)^{-1/2}\le\int_y^{y+1}v^{-1/2}dv$ and $\psi(\sigma(y,s))\le\psi(\sigma(v,s))+\omega_\psi(1/(p_0A))$, where $\omega_\psi$ is the modulus of continuity. Substituting $v=b+p_0Au$ and using $v\ge A(p_1s+p_0u)$, the central sum is at most
  $$p_0\sqrt A\,(K\psi)(s)+\frac{\psi_{\max}}{\sqrt{p_0A}}+2\omega_\psi\sqrt{p_0A+1}=p_0\sqrt A\rho\psi(s)+o(\sqrt A).$$
- *Lower margin* ($u\in[-2\delta,0)$): at most $2\psi_{\max}\sqrt{2p_0A\delta+2}=O(\sqrt{A\delta})$.
- *Upper margin* ($u\in(1,1+2\delta]$): at most $\psi_{\max}(2p_0A\delta+1)/\sqrt{p_0A}=O(\sqrt A\delta)$.

Divide by $\psi(s)\ge\psi_{\min}$.

**Pointwise bounds.** Put $F(y,s)=-\log r(y|s)-\log\psi(s)+\log\psi(\sigma(y,s))$. Then:

- for all $y$: $F\le\log\log A+2\log(y+3)+L$;
- for $y\in W_s$: $F\le-\log(1-\eta)+\log Z(s)+\frac12\log(y+1)$.

**Accounting.** Gibbs gives $H(Y^n)\le\mathbb E[-\log R]$. Lower-bound each block's mixture by its term at $g^*=$ the grid point nearest $U_{t_0-1}$. This is a function of $X$, which is allowed inside an expectation. The $\psi$ terms telescope inside each block, giving
$$I(X^n;Y^n)\le\big(\tfrac nT+1\big)\big(\log(G+1)+L\big)+\sum_t\mathbb E\Phi_t,\qquad \Phi_t=\mathbb E[F(Y_t,s_{t-1})|X^n,Y^{t-1}]-H(\mathrm{Pois}(\mu_t)).$$
Given $(X^n,Y^{t-1})$, $Y_t\sim\mathrm{Pois}(\mu_t)$, and $s_{t-1}$ is measurable with respect to these variables.

**Estimator error.** Let $e_t=s_t-U_t$ and $N_t=Y_t-\mu_t$. Clipping toward $[0,1]\ni U_t$ is a contraction, so $|e_t|\le\frac{p_1}{p_0}|e_{t-1}|+\frac{|N_t|}{p_0A}\le|e_{t-1}|+\frac{|N_t|}{p_0A}$. Hence
$$\mathbb E|e_t|\le\frac1{2G}+\frac{T\sqrt{\lambda_0+(p_0+p_1)A}}{p_0A}=O(A^{-1/4}),\qquad \Pr[|e_{t-1}|>\delta]=O(A^{-1/8}).$$
This is the only place where $p_1\le p_0$ is used.

**Case analysis.**

- *Always:* $\Phi_t\le B_A:=\log\log A+2\log(\lambda_0+(p_0+p_1)A+3)+L=O(\log A)$.
- *If $\mu_t\le M_A$:* $\Phi_t\le\log\log A+2\log(\log A+3)+L$, which is eventually below $\frac12\log A+\log(p_0\rho)-\frac12\log2\pi e$.
- *If $\mu_t>M_A$ and $|e_{t-1}|\le\delta$:* $u_{s}(Y_t)=U_t+\frac{p_1}{p_0}(U_{t-1}-s)+\frac{N_t}{p_0A}$. So $Y_t\notin W_s$ forces $|N_t|>p_0A\delta$, which has probability at most $\mu_t/(p_0A\delta)^2=O(A^{-3/4})$. Then
  $$\Phi_t\le\log Z-\log(1-\eta)+\tfrac12\log(\mu_t+1)-H(\mathrm{Pois}(\mu_t))+O(A^{-3/8}\log A),$$
  using Jensen and Cauchy–Schwarz on the out-of-window part. By (a) and the normalizer lemma, $\Phi_t\le\frac12\log A+\log(p_0\rho)-\frac12\log2\pi e+\zeta'_A$ with $\zeta'_A\to0$.

Summing, $\frac1nI(X^n;Y^n)\le\frac12\log A+\log(p_0\rho)-\frac12\log2\pi e+o_A(1)+O(A^{-1/8}\log A)+O(\frac{\log A}{A^{1/4}})+O(\frac{\log A}{n})$, uniformly over inputs.

**Conclusion.** For $p_0\ge p_1$, use $\log(p_0\rho)=\log(\max\cdot\rho)$ together with Claim 4. For $p_1>p_0$, apply Claim 1 and $\rho(p_0,p_1)=\rho(p_1,p_0)$.

### Claim 6 (strict penalty and monotonicity)

Let $K_0=(p_0y)^{-1/2}$, so $K_01=2/\sqrt{p_0}$. For $p_1>0$ and $x>0$, $(K1)(x)<2/\sqrt{p_0}$. Hence
$$\rho\langle\varphi,1\rangle=\langle\varphi,K1\rangle<\tfrac{2}{\sqrt{p_0}}\langle\varphi,1\rangle.$$
For $p_1<p_1'\le p_0$ the same pairing, using the left eigenfunction of the larger kernel, gives $\rho(p_0,p_1')<\rho(p_0,p_1)$. With $\max=p_0$ fixed, $\kappa$ is strictly decreasing.

Physical reading: the delayed tap adds shot noise of variance $p_1X_{t-1}$ to the observation of $X_t$. The information this tail carries about $X_{t-1}$ is worth only $O(1)$ at high SNR and does not compensate. By contrast, in AWGN ISI the high-SNR constant is governed by $\int\log|H|$, which never decreases when a tap is added.

### Claim 7 (certified enclosures)

For a piecewise-constant $f>0$ on a graded mesh $x_i=(i/N)^3$, $(Kf)(x)$ has a closed form and is nonincreasing in $x$. So on cell $i$, $\frac{(Kf)(x_{i+1})}{f_i}\le\frac{(Kf)(x)}{f_i}\le\frac{(Kf)(x_i)}{f_i}$, and Claim 3's Collatz–Wielandt bounds apply. All arithmetic is mpmath interval arithmetic at 80 bits. The test vector $f$ is a floating-point Perron vector, which does not affect rigour. Output: `code/rho_cert_N800_output.txt`.

## Verification

- **Proofs.** Claims 1–6 were checked by me only, line by line; there is no independent or formal check yet. There is no Lean statement for this problem: the problem has `lean_status: pending`, and the only Poisson module is `PoissonChannelDiscreteCapacity`. Nothing was run in Lean.
- **Claim 7.** `cd <repo> && .venv/bin/python attempts/poisson-channel-isi-bandwidth/code/rho_cert.py 800` (about 30 s; needs numpy and mpmath). Cross-check: $N=100$ and $N=200$ give nested, wider enclosures. The floating-point $\log\rho(1,1)\approx0.15188$ from `iid_constant.py` lies inside the certified interval.
- **Claims 8–9.** `.venv/bin/python .../markov_lb.py` (about 9 s) and `.../iid_constant.py` (about 4 s). These are floating point, not certified, and only illustrate.
- **Consistency checks.**
  - At $p_1=0$ the formula gives $\frac12\log(p_0A)-\frac12\log\frac{\pi e}2$.
  - The firm bound (Claim 4) is consistent with the numerics in Claim 8.
  - The converse genuinely fails for $p_1>p_0$: the recursion diverges geometrically, and resyncing every $T\sim c\log A$ symbols costs a constant. This is as it must be, because the bound would otherwise contradict Claim 4 combined with Claim 1.

### Check of the prior attempt `2026-12-12-codex-new-r1-d.md`

- *Window identity.* I re-derived it independently: per-output block information equals $g(m)-\mathbb Eg(S_0)-D_B/B$. Correct.
- *Claim 1 (curvature test).* Correct. I checked:
  - the posterior bound $\Delta_i\Delta_j\psi\le\log(1+h^2/[4\lambda(\lambda+h)])$, via $\mathbb EL^2\le(2\lambda+h)\mathbb EL-\lambda(\lambda+h)$;
  - the boundary-coordinate case;
  - that integrating the mixture derivative over $\theta\in[0,1]$, with the convexity bound valid for every output mixture, gives the gain.
  A useful corollary not stated there: since $\log(1+x)\le x$, the test holds whenever $h<2\sqrt{\lambda(a^2+b^2)}$.
- *Claim 2 (low-peak expansion).* The $\epsilon^3$ scaling and its constants are consistent with my own heuristic accounting: switching cost $\epsilon^3cr$ plus correlation cost $\epsilon^3J/r$. The second-order term of $D_B$ agrees with the $\chi^2$ expansion, $h^4\sum_{i,j}z_{ij}^2/(4\mu^2)$. I did not re-verify every error term.
- *Claim 3.* The HMM rank-$d$ lower bound ($d^{-3}\lesssim\epsilon^{1/3}$) is arithmetically consistent.
- *Overall.* I found **no error**. The writing is terse in places, for instance the stationarity and existence step and the $\lambda=0$ divergence estimate. The "binary at small peak" structure there contrasts with the continuous-state Markov structure found here at large peak.

## Dead ends

1. **Exact finite-$A$ capacity.** I tried to extend the prior window identity beyond the perturbative regime. The divergence term $D_B$ has no closed form once $h$ is not small, and I made no progress on exact optimality. This is still open.
2. **First-order output-Markov duality**, $R=\prod r(y_t|y_{t-1})$. This is not tight because $Y_{t-1}$ does not determine $X_{t-1}$: it leaves a constant gap of the order of $D_2$. The recursive inverse-filter state is needed.
3. **Memoryless relaxation** $H(Y^n)\le\sum H(Y_t)$. It loses exactly $D_2$ (0.22–0.89 nats in Claim 7).
4. **Direct converse for $p_1>p_0$.** The estimator error grows like $(p_1/p_0)^T$, so any resync scheme leaves an $O(1)$ loss. The obstruction is real, because the $\log p_0$ formula is false there. Resolved by time reversal (Claim 1). For $L\ge2$ with mixed-phase taps this is the open obstruction behind Claim 10.
5. **Comparing $C(p,p)$ with $C(p,p-\epsilon)$ by splitting off $Z_t\sim\mathrm{Pois}(\epsilon X_{t-1})$.** The extra observation itself has high SNR, so the comparison loses $\frac12\log(\epsilon A)$. Abandoned in favour of block resync, which handles $p_0=p_1$.

## Novelty check

**Where I looked:**

- Web searches (2026-12-13):
  - "discrete-time Poisson channel intersymbol interference high SNR capacity asymptotic";
  - "Poisson channel with memory capacity high signal-to-noise ratio intersymbol interference peak constraint upper bound duality";
  - "Poisson channel with memory capacity bounds optical ISI high power asymptotic prelog constant 2023 2024 2025".
- arXiv abstract of Yuan–Peng, arXiv:2607.22234v2 (finite support of optimal *i.i.d.* inputs for finite-memory Poisson channels; no high-power asymptotics, no Markov inputs, no capacity).
- The introduction of Cheraghchi–Ribeiro, arXiv:1801.02745 (memoryless DTP only).
- Search hits for deterministic-identification capacity of ISI-Poisson channels, arXiv:2211.11024 and arXiv:2504.20550. These concern identification scaling, not Shannon capacity.
- Arjmandi et al., arXiv:1410.3988, and Aminian et al. (2015), as cited by the prior attempt and the problem file: these are block and Markov bounds, mainly at low SNR.

I found no exact second-order high-SNR constant for any Poisson channel with ISI, and no statement that ISI strictly lowers high-SNR Poisson capacity.

**Caveats:**

- I could not access the Lapidoth–Moser (2009) full text, so its memoryless constant is quoted from memory. My proof re-derives it independently at $p_1=0$.
- I did not read Shamai–Lapidoth (1993) or Frey (1991), which concern continuous-time spectral or switching constraints (Model A).
- No priority claim beyond "not found in these searches".

**Assessment.** The main theorem (Claims 5–6) is plausibly a publishable note- or paper-level result: an exact high-SNR constant with an explicit asymptotically optimal Markov input, plus a qualitative shot-noise ISI penalty. Before any manuscript it needs an adversarial referee pass and a Lean formalization, which would be heavy: Jentzsch, Poisson tail bounds and duality.

## References

- Prior attempt: `attempts/poisson-channel-isi-bandwidth/2026-12-12-codex-new-r1-d.md` (checked above; extended to the opposite, high-peak regime).
- A. Lapidoth and S. M. Moser, "On the capacity of the discrete-time Poisson channel," *IEEE Trans. Inf. Theory* 55(1):303–322, 2009 (memoryless high-power constant; full text not re-read).
- M. Cheraghchi and J. Ribeiro, "Structural results and improved upper bounds on the capacity of the discrete-time Poisson channel," arXiv:1801.02745 (introduction read).
- R. Yuan and M. Peng, "Finite-Support Structure of Optimal i.i.d. Inputs for Finite-Memory Poisson Channels," arXiv:2607.22234v2 (abstract read).
- H. Arjmandi et al., LTI-Poisson channel capacity, arXiv:1410.3988; G. Aminian, A. Gohari, M. Mirmohseni, M. Nasiri-Kenari, *IEEE Trans. Mol. Biol. Multi-Scale Commun.*, 2015 (as cited in the problem file; not re-read).
- R. Jentzsch's theorem on positive integral operators (standard; e.g. H. H. Schaefer, *Banach Lattices and Positive Operators*, Springer 1974, Ch. V).
- H. Robbins, "A remark on Stirling's formula," *Amer. Math. Monthly* 62:26–29, 1955.
- Code: `code/rho_cert.py`, `code/rho_cert_N800_output.txt`, `code/markov_lb.py`, `code/iid_constant.py` (this directory).
