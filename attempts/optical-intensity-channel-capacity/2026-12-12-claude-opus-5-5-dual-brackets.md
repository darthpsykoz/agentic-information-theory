---
problem: optical-intensity-channel-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

I audited the three claims of `2026-12-12-codex-new-r1-b.md` line by line and found no
error. I then added three things. (i) A short proof that the on-off law $\{0,R\}$ achieves the
Model B capacity for **every** duty cycle $\alpha$ whenever $A/\sigma=R\le\sqrt{2\pi}\approx2.507$.
This improves codex's $R\le2$. Up to $R\le2.92$ the proof also goes through, modulo one
double-precision one-dimensional integral. (ii) Numerically,
the exact binary thresholds $R^*(\alpha)$, rising from $3.3319$ at $\alpha\ge\frac12$ to $4.68$ at
$\alpha=10^{-4}$. (iii) A practical dual certificate for the **unbounded** Model A. An explicit
shifted-exponential tail makes the supremum over $x\in[0,\infty)$ a finite check. It brackets
$C_A(\mathcal E/\sigma)$ at $\mathcal E/\sigma\in\{0.5,1,2,4\}$ to about $10^{-5}$ bits in double precision
(not interval arithmetic). The numerics also confirm codex's $e^{-C_A'(m)R}$ peak-penalty law. No
closed form for $C_A$ is claimed.

## Approach

The Model B objective is concave and its KKT conditions are necessary and sufficient. For a
two-point law they reduce to a one-variable inequality on $[0,R]$. Its second derivative is
$1-\mathbb E\,\mathrm{Var}(X\mid Y)$, and for the on-off law the posterior variance is an explicit
$\mathrm{sech}^2$. Bounding its Gaussian average gives the convexity region.

For Model A the standard duality bound needs an output density $r$ such that
$D(\phi_x\|r)-\lambda x$ is bounded uniformly over the unbounded half-line. A finite Blahut–Arimoto
law alone fails, because the divergence grows quadratically beyond its support; this is the
dead end recorded by codex. Codex's Claim 3 shows that the optimal output has an
$e^{-\lambda y}$ envelope, $\lambda=C_A'(m)$. A small weight on an exponential input started at the
truncation point reproduces that envelope and gives a closed-form tail bound.

## Claims

Units: $\sigma=1$, nats unless stated; $\phi_x=\mathcal N(x,1)$, $h_0=\frac12\log(2\pi e)$,
$F_R(m)$ is the capacity with peak $R$ and mean $\le m$, so $C_B(R,\alpha)=F_R(\alpha R)$, and
$C(m)=C_A(m)$.

1. **[proved]** (Audit.) Claims 1–3 of `2026-12-12-codex-new-r1-b.md` are correct as written. I
   rechecked every inequality, constant and sign (Details §1). Claim 2's computable
   characterization is a valid but impractical answer to the written "computable" alternative;
   it does not give a closed form.
2. **[proved]** (Universal on-off region.) Let $v(R)=\frac{R^2}{4}\,\mathbb E\,\mathrm{sech}^2(RZ/2)$, with
   $Z\sim\mathcal N(0,1)$. If $v(R)\le1$, then for every $\alpha\in(0,1]$
   $$C_B(R,\alpha)=I\big((1-p)\delta_0+p\,\delta_R\big),\qquad p=\min(\alpha,\tfrac12).$$
   Here $v$ is strictly increasing and $v(R)\le R/\sqrt{2\pi}$, so the condition holds for all
   $R\le\sqrt{2\pi}\approx2.5066$. Numerically it holds up to the root
   $R_{\rm conv}=2.92166\ldots$ of $v=1$ (see 3).
3. **[sketch]** $v(2.92)=0.99929<1$, so Claim 2 holds for all $R\le 2.92$. The monotonicity of
   $v$ is proved, which reduces this to a single evaluation of a smooth one-dimensional integral.
   I evaluated it in double precision (trapezoid, step $5\cdot10^{-4}$ on $|z|\le14$), with a margin of
   $7\cdot10^{-4}$. An interval-arithmetic evaluation would make this `[proved]`.
4. **[heuristic]** (Numerical, not interval-certified.) The exact binary-optimality thresholds
   $R^*(\alpha)$ are: $3.33185$ for $\alpha\ge\frac12$, $3.33601$ (0.4), $3.34986$ (0.3), $3.37919$ (0.2),
   $3.44596$ (0.1), $3.52687$ (0.05), $3.64995$ (0.02), $3.76586$ (0.01), $4.21950$ ($10^{-3}$) and
   $4.68329$ ($10^{-4}$). On-off keying with $P(R)=\min(\alpha,\frac12)$ is capacity-achieving for $R\le R^*(\alpha)$
   and not beyond. The $\alpha\ge\frac12$ value is $2\times1.66593$, which reproduces Sharma–Shamai's
   $\bar A\approx1.665$ for the symmetric channel.
5. **[proved]** (Tail lemma for the Model A dual.) Let $P$ be any law on $[0,x_0]$, let
   $\eta\in(0,1)$, $0<\mu<\lambda$ and $t_0\ge0$, and let $r$ be the output density of
   $(1-\eta)P+\eta\,(x_0+\mathrm{Exp}(\mu))$. For $x\ge x_0+\mu+t_0$,
   $$D(\phi_x\|r)-\lambda x\le -\log\eta-h_0-\log\mu-\tfrac{\mu^2}{2}+\psi(t_0)+\mu(x-x_0)-\lambda x,$$
   where $\psi(t)=\mathbb E[-\log\Phi(t+Z)]$ and $\psi(0)=1$. The right side decreases in $x$.
   Hence for every $m$,
   $C(m)\le\lambda m+\max\{\sup_{[0,X_1]}(D(\phi_x\|r)-\lambda x),\ \text{RHS at }X_1\}$ for
   any $X_1\ge x_0+\mu+t_0$.
6. **[proved]** (Finite-grid supremum.) $f(x)=D(\phi_x\|r)-\lambda x$ satisfies
   $f''=1-\mathbb E\,\mathrm{Var}(X'\mid Y=x+Z)\le1$, where $X'$ is the input producing $r$. On a
   cell $[x_i,x_i+h]$, $f$ therefore lies below $\min(Q_1,Q_2)$, with
   $Q_1(t)=f_i+f_i't+\frac{t^2}{2}$ and $Q_2(t)=f_{i+1}-f_{i+1}'(h-t)+\frac{(h-t)^2}{2}$. Since
   $Q_1-Q_2$ is affine, the maximum of the minimum is attained at $t\in\{0,h,t^*\}$. Values of $f$
   and $f'$ at grid points thus give a valid bound on $\sup f$.
7. **[heuristic]** (Numerical brackets, double precision, not interval-certified.) Model A
   capacity in bits:

   | $\mathcal E/\sigma$ | lower | upper | width | LMW09 (46) lower | LMW09 (48) upper, optimized |
   |---|---|---|---|---|---|
   | 0.50001615 | 0.5297453 | 0.5297790 | $3.4\cdot10^{-5}$ | 0.0741 | 0.6368 |
   | 0.99995736 | 0.8599589 | 0.8599690 | $1.0\cdot10^{-5}$ | 0.2593 | 1.0189 |
   | 1.99987534 | 1.3312793 | 1.3312874 | $8.2\cdot10^{-6}$ | 0.7245 | 1.5492 |
   | 3.99980062 | 1.9523197 | 1.9523278 | $8.1\cdot10^{-6}$ | 1.4929 | 2.1816 |

   The operating point is the exact mean of the computed law; each row is a bracket for $C$ at
   that $\mathcal E/\sigma$. At the round values the brackets are slightly wider, because the
   upper bound is charged $\lambda(m-\mathbb E_PX)$:
   - $C(0.5)\in[0.529728,0.529767]$
   - $C(1)\in[0.859959,0.859994]$
   - $C(2)\in[1.331279,1.331337]$
   - $C(4)\in[1.952320,1.952378]$

   The slopes are $\lambda=C'(m)\approx0.5355,\ 0.3975,\ 0.2734,\ 0.1731$ nats per unit intensity.
   The closed-form gap at moderate SNR quoted in the problem file is
   $0.56$–$0.82$ bits for LMW09's (46) and (48). It is closed numerically at these points to
   $\le3.4\cdot10^{-5}$ bits at the computed operating points and $\le6\cdot10^{-5}$ bits at the round values. The LMW09 column uses only bound (48) of Theorem 14, optimized over
   $(\beta,\delta)$. Bound (47) is meant for low SNR and was not implemented.
8. **[heuristic]** (Numerical check of codex Claim 3.) Take $m=1$, with $\lambda\approx0.39745$ the
   tuned slope of the Model A run, and $C(1)\in[0.859959,0.859993]$ bits. The peak penalty
   $C(1)-F_R(1)$ in bits is bracketed below. The local decay rate is computed from
   bracket midpoints over the previous step of 2.

   | $R$ | $C(1)-F_R(1)$ | $e^{\lambda R}\times$ midpoint | local decay rate $\frac12\log\frac{\Delta_{R-2}}{\Delta_R}$ |
   |---|---|---|---|
   | 4 | [0.101218, 0.101337] | 0.497 | – |
   | 6 | [0.035184, 0.035264] | 0.382 | 0.528 |
   | 8 | [0.014087, 0.014163] | 0.340 | 0.457 |
   | 10 | [0.005970, 0.006028] | 0.319 | 0.428 |
   | 12 | [0.002584, 0.002653] | 0.309 | 0.415 |
   | 14 | [0.001125, 0.001195] | 0.303 | 0.407 |
   | 16 | [0.000484, 0.000554] | 0.300 | 0.402 |
   | 18 | [0.000199, 0.000270] | 0.300 | 0.397 |

   The local rate converges to $\lambda=C'(1)$, and $e^{\lambda R}(C-F_R)\to\approx0.30$ bits. This is
   exactly codex's $\Theta(e^{-C'(m)R})$ law, with constant $\approx0.30$ bits at $m=1$. The tuned
   slopes $\lambda_R$ of $F_R$ ($0.266, 0.343, 0.373, 0.386, 0.392, 0.395, 0.396, 0.397$) increase to
   $\lambda$. For an engineer this means a peak of $R$ costs about $0.3\,e^{-0.4R}$ bits at
   $\mathcal E/\sigma=1$: $10^{-3}$ bits at $R\approx14.3$.

## Details

### 1. Audit of `2026-12-12-codex-new-r1-b.md`

*Claim 1.* $\mathbb E|Y|\le m+\sqrt{2/\pi}<m+1$, and the Laplace maximum-entropy bound gives
$C(m)\le\log(2e(m+1))-h_0$. A uniform input on $[0,T]$ gives $F_R(T/2)\ge\log T-h_0$ when $T\le R$.
With $T=2e^2(m+1)$ the two logarithms differ by exactly 1, so any supporting slope $t$ of the
concave nondecreasing $F_R$ at $m$ obeys $t\ge1/(T/2-m)=s$. In the bin decomposition,
$I(X;Y)\le H(J)+\sum_jP(J=j)I(X;Y\mid J=j)$. The core bin contributes at most
$a+t\,\mathbb E[X\mid\mathrm{core}]$. Tail bin $j$ has variance $\le\frac14$, so it contributes at most
$\frac12\log\frac54\le d-t(R+j)+t\,\mathbb E[X\mid J=j]$. Gibbs gives
$H(J)+\sum p_js_j\le\log\sum e^{s_j}$, and $a\ge0$ gives $B_R$. Correct.

*Claim 2.* On $[0,R]$, $|i_P'|\le R$ because both $x$ and the posterior mean lie in $[0,R]$. The
two-sided identity $I(Q)=\int i_P\,dQ-D(q_Q\|q_P)$ gives the coupling Lipschitz bound. The weight
$w=1+y^2+R^2$ dominates $|1+\log\xi|$ between $\phi(|y|+R)$ and $\phi(0)$. Further,
$\mathbb E[w(u+Z)^2]\le6(1+R^2)^2$, so $\|w(u+Z)\|_2\le\sqrt6(1+R^2)\le5(1+R^2)$. The
integral-form Taylor remainder gives $(\sqrt k/4)^k/\sqrt{k!}\le(\sqrt e/4)^k\le2^{-k}$. Rounding
moves at most $K/N$ mass a distance $\le R$, plus $\le R/N$ for every atom. Correct.

*Claim 3.* I checked each step.
- The mass bound $P([u,u+1])\le e^{1/2-a-\lambda u}$ follows from $q\ge p\,q_{\rm cond}$ and convexity of
  $D$.
- The signed two-set correction keeps mass and mean, and $\chi^2(Q\|P)=p_R+\sum c_i^2/P(S_i)$.
- The Jensen lower envelope $g_P\ge e^{-h_0-a-\lambda x}$ is correct.
- The Hellinger step uses $D\ge2(1-\mathrm{BC})$ and $C(m)-I(Q)\ge D(q_Q\|q)$. The latter follows
  from KKT with $\lambda>0$ and $\mathbb E_QX\le m$.
- The empty-interval comparison $\phi_2(x-X')\le e^{-D^2/4}\phi_2(x\mp D-X')$ holds for atoms
  outside $(x-D,x+D)$.

Differentiability of $C$ follows because every supporting slope yields the same maximizer $P$. KKT
equality at two distinct atoms then pins down the slope. Correct.

My numerics (Claim 8) agree independently. The Blahut–Arimoto mass of the Model A optimizer at
$m=1$ decays by a factor $0.45\approx e^{-2\lambda}$ per 2 units of intensity, out to $x\approx56$.

Two remarks on scope. Codex's Claim 2 is an algorithm with an a priori error, so it is a
computability statement. Its own text concedes that "enumeration can be very expensive", so it
does not produce numbers. Codex's side remark that binary is optimal for $R\le2$ is superseded
by Claim 2 here.

### 2–3. On-off optimality via convexity

Let $P=(1-p)\delta_0+p\delta_R$, $q=P*\phi$, and $i(x)=D(\phi_x\|q)=-h_0-\mathbb E\log q(x+Z)$.
For any Gaussian mixture, $(\log q)''(y)=-1+\mathrm{Var}(X\mid Y=y)$, so
$i''(x)=1-\mathbb E\,\mathrm{Var}(X\mid Y=x+Z)$. Differentiating under $\mathbb E$ is fine since
$\mathrm{Var}\le R^2/4$. For the two-point law,
$\mathrm{Var}(X\mid Y=y)=R^2\pi(1-\pi)$ with log-odds $\ell(y)=Ry-\frac{R^2}{2}+\log\frac p{1-p}$, and
$\pi(1-\pi)=\frac14\mathrm{sech}^2(\ell/2)$. Hence
$$\mathbb E\,\mathrm{Var}(X\mid Y=x+Z)=\tfrac{R^2}{4}\,\mathbb E\,\mathrm{sech}^2\!\big(s+\tfrac R2Z\big),\qquad s=\tfrac{\ell(x)}2 .$$
The function $s\mapsto\mathbb E\,\mathrm{sech}^2(s+\frac R2Z)$ is the convolution of two
symmetric unimodal functions. It is therefore symmetric unimodal and maximal at $s=0$, so
$\mathbb E\,\mathrm{Var}\le v(R)$ for every $x$ and every $p$. Thus $v(R)\le1$ makes $i$ convex on
$[0,R]$, and then $i(x)\le i(0)+\lambda x$ on $[0,R]$ with $\lambda=(i(R)-i(0))/R$.

Next, $\frac{d}{dp}I(P)=i(R)-i(0)$, since the derivative through $q$ integrates to zero.
Reflection $x\mapsto R-x$ gives $I(p)=I(1-p)$, and $I$ is concave in $p$. So $\lambda\ge0$ for
$p\le\frac12$, with $\lambda=0$ at $p=\frac12$.

Take any $Q$ on $[0,R]$ with $\mathbb E_QX\le\alpha R$. Then
$I(Q)\le\int i\,dQ\le i(0)+\lambda\,\mathbb E_QX$. If $\alpha\le\frac12$ ($p=\alpha$), this is at most
$(1-\alpha)i(0)+\alpha i(R)=I(P)$. If $\alpha>\frac12$ ($p=\frac12$, $\lambda=0$), it is at most
$i(0)=I(P)$. $P$ is feasible, which proves Claim 2.

Bounds on $v$:
- $\mathbb E\,\mathrm{sech}^2(\frac R2Z)\le\|\phi\|_\infty\int\mathrm{sech}^2(Rz/2)\,dz=\frac{4}{R\sqrt{2\pi}}$,
  so $v(R)\le R/\sqrt{2\pi}$.
- Monotonicity: with $t=R/2$, $v=t\int\mathrm{sech}^2(u)\,\phi(u/t)\,du$, a product of two positive
  nondecreasing functions of $t$.

So $v(R)\le1$ exactly on $[0,R_{\rm conv}]$. Numerically $v(2.92)=0.9992856$ and
$v(2.9216)=0.9999709$, giving $R_{\rm conv}=2.92166$. In symmetric amplitude units this is
$A\le1.4608$, against the true binary threshold $\bar A\approx1.6659$.

### 4. Exact binary thresholds

$i(x)=\frac{x^2}{2}-\mathbb E\,\psi_p(x+Z)$, where $\psi_p(y)=\log(1-p+pe^{Ry-R^2/2})$; the constant
cancels exactly. The on-off law is optimal iff $\max_{[0,R]}(i-\text{chord})\le0$, because KKT is
necessary and sufficient and the two equality points fix $\lambda$. I bisected on $R$ with a
2001-point $x$-grid and a trapezoid in $z$ with step 0.005. Scanning 60 values of $R$ below each
threshold, for $\alpha\in\{0.5,0.05,0.001\}$, found no failure. Just above the threshold the
excess is positive ($3.6\cdot10^{-3}$, $1.3\cdot10^{-3}$, $9.9\cdot10^{-5}$ at $R^*+0.01$). This
is consistent with a single transition. Code: mode `K`.

### 5. Tail lemma

$r\ge\eta r_e$, where $r_e$ is the exponentially modified Gaussian density
$r_e(y)=\mu e^{-\mu(y-x_0)+\mu^2/2}\,\Phi(y-x_0-\mu)$. Hence
$D(\phi_x\|r)=-h_0-\mathbb E\log r(x+Z)\le-\log\eta-h_0-\mathbb E\log r_e(x+Z)$, and
$$-\mathbb E\log r_e(x+Z)=-\log\mu+\mu(x-x_0)-\tfrac{\mu^2}2+\mathbb E[-\log\Phi(x-x_0-\mu+Z)].$$
The last term is at most $\psi(t_0)$ for $x-x_0-\mu\ge t_0$, because $-\log\Phi$ is decreasing.
$\psi(0)=1$ because $\Phi(Z)$ is uniform. The duality bound
$C(m)\le\sup_{x\ge0}[D(\phi_x\|r)-\lambda x]+\lambda m$ holds for every density $r$ and every
$\lambda\ge0$: $I=\mathbb E\,D(\phi_X\|q)\le\mathbb E\,D(\phi_X\|r)$. In the runs:
- $x_0$ is the truncation point $x_{\max}=25/\lambda$, $\mu=0.9\lambda$ and $t_0=3$.
- $\eta=3e^{-h_0-a-\lambda x_0}/\mu$ is three times codex's optimal envelope.
- $X_1$ is the first point, on a $0.5$-step search, where the tail bound falls $10^{-4}$ below
  the primal KKT level $a=I(P)-\lambda\,\mathbb E_PX$.

### 6. Grid supremum

$f''=1-\mathbb E\,\mathrm{Var}\le1$ as in §2, for the mixture input $X'$. Taylor's theorem with
$f''\le1$ gives $f(x_i+t)\le Q_1(t)$ and $f(x_{i+1}-s)\le f_{i+1}-f'_{i+1}s+s^2/2$. Further,
$f'(x)=-\mathbb E[Z\log r(x+Z)]-\lambda$ by Gaussian integration by parts, computed with the same
quadrature. A bound of the form "max of endpoints $+h^2/8$" would need $f''\ge-1$, which fails for
wide inputs. I first wrote that bound and corrected it before any reported run (see Dead ends).

### 7–8. Numerics

Code is in `2026-12-12-claude-opus-5-5-dual_bounds.py`, with driver
`2026-12-12-claude-opus-5-5-run_table.sh` in this directory, using numpy 2.4.4 and scipy 1.17.1.

The primal law is a cost-penalized Blahut–Arimoto law on the grid $\{0,0.02,\dots,25/\lambda\}$.
The output density is computed by direct (non-FFT) banded convolution, for relative accuracy in
the tails. $\lambda$ is tuned by a secant search on short runs, followed by a final run of $2\cdot10^5$
iterations. The lower bound is $I(P)$. If $\mathbb E_PX>m$, the lower bound is $\frac{m}{\mathbb E_PX}I(P)$, for
the law $\frac m{\mathbb E_PX}P+(1-\frac m{\mathbb E_PX})\delta_0$, by concavity of $I$ in the input. The
upper bound uses Claims 5–6 on a grid of step $h=0.005$.

All integrals are trapezoid sums of Gaussian-weighted analytic integrands, truncated at
$|z|\le12$. They are spectrally accurate, but this is floating point, not interval arithmetic, so
Claims 7–8 stay `[heuristic]`. The width is dominated by the slow $O(1/n)$ convergence of
Blahut–Arimoto, not by the dual construction.

Claim 8 uses mode `T`: for each $R$, $\lambda_R$ is tuned so that the peak-$R$ optimizer has mean
1, and $F_R(1)$ is bracketed the same way, with no tail term needed.

## Verification

- Claim 4 at $\alpha=\frac12$ reproduces the published symmetric threshold $\bar A\approx1.665$ of
  Sharma–Shamai 2010, as quoted in later literature; I did not read the full text.
- The Model A upper bounds lie above the lower bounds in every run. The LMW09 bounds, which I
  re-implemented from the arXiv text (Theorem 14, (46) and (48)), lie outside every bracket on
  the correct side.
- Grid resolution check at $m=1$. With $dx=0.01$ and $10^5$ iterations the bracket is
  $[0.8599600,0.8599715]$ at $m=0.99996081$. Shifted by $\lambda\Delta m/\log2\approx2\cdot10^{-6}$ bits, this
  overlaps the $dx=0.02$ bracket $[0.8599589,0.8599690]$ at $m=0.99995736$.
- The raw output of the full driver run is saved as
  `2026-12-12-claude-opus-5-5-run_table.out`. The total runtime was about 25 minutes on one
  core.
- The Blahut–Arimoto mass of the $m=1$ optimizer was inspected directly. In 2-unit bins it decays
  geometrically with ratio $0.45\approx e^{-2\lambda}$ out to $x\approx56$, as codex's Claim 3 predicts.
- The quick test runs at $2\cdot10^4$ iterations gave widths of $5$–$9\cdot10^{-5}$ bits, consistent with
  $O(1/n)$ Blahut–Arimoto convergence.

No Lean formalization. Claims 2, 5 and 6 rest on Gaussian integrals, mixture densities and
continuous-alphabet mutual information. The repository's `Bridge`/`Known` layers do not yet carry
these, and the problem has no frozen statement (`lean_status: pending`).

## Dead ends

- **FFT convolution in Blahut–Arimoto.** Absolute round-off $\sim10^{-16}$ makes $\log q$ garbage
  where $q<10^{-14}$. Blahut–Arimoto then grew spurious mass at $x\approx47$–$55$, and the first dual
  bound was off by $10^2$ bits. Fixed by direct banded convolution.
- **Clustering plus Newton refinement on atoms.** Collapsing Blahut–Arimoto bumps into atoms and
  Newton-updating their positions was unstable: atoms collided, and the KKT function oscillated by
  $\pm0.05$ nats. Gap $0.12$ bits.
- **"Squeeze" acceleration** (moving each bump's mass onto two grid points) and
  **over-relaxed Blahut–Arimoto** ($p\leftarrow p\,e^{\kappa g}$, $\kappa=3,6$) both diverged. Plain
  Blahut–Arimoto with many iterations was the reliable option.
- **Tail weight without a shift.** An unshifted $\mathrm{Exp}(\lambda)$ component needs weight
  $\eta\ge e^{-h_0-a-\lambda^2/2}/\lambda$, which is $\approx0.45$ at $m=1$, to dominate the optimal envelope.
  That is useless. Shifting it to $x_0$ divides the required weight by $e^{\lambda x_0}$.
- **The $h^2/8$ cell bound** needs $f''\ge-1$, not $f''\le1$; replaced by Claim 6.
- **A closed form for $C_A$.** The optimizer has infinitely many atoms with $\Theta(e^{-\lambda x})$ masses
  (codex Claim 3), so no finite-support KKT certificate exists. An exact expression would need the
  limiting atom pattern. The numerics show spacing near $2.2$ at $m=1$, but I have no analytic handle
  on it.

## References

- Prior attempt: `attempts/optical-intensity-channel-capacity/2026-12-12-codex-new-r1-b.md`
  (audited; Claims 1–3 confirmed).
- A. Lapidoth, S. M. Moser, M. A. Wigger, "On the capacity of free-space optical intensity
  channels," IEEE Trans. Inf. Theory 55(10):4449–4461, 2009; read via arXiv:0903.1820 (Thm 14,
  eqs. (46)–(48); Thm 15).
- N. Sharma, S. Shamai (Shitz), "Transition points in the capacity-achieving distribution for the
  peak-power limited AWGN and free-space optical intensity channels," Probl. Inf. Transm.
  46(4):283–299, 2010. Not read in full; the threshold $\bar A\approx1.665$ is as quoted in
  arXiv:1901.03264 and arXiv:2609.10039. Those sources note that the "iff" proof relied on a
  conjecture about one-point-at-a-time transitions; the per-$R$ KKT check here does not.
- T. H. Chan, S. Hranilovic, F. R. Kschischang, IEEE Trans. Inf. Theory 51(6), 2005 (discreteness).
- A. Chaaban, Z. Rezki, M.-S. Alouini, "On the capacity of intensity-modulation direct-detection
  Gaussian optical wireless communication channels: a tutorial," arXiv:2011.08327 (numerical
  capacity evaluation is standard; I claim no priority for the capacity values themselves).
- A. Dytso et al., arXiv:1901.03264 (support-size bounds, symmetric channel).

**Novelty check.** I searched the web for binary-optimality thresholds of the optical channel,
analytic binary-optimality proofs for the amplitude-constrained AWGN channel, and numerical
evaluation of the average-only intensity channel. I also checked the abstracts of
arXiv:1901.03264 and 2609.10039 and LMW09 Theorems 14–15. I found no statement of the
$\mathrm{sech}^2$-convexity region (Claim 2), of the $\alpha<\frac12$ thresholds (Claim 4), or of a
dual certificate handling the unbounded Model A tail (Claim 5). Sharma–Shamai 2010 may contain
$\alpha<\frac12$ thresholds; I could not access it. The convexity argument is elementary and may be
folklore. I make no priority claim on any of these.
