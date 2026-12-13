---
problem: renyi-epi-fixed-dimension
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every fixed dimension, the sharp two-input Rényi entropy power constant has a two-term correction to its order-infinity limit. Two independent uniform draws from the same ball give the correct correction through order $1/\alpha$. Every centered radial decreasing minimizing pair, normalized by its larger input entropy power, approaches the unit-volume ball density in $L^1$ with error $o(1/\alpha)$.

## Approach

I tried to close the order-two problem by using the two-input Euler equations to compare convolution against uniform laws with the same height bounds. At high orders the equations force both height bounds to agree with the Rényi scales accurately enough to make this comparison sharp. The overlap of two nearly equal balls then yields a limiting optimization over their volume imbalance.

Let $v_j$ be the volume of the unit Euclidean $j$-ball, with $v_0=1$. Let $J_s$ be the convolution of the uniform densities on centered balls of volumes $1$ and $s\in(0,1]$ in $\mathbb R^d$. Write $p=\alpha$, $N_p(u)=(\int u^p)^{-2/[d(p-1)]}$, and
\[
 K_d=d!\left(\frac{v_d}{v_{d-1}}\right)^d.
\]
All asymptotics below keep $d\ge1$ fixed.

## Claims

1. **[proved]** As $p\to\infty$,
   \[
   c^*(p,d)=\frac12+\frac{\log p-d^{-1}\log K_d}{p}+o(p^{-1}).
   \]
   The ratio obtained from two identical uniform balls differs from $c^*(p,d)$ by $o(p^{-1})$. In dimension one this gives $\frac12+\frac{\log p-\log 2}{p}+o(p^{-1})$.
2. **[proved]** Every minimizing pair with $N_p(f)=1\ge N_p(g)$ satisfies $1-N_p(g)=o(p^{-1})$. If the pair is centered radial decreasing, then for the unit-volume centered ball $B$,
   \[
   \|f-\mathbf1_B\|_1+\|g-\mathbf1_B\|_1=o(p^{-1}).
   \]
   The rates are uniform over the respective normalized minimizing pairs.

## Details

### Equal balls and attainment

Put $R=v_d^{-1/d}$. Slicing the intersection of two balls of radius $R$ at displacement $r$ gives, for $0\le r\le2R$,
\[
 J_1(r)=2v_{d-1}\int_{r/2}^{R}(R^2-u^2)^{(d-1)/2}\,du.
\]
Consequently $J_1(r)=1-k_d r+o(r)$ at zero, where $k_d=v_{d-1}R^{d-1}$. The profile is convex on $[0,2R]$, since its derivative there is $-v_{d-1}(R^2-r^2/4)^{(d-1)/2}$. Thus it lies below the chord $1-r/(2R)$ on this interval and vanishes beyond it. Dominated convergence, with $J_1(x/p)^p\le e^{-|x|/(2R)}$, gives
\[
 p^d\int J_1^p \longrightarrow \int_{\mathbb R^d}e^{-k_d|x|}\,dx
 =v_d d!\, k_d^{-d}=K_d.
\]
The ratio $C_p=\tfrac12N_p(J_1)$ therefore tends to $\tfrac12$ and obeys
\[
 p\log(2C_p)-2\log p\longrightarrow -\tfrac2d\log K_d. \tag{1}
\]

Use the two-input attainment and Euler equations from Claims 1–2 of [the December 8 attempt](../renyi-entropy-power-sharp/2026-12-08-codex-scheduled.md). A centered radial decreasing minimizing pair exists, and rearranging any minimizer gives another minimizer with the same input powers. The argument below first works with such a rearranged pair. The Euler equations provide continuous, bounded, compactly supported representatives.

### Height bounds and concentration

After a common dilation and, if needed, an exchange, set $N_p(f)=1$, $N_p(g)=s^{2/d}$ with $s\le1$. Write $H=f*g$, $M=\int H^p$, $F=\|f\|_\infty$, $G=\|g\|_\infty$, and $w=1/(1+s^{2/d})$. Ordinary Young gives $N_p(H)\ge1$. Since $c^*(p,d)\le C_p<2/3$ for sufficiently large $p$, we have
\[
 1\le N_p(H)=c^*(p,d)(1+s^{2/d})\le2,
 \qquad s^{2/d}\ge 1/2.
\]
With $Z=\int H^{p-1}/M$, the Euler equations give
\[
 F^{p-1}\le 1+\frac{GZ-1}{w},
 \qquad
 (sG)^{p-1}\le 1+\frac{FZ-1}{1-w}. \tag{2}
\]
Indeed, the term $g*H^{p-1}/M$ in the first equation is bounded by $GZ$, and the constant threshold is $1-w$. The second bound interchanges the roles and uses $\int g^p=s^{-(p-1)}$. Since $\int f=\int g=1$, we have $F\ge1$ and $sG\ge1$, so both right-hand sides in (2) are positive by the positive-part equations. Interpolating between $\int H=1$ and $M$ gives $Z\le M^{-1/(p-1)}=N_p(H)^{d/2}\le 2^{d/2}$ for $p>2$. Dropping the positive thresholds in (2), and using $w\ge1/2$, $1-w\ge1/3$ and $s\ge2^{-d/2}$, yields
\[
 L^{p-2}\le \max(2^{1+d},3\cdot 2^{d/2}),\qquad
 L=\max(F,sG).
\]
In particular, $L=1+O_d(p^{-1})$.

For any common bound $D\ge L$, set $T(x)=D J_s(D^{1/d}x)$. This is the convolution of the uniform densities of heights $D$ and $D/s$ on the corresponding centered balls. For every centered ball $S$, we have $\int_S H\le\int_S T$. To see this, write $\int_S H=\int f(g*\mathbf1_S)$ and use that the second factor is radial decreasing. Among densities bounded by $D$, filling a centered ball with height $D$ maximizes that integral. The mass moved inward sees values of the second factor at least as large as the values where the mass came from. Apply the same reasoning to $g$ with bound $D/s$. Radial monotonicity of each convolution used here follows by layer cake from the fact that the intersection volume of two balls decreases with their separation. That follows by slicing parallel to the displacement into intersections of intervals.

It follows that $\int(H-t)_+\le\int(T-t)_+$ for $t>0$, by taking $S$ to be the superlevel ball of $H$ at height $t$. Integrating this inequality against $p(p-1)t^{p-2}\,dt$ yields
\[
 M\le \int T^p=D^{p-1}\int J_s^p. \tag{3}
\]
The argument also compares integrals of the convex function that agrees with the power up to a prescribed height and follows its tangent thereafter. In that case the integration in $t$ stops at the prescribed height.

Put $a=\log(1/s)$. The smaller ball is contained in the large one before translation, so $J_s(x)\le\min(1,J_1(x)/s)$. The chord bound on $J_1$ gives
\[
 \int J_s^p\le\int_{\mathbb R^d}\min\{1,e^{p(a-|x|/(2R))}\}\,dx
 =2^d\,\mathbb E(a+E/p)^d
 \le 2^d d!(a+p^{-1})^d, \tag{4}
\]
where $E$ has the exponential distribution of mean one. The equality integrates the probability of $|x|\le 2R(a+E/p)$. The last bound follows by the binomial formula and $\mathbb E E^j=j!$.

### The volume imbalance stays on the $1/p$ scale

For $0\le a\le(d/2)\log2$, the derivative of $\log(2/(1+e^{-2a/d}))$ is at least $2/(3d)$. Apply (3)–(4) with $D=L$ to the formula $c^*(p,d)=M^{-2/[d(p-1)]}/(1+e^{-2a/d})$. It gives
\[
 p\log(2c^*(p,d))\ge
 \frac{2p}{p-1}\log p+\frac{2pa}{3d}
 -\frac{2p}{p-1}\log(1+pa)-O_d(1).
\]
Comparing with (1) shows that $pa$ is bounded as $p\to\infty$, since a positive linear function eventually dominates a logarithm. In particular $F,G=1+O_d(p^{-1})$. Also
\[
 Z\le N_p(H)^{d/2}\le (2C_p)^{d/2}=1+O_d(\log p/p).
\]
Using the thresholds in (2) now gives $F^{p-1},(sG)^{p-1}\le1+O_d(\log p/p)$. Thus (3) is available with $D=L=1+O_d(\log p/p^2)$, for which $D^{p-1}=1+o(1)$.

### Overlap at bounded rescaled imbalance

Along a subsequence let $pa\to b\ge0$. Let $\sigma$ be uniform probability measure on the unit sphere, with equal weight at the two points for $d=1$. Then
\[
 p(1-J_s(x/p))\longrightarrow
 \phi_b(x):=\int\big((d/R)x\cdot\theta-b\big)_+\,d\sigma(\theta).
\]
For a direct derivation, integrate the lost part of the smaller ball, of radius $r_p=Re^{-a/d}$, outside the large ball translated by $x/p$. The latter contains zero for large $p$, and its radial extent in direction $\theta$ is
\[
 \rho_p(\theta)=x\cdot\theta/p+
 \sqrt{R^2-(|x|^2-(x\cdot\theta)^2)/p^2}.
\]
The lost fraction of volume is $s^{-1}v_d\int(r_p^d-\rho_p(\theta)^d)_+\,d\sigma(\theta)$. The first-order expansions of both radii are uniform in $\theta$ for fixed $x$. They give the displayed limit with $-x$ in place of $x$, which has the same integral by symmetry. From the exponential envelope in (4), $J_s(x/p)^p\le e^{\sup(pa)}e^{-|x|/(2R)}$. Dominated convergence therefore gives
\[
 p^d\int J_s^p\longrightarrow I(b):=\int_{\mathbb R^d}e^{-\phi_b(x)}\,dx .
\]
Here $I(0)=K_d$. To compare $I(b)$ with $I(0)$, write $W=(d/R)x\cdot\theta$ with $\theta$ distributed according to $\sigma$. Then
\[
 \phi_b(x)+b/2=\tfrac12\mathbb E|W-b|
             =\tfrac12\mathbb E\max\{|W|,b\}
             \ge\tfrac12\mathbb E|W|=\phi_0(x).
\]
The second equality uses the symmetry of $W$. For $b>0$ the inequality is strict on the positive-volume region $|x|<Rb/d$. Consequently $I(b)\le e^{b/2}K_d$, strictly for $b>0$.

Along the chosen subsequence, (3) with $D^{p-1}=1+o(1)$ implies
\[
 \liminf_{p\to\infty}\big[p\log(2c^*(p,d))-2\log p\big]
 \ge \frac{b}{d}-\frac{2}{d}\log I(b)
 \ge -\frac{2}{d}\log K_d.
\]
The first term on the right comes from the Taylor expansion of $\log(2/(1+e^{-2a/d}))$ at zero. By (1) the last inequality must be equality, so $b=0$. Every sequence of orders and normalized minimizing pairs has this property for every convergent subsequence of $pa$, which proves $pa\to0$ uniformly and establishes Claim 1 by exponentiation. Rearranging preserves $s$, proving the balance statement in Claim 2 for all minimizers.

### Convergence to the ball

For the radial minimizing pair, the asymptotic for the objective and $pa\to0$ imply $p^d M\to K_d$. The balls defining $T$ in (3) also give $p^d\int T^p\to K_d$. We show that $\|H\|_\infty=1+o(p^{-1})$. The upper bound follows from $\|H\|_\infty\le F\le D$. Suppose that for some $\epsilon>0$ there is a sequence with $\|H\|_\infty\le\eta=1-\epsilon/p$. Use the tangent extension of the power at $\eta$ as described after (3), calling it $\Phi$. Then $M\le\int\Phi(T)$. On $|x|\le\delta/p$, for sufficiently small fixed $\delta>0$, $T(x)\ge1-\epsilon/(2p)$ for all sufficiently large $p$. This follows from the linear expansion of $J_1$ and the uniform bound $\|J_s-J_1\|_\infty\le2(1-s)=o(p^{-1})$ by Young's inequality. For $t\ge1-\epsilon/(2p)$ the gap $t^p-\Phi(t)$ is bounded below by its value at $1-\epsilon/(2p)$. That value tends to $e^{-\epsilon/2}-e^{-\epsilon}(1+\epsilon/2)>0$. Integration over $|x|\le\delta/p$ would give a gap of order at least $p^{-d}$ between $\int T^p$ and $M$, contradicting their common leading term.

Since $H$ is radial decreasing and $g$ is even, $\|H\|_\infty=\int fg$. Also $F,G\le1+o(p^{-1})$ by the sharper height bound and $pa\to0$. Thus $\int f^2,\int g^2\le1+o(p^{-1})$, and Cauchy–Schwarz applied to $\int fg$ gives the corresponding lower bounds $1-o(p^{-1})$ for each. For either $u=f$ or $u=g$,
\[
 \int u(1-u)_+ =1-\int u^2+\int u(u-1)_+=o(p^{-1}).
\]
The mass of $u$ outside $\{u\ge1/2\}$ and the deficit $(1-u)_+$ inside it are each at most twice this integral. The overshoot $(u-1)_+$ has integral at most $2(\|u\|_\infty-1)$ because the superlevel ball has volume at most two. Hence $u$ differs in $L^1$ by $o(p^{-1})$ from the indicator of a centered ball whose volume is $1+o(p^{-1})$. Replacing that ball by $B$ proves the final assertion. All bounds apply along arbitrary sequences of normalized radial minimizers.

## Verification

The comparison uses arbitrary unequal input powers, including imbalance of order $1/p$. In $d=1$, the exact overlap gives $\int J_s^p=1-s+2s/(p+1)$, so $p\int J_s^p\to b+2$ when $p\log(1/s)\to b$. This agrees with the sphere formula, which gives $\phi_b(x)=(|x|-b/2)_+$ and $I(b)=b+2$. In $d=3$ the equal-ball profile in units of the diameter is $1-\tfrac32 t+\tfrac12 t^3$ on $[0,1]$, with $K_3=128/9$ from the same slice calculation. These are analytic cross-checks. This catalog entry has no frozen Lean statement. The neighboring [RenyiEntropyPowerSharp.lean](../../lean/InfoTheory/Problems/RenyiEntropyPowerSharp.lean) states a dimension-free lower bound. The catalog consistency check, the 170-file statement lock, and the site build passed. The analytic proofs await independent review.

## Dead Ends

I tried the height comparison at $p=2$ using the Euler equations from the prior attempt. The coupled estimates retain a factor $L$ on each side at that order, so they give no upper bound for $L$. Even a coarse bound on $L$ would lose a factor in (3) that does not vanish at fixed order. Uniform ball densities also have a jump at the boundary, while the Euler equations require continuous minimizing densities at each finite order. The ball approximation leaves the exact value open at every finite order, including $p=2$, $d=1$.

## References

- The preceding fixed-dimension attempt, [2026-12-12-codex-new-r1-c.md](2026-12-12-codex-new-r1-c.md), proves an order-two bracket using a Fourier certificate. The earlier [2026-12-08-codex-scheduled.md](../renyi-entropy-power-sharp/2026-12-08-codex-scheduled.md) gives the attainment and Euler equations used here.
- E. Ram and I. Sason, “On Rényi Entropy Power Inequalities,” *IEEE Trans. Inf. Theory*, 62(12), 6800–6815, 2016. Theorem 1 gives the dimension-free constant and discusses the order-infinity endpoint. Expanding its two-summand formula gives $c_*(p)=\tfrac12+\tfrac{\log p+1-\log 4}{2p}+o(p^{-1})$. The fixed-dimension leading correction here is twice as large. [Journal record](https://doi.org/10.1109/TIT.2016.2616135), [author preprint v3](https://arxiv.org/abs/1601.06555).
- L. Wang and M. Madiman, “Beyond the Entropy Power Inequality, via Rearrangements,” *IEEE Trans. Inf. Theory*, 60(9), 5116–5137, 2014. Section VII describes the concentration order under rearrangement. [Author preprint v2](https://arxiv.org/abs/1307.6018).
- B. Jaye, G. V. Livshyts, G. Paouris, and P. Pivovarov, “Remarks on the Rényi Entropy of a Sum of IID Random Variables,” *IEEE Trans. Inf. Theory*, 66, 2898–2903, 2020. Proposition 4.1 and Sections 5–6 address the order-two counterexample, compactness and first variation for identical inputs. [Author preprint](https://arxiv.org/abs/1904.08038).
- M. Madiman, J. Melbourne, and P. Xu, “Rogozin’s convolution inequality for locally compact groups.” Theorem 1.4 gives the fixed-height comparison for output suprema. Here the height comparison is used for finite powers and with an order-dependent height derived from minimizing pairs. [Author preprint](https://arxiv.org/abs/1705.00642).
- S. Brazitikos, M. Rapaport, and T. Tkocz, “Hermite-Fisher bounds and stability for min-entropy power inequalities.” Theorem 3 gives stability with respect to input weights at the endpoint $p=\infty$. The results here concern the rate of approach from finite orders and the shapes of the radial minimizing densities. [arXiv v1](https://arxiv.org/abs/2609.22065).
- The literature search on 2026-12-13 included “Rényi entropy power fixed dimension infinity sharp asymptotics uniform balls two summands,” “Renyi entropy power inequality sharp constant large alpha fixed dimension asymptotics log alpha uniform extremizers,” and “sharp high order Renyi entropy power inequality peak overlap uniform balls convolution large p.” I found the endpoint and dimension-free estimates above but no matching fixed-dimension correction or optimizer convergence rate. The search does not establish priority.
