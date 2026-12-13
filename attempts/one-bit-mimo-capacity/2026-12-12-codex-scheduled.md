---
problem: one-bit-mimo-capacity
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For every invertible real two-by-two channel, a sufficient condition for exactly four optimal symbols is $P\ge12\,\mathrm{tr}((HH^\top)^{-1})$. The input law is unique there. I give a certified example at $P=16$, the first equivalent of the capacity deficit for arbitrary full row rank, and a two-symbol theorem at low power.

## Approach

[The previous attempt](2026-12-12-codex-new-r1-f.md) already gives an all-power characterization in terms of global maximizers. I tried to determine their number directly. The sign of the curvature near a decision boundary obstructs a global argument. Away from the boundaries, the output entropy penalty has small curvature compared with the conditional entropy. A bound on the price of power forces **every** optimal symbol into this region. A separate expansion then resolves the cost of unequal margins within each orthant.

## Claims

1. **[proved]** With two linearly independent rows and $P\ge12\,\mathrm{tr}((HH^\top)^{-1})$, there is a unique optimal input, one point per open receive orthant, with equal weights on opposite points. A two-variable convex minimization with two strictly convex inner problems recovers it. For $H=\left(\begin{smallmatrix}1&0\\2&4\end{smallmatrix}\right)$ at $P=16$ the capacity in bits lies strictly between $1.99661178433298042075$ and $1.99661178433298042077$.
2. **[proved]** For any fixed real full-row-rank $H$ with $n$ rows, the same uniqueness and one-point-per-orthant conclusion holds for all sufficiently high powers. The equivalent below gives the exponential rate and leading factor of the capacity deficit, including when a unit-margin constraint is tight with zero multiplier. It also gives the first correction to uniform symbol probabilities.
3. **[proved]** In arbitrary dimensions, if the largest singular value is positive and simple, the unique optimum for all sufficiently small positive powers is a single equiprobable antipodal pair. Its direction is analytic in power at zero up to a sign.

## Details

**Common setup.** Use nats except in the numerical bracket. Write $N=2^n$, $U$ for the uniform output, $W_x$ for the sign distribution at $x$, $\phi,\Phi,Q$ for the standard normal density, cdf and upper tail, $g(t)=h(Q(t))$ with binary entropy $h$, and $p=\|x\|^2$. Then
$$
\log N-I=D(\nu\|U)+E\sum_i g((HX)_i),
\qquad \nu=E W_X.
$$
The second-moment ball is weakly compact by tightness and lower semicontinuity. The bounded continuous integrands give attainment. Strict entropy concavity gives a common output $\nu$ for all optimizers, hence $\nu_y=\nu_{-y}$ by reflection.

At $P>0$ let $\lambda\ge0$ be any supergradient of the finite concave nondecreasing capacity in power. Every optimizer maximizes $I-\lambda E p$ over finite-power laws and $\lambda(P-Ep)=0$ by the supporting line. Differentiating a mixture with a point mass gives
$$
D(W_x\|\nu)-\lambda p\le C-\lambda P
$$
with equality on every optimal support by integration and continuity. All entries of $\nu$ are positive. For full row rank write $G=(HH^\top)^{-1}$. By transmitting $H^\top G y\sqrt{P/\mathrm{tr}G}$ with uniform signs $y$, the output is uniform and
$$
0<\Delta(P):=\log N-C(P)\le n g(\sqrt{P/\mathrm{tr}G}).
$$
Strict positivity follows from attainment and positive conditional entropy. Thus $\lambda>0$ since $C$ tends to $\log N$. All support points use the least-power preimage of their receive vector.

For a sign vector $y$, put $S_y=\mathrm{diag}(y)$, $G_y=S_yGS_y$, $x=H^\top G S_y t$ with nonnegative margins $t$, and $p_y(t)=t^\top G_y t$. The support condition becomes minimization of
$$
J_y(t)=\sum_i g(t_i)+E_{W_x}\log(N\nu_Y)+\lambda p_y(t).
$$
Every support point has $J_y(t)=\Delta+\lambda P$.

**1. Forcing four symbols.** For $n=2$ write $\nu_y=(1+r y_1y_2)/4$, $\beta=\operatorname{atanh}r$, $m=2\Phi-1$, and $q_y(t)=y_1y_2m(t_1)m(t_2)$. The middle term of $J_y$ is $\beta q_y-\log\cosh\beta$. At the stated threshold,
$$
r^2/2\le D(\nu\|U)\le\Delta(P)<0.006,\qquad
\lambda P\le6\Delta(5P/6)<0.084.
$$
The first inequality follows by differentiating twice in $r$, the second display bound on $\lambda$ from the supporting line. Hence $|r|<0.11$, $|\beta|\le-\log(1-|r|)<0.12$. Every support point satisfies
$$
\sum_i g(t_i)<0.006+0.084+0.12<g(1.5).
$$
Thus both margins exceed $1.5$. Since $Q(1.5)<0.09$, $|q_y|>0.82^2$. Both signs of $q_y$ must occur since $E q_y=r$.

For $t\ge1.5$ let $L(t)=\log(\Phi(t)/Q(t))$. Integration by parts gives $Q(t)\ge t\phi(t)/(1+t^2)$ by bounding the remainder $\int_t^\infty \phi(s)/s^2\,ds$ by $Q(t)/t^2$. Consequently
$$
\frac{g''(t)}{\phi(t)}=tL(t)-\frac{\phi(t)}{\Phi(t)Q(t)}
\ge t\left(2.3-\frac{1+1/1.5^2}{0.91}\right)>0.7t.
$$
Here $L(1.5)>2.3$. In the Hessian of $\beta q_y$ the absolute diagonal contributions are at most $2|\beta|t_i\phi(t_i)$, and the off-diagonal at most $4|\beta|\phi(t_1)\phi(t_2)$. Since $\phi(1.5)<0.13$, strict diagonal dominance proves positive definiteness after adding the entropy Hessian, for **any** $|\beta|\le0.12$. The power term adds $2\lambda G_y$.

There is therefore at most one support point per orthant, even in the union of all optimizers. Reflection and the two required signs give four candidates. The four transition columns $W_x$ are independent by strict diagonal dominance, since the intended sign has probability above $0.91^2$. The common output uniquely determines the weights, so reflection gives equal masses within each pair and all four occur.

Explicitly, for $y=(1,\pm1)$ put $F_y=\sum_i g(t_i)+\beta q_y+\lambda p_y$. Then
$$
C=\min_{|\beta|\le0.12,\ 0\le\lambda\le\log(4)/P}
\left[\log4+\log\cosh\beta+\lambda P-
\min_y\inf_{t_i\ge1.5}F_y(t)\right].
$$
Indeed use $D(\nu\|U)\ge\beta r-\log\cosh\beta$ on the true optimum, whose margins are already localized. Equality holds at the supporting pair above, with $\lambda P\le C$ by comparison with zero power. The outer objective is convex as a supremum of convex functions. Any minimizing pair gives equality on both orbits, so the inner minimizers determine the margins and the weights follow from $E q_y=\tanh\beta$. Stationarity at a nonzero contact fixes $\lambda$ once $\beta$ is fixed. The use of an infimum permits $\lambda=0$ at trial parameters.

**Certified example.** For the matrix in Claim 1, $\mathrm{tr}G=21/16$ and $12\,\mathrm{tr}G=15.75$. With $s=y_2$ and $y_1=1$, $p_y(u,v)=u^2+(v-2su)^2/16$. The optimal positive margins in the two orbits, each coordinate within $2\cdot10^{-12}$, are
$$
t_+=(3.551886566665,\ 7.103774262889),\qquad
t_-=(3.452418788284,\ 4.040733048679).
$$
The checker below uses longer rational trial coordinates $a_s$ and a trial $\lambda$. Choose the trial orbit weights to give power exactly 16 and $\beta$ from their actual output. Let $V$ be their weighted mean of $F_y(a_s)$ and put
$$
B=\min_s\left(F_y(a_s)-\frac{21}{4\lambda}\|\nabla F_y(a_s)\|^2\right).
$$
Since $\lambda_{\min}(G)\ge\det G/\mathrm{tr}G=1/21$, the Hessian bound and completion of the square give $F_y(t)\ge B$ on the restricted domain. Subtracting $V$ or $B$ from $\log4+\log\cosh\beta+16\lambda$ gives the trial rate or a capacity upper bound, respectively.

For the location guarantee, $E_\star F_y(t)\le V$ by the entropy inequality and optimality. Both true orbit weights exceed $1/4$ since $|r|<0.11$ and $0.82^2<|q_y|\le1$. In each of the two orthants consider the minimizer of $F_y$ over margins at least $1.5$. Both the trial and true mean excess over $B$ are at most $V-B$, both laws give each orbit mass above $1/4$, and constrained strong convexity bounds each distance to this minimizer by $\sqrt{84(V-B)/\lambda}$. The code checks $V-B<10^{-30}$ and $\lambda>0.0008$, so the sum of the distances is below $10^{-12}$.

**2. General full row rank.** As $P\to\infty$, $\lambda P\le2\Delta(P/2)\to0$ and $\nu\to U$. The contact equation for $J_y$ forces all margins to infinity uniformly on the support. On $t_i\ge1.5$ the Hessian of $E_{W_x}\log(N\nu_Y)$ has absolute diagonal entries bounded by $2b t_i\phi(t_i)$ and off-diagonals by $4b\phi(t_i)\phi(t_j)$, where $b=\max_z|\log(N\nu_z)|$. Indeed the expectation is multilinear in the individual sign probabilities, with first and mixed partials given by averaged first and second differences. Since $b\to0$, the entropy Hessian dominates for fixed $n$. Thus there is at most one point in each orthant by strict convexity. The channel tends uniformly to the intended sign on the support. As $\nu\to U$, every orthant is used with probability $w_y\to1/N$. Column independence as in Claim 1 gives uniqueness.

Let an overbar mean uniform average over $y$. Define the unit-margin problems and their multipliers by
$$
z_y=\arg\min_{z_i\ge1}p_y(z),\qquad
\mu_y=G_y z_y,\qquad
k_y=p_y(z_y)=\sum_i\mu_{yi},\qquad K=\overline{k_y}.
$$
Indeed $\mu_{yi}\ge0$ and $\mu_{yi}(z_{yi}-1)=0$ by coordinate optimality. Set
$$
T=P/K,\qquad g_0=g(\sqrt T),\qquad
c=\exp\left(\overline{\sum_i\mu_{yi}\log\mu_{yi}}/K\right)
$$
using $0\log0=0$. The sharp equivalent and symbol probabilities are
$$
\Delta(P)\sim cK g_0\sim \frac{cK\sqrt T}{2\sqrt{2\pi}}e^{-T/2},
\qquad
Nw_y=1+\frac{c}{2}Tg_0(K-k_y)+o(Tg_0).
$$
Furthermore the true margins satisfy $t_y=\sqrt T z_y+o(1)$ and, for every $\mu_{yi}>0$,
$$
\sqrt T(t_{yi}-\sqrt T)\longrightarrow \log(c/\mu_{yi}).
$$

**Achievability.** The elementary tail bounds $t/(1+t^2)\le Q(t)/\phi(t)\le1/t$ give $g(t)\sim t\phi(t)/2$. Thus $g(\sqrt T+d/\sqrt T)/g_0\to e^{-d}$ uniformly on bounded $d$ intervals. Use uniform signs with margins $\sqrt T z_y+d_y/\sqrt T$. Choose $d_{yi}=\log(c/\mu_{yi})$ for positive multipliers and $\log T$ elsewhere. The mean power is
$$
KT+2\overline{\mu_y^\top d_y}+\overline{p_y(d_y)}/T=P+O(\log^2 T/T)
$$
since the middle term vanishes. Rescale all margins to meet power exactly. This changes the $d$ entries by $o(1)$. Zero multipliers contribute $o(g_0)$ to conditional entropy even at equality $z_{yi}=1$, by monotonicity and comparison with any fixed positive $d$. The remaining terms average to $(cK+o(1))g_0$. The probability of any sign error is $O(g_0)$, so $\nu$ differs from uniform by $O(g_0)$ and its divergence is $O(g_0^2)$ by Taylor expansion.

**Converse.** For the optimal constellation, every $g(t_{yi})=O(g_0)$ by achievability and the lower bound on $w_y$. Thus sign errors have probability $O(g_0)$ and $w_y=1/N+O(\sqrt{g_0})$ by $D(\nu\|U)=O(g_0)$ and local quadratic growth. Each power is $O(T)$ by feasibility. Replacing the weights by uniform in the power average costs $O(T\sqrt{g_0})=o(1)$.

Write $v_y=t_y-\sqrt T z_y$, and $d_{yi}=\sqrt T v_{yi}$ on positive multipliers only. Since those constraints are tight, the exact power expansion gives
$$
2\overline{\sum_{i:\mu_{yi}>0}\mu_{yi}d_{yi}}+\overline{p_y(v_y)}=o(1).
$$
All these $d$ are bounded below by monotonicity and $g(t_{yi})=O(g_0)$, using comparison with $\sqrt T-M/\sqrt T$ for large fixed $M$. The power identity then bounds them above. For $\mu>0$,
$$
e^{-d}+c\mu d\ge c\mu(1+\log(c/\mu))
$$
with equality precisely at $d=\log(c/\mu)$. Summing over positive multipliers, averaging and using the power identity yields
$$
\Delta/g_0\ge\overline{\sum_{i:\mu_{yi}>0}e^{-d_{yi}}}+o(1)
\ge cK+(c/2)\overline{p_y(v_y)}+o(1).
$$
Achievability forces $v_y\to0$ and equality asymptotically in every scalar inequality. Compactness of the $d$ intervals gives the asserted coordinate limits.

Finally $\lambda/g_0\to c/2$. Indeed for fixed $a>0$ squeeze $\lambda$ between the forward and backward capacity slopes of step $a$, use $\Delta(P\pm a)/\Delta(P)\to e^{\mp a/(2K)}$, then send $a$ to zero. In the contact equation the expected log term is $\log(N\nu_y)+o(g_0)$ by the sign error bound and $b=o(1)$. Conditional entropy is $O(g_0)$ and $p_y(t_y)=Tk_y+o(T)$. This gives the displayed probability expansion by exponentiating and using $w_y-\nu_y=O(g_0)$.

For comparison, equal-margin inversion has deficit $n g(\sqrt{P/\mathrm{tr}G})$. Always $K\le\mathrm{tr}G$ by testing the all-ones vector. In Claim 1's example, the two unit-margin solutions are $(1,2)$ and $(1,1)$, with multipliers $(1,0)$ and $(11/8,3/16)$. Thus $K=41/32<21/16$ and the exponential decay rate increases from $8/21$ to $16/41$ per unit power.

**3. Small positive powers.** Let $f(t)=\log2-g(t)$. We use $f(t)<t^2/\pi$ for $t\ne0$. For completeness, with $e=m'$ and $J=\operatorname{atanh}m$, $eJ'=e^2/(1-m^2)$ strictly decreases on the positive half-line. Its reciprocal is proportional to
$$
e^{t^2}\Phi(t)\Phi(-t)
=\frac1{2\pi}\int_{[0,\infty)^2}e^{-(u^2+v^2)/2}\cosh(t(u-v))\,du\,dv
$$
by shifting the two tails and symmetrizing. Thus $f'(t)=e(t)\int_0^t J'(s)\,ds<t e(0)J'(0)=2t/\pi$ for $t>0$. This uses the scalar argument of the previous attempt.

Put $A(x)=D(W_x\|U)=\sum_i f((Hx)_i)$, $\rho=\|H\|_2^2/\pi$ and let $v$ be a top unit right singular vector. Then $A(x)<\rho p$ for $x\ne0$. The uniform pair $\pm\sqrt P v$ has output $U+O(P)$ by reflection, hence $C(P)=\rho P+O(P^2)$ by the deficit identity and Taylor expansion. Consequently $\lambda\to\rho$ by secants, and the optimal output tends to $U$.

Every contact tends to zero. Indeed $D(W_x\|\nu)$ stays bounded uniformly as the output approaches uniform, so contacts stay bounded because $\lambda\to\rho>0$. Any limit must satisfy $A(x)=\rho p$ and hence vanish. To resolve the remaining degeneracy, let $R$ range over symmetric output laws near $U$ and write
$$
D(W_{\sqrt{s}u}\|R)=D(U\|R)+s\,B(s,u,R),\qquad \|u\|=1.
$$
Here $B$ is jointly real analytic locally at $s=0$ by evenness in $\sqrt{s}$ and positivity of the probabilities. At $(0,U)$ its directional objective is $\|Hu\|^2/\pi$ with just two nondegenerate antipodal maxima by simplicity. By compactness and the implicit function theorem, for all nearby parameters only the two continuing maxima can be global, and both are by symmetry. For a one-dimensional input the sphere itself is just this pair.

Write $b(s,R)=\max_u B(s,u,R)$, analytic there. At $U$, using $f(t)=t^2/\pi-(\pi-1)t^4/(3\pi^2)+O(t^6)$ gives
$$
b_s(0,U)=-\frac{\pi-1}{3\pi^2}\sum_i(Hv)_i^4<0
$$
by stationarity on the sphere. Hence $s b(s,R)-\lambda s$ is strictly concave on a common small interval starting at zero. For the actual optimal output all support radii squared must maximize this function there, so there is only one, necessarily $P$ by full power. The two conditional laws are distinct and exchanged by reflection, forcing equal weights. Finally, the rate of a uniform pair divided by $P$ is analytic at zero after removing the singularity, with the same leading Rayleigh quotient because the output divergence is $O(P^2)$. Applying the same sphere argument to this rate proves analytic dependence of the direction without assuming regularity of the optimal output.

## Verification

Run `python3 -B attempts/one-bit-mimo-capacity/code/four_points.py` from the repository root. [The certificate](code/four_points.py) uses rational intervals with outward rounding, Machin's identity and alternating series for the Gaussian density and integral, and range reduction with a geometric tail bound for logs. The trial points were located by floating-point root finding. Only the rational inequalities enter the proof. The script checks the scalar inequalities in Claim 1 and the specific bracket and margin errors. It does not verify the analytic arguments. No independent review or Lean verification. The problem has `lean_status: pending` and no paired statement in this revision.

## Dead ends

Directly extending the strict convexity proof to every power fails since $g''(0)=-2/\pi$. The power penalty can help, but its coefficient is determined by the optimizer. Also, keeping all tight margins at exactly $\sqrt T$ loses the leading factor in general. Tight constraints with zero multiplier require special care since $\log(c/\mu)$ diverges there. The exact intermediate-power transitions and a sharp universal support bound for two rows remain open here. The full-row-rank high-power results do not cover proportional rows.

## References

- [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md), especially the dual support condition, scalar curvature argument and open support partition question.
- J. Mo and R. W. Heath Jr., [author manuscript](https://arxiv.org/pdf/1410.7353), Proposition 4, (41) and (54)–(55). In their complex setting they already use inversion and maximize the minimum margin separately for each sign vector at a fixed symbol power. Homogeneity gives the directions of our unit-margin problems. Here the average cost $K$ sets the common scale, with unequal symbol powers, multiplier-dependent shifts, and a matching converse for the leading factor.
- A. Mezghani, J. A. Nossek and A. L. Swindlehurst, [author manuscript](https://arxiv.org/pdf/1712.05728), Theorem 1 and Lemma 1, for low-SNR entropy expansions under moment assumptions. Claim 3 localizes every support point under only a second-moment constraint, giving an exact two-symbol interval.
- N. I. Bernardo et al., [author manuscript](https://arxiv.org/pdf/2204.04033), introduction and conclusions, for the distinct analog combining problem.
- Searches included real 2x2 one-bit MIMO optimal constellations at finite SNR, 2025–26, SIMO ternary optimality, low-SNR dominant eigenvector signaling, and one-bit capacity gap exponents at high SNR. I found no matching threshold, deficit equivalent or exact low-power support theorem in the sources checked. No priority claim.
