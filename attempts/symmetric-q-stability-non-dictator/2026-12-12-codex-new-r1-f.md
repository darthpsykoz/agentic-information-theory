---
problem: symmetric-q-stability-non-dictator
date: 2026-12-12
attempter: codex-new-r1-f
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

For each fixed correlation and all sufficiently large real orders, the supremum over odd majorities is exactly the Gaussian limit and no finite width attains it. I also obtain this optimum on a product of a fixed number of bits and arbitrarily many Gaussian coordinates, with an order threshold depending on the bit count. The unrestricted Boolean upper bound remains open.

## Approach

I tried to beat wide majorities by keeping some influential bits and letting the rest form a Gaussian threshold. In the extreme tail the resulting optimization reduces to reverse hypercontractivity, with a fourth-order obstruction to perturbing the threshold. For the majority benchmark itself, exponential tilting and comparison with whole Gaussian lattice cells give a uniform sign even at arbitrarily large widths.

## Claims

Fix $0<r=\rho<1$, $d=1-r^2$, $\nu=d/r^2$, and write $\phi,\Phi,Q=1-\Phi$ for the standard normal density, CDF and upper tail, respectively. Set $G_q=2\mathbb E\Phi(Z/\sqrt\nu)^q$ for standard normal $Z$.

1. **[proved]** For $q\ge q_0(r)$ and every odd $m$, $S_q(\mathrm{Maj}_m,r)<G_q$. The supremum is $G_q$, approached only as $m\to\infty$. More precisely, as $q\to\infty$ with $(\log q)^2/m\to D\in[0,\infty]$,
   $$\frac{S_q(\mathrm{Maj}_m,r)}{G_q}\longrightarrow
   \exp\big(-(\nu+1)(\nu+2)D/3\big).$$
2. **[proved]** On the product of $k$ uniform bits and any positive finite number of independent standard Gaussian coordinates, with independent noise of correlation $r$ on each coordinate (Gaussian copies use $rZ+\sqrt d\,Z'$), every balanced indicator has $S_q\le G_q$ for $q\ge q_1(r,k)$. A Gaussian half-space attains equality. Thus in Claim 1's regime the original upper bound is equivalent to having a common threshold over all $k$ (for eventual optimality at fixed $r$).

## Details

**Proof of Claim 1.** Put $x=\sum X_i/\sqrt m>0$, $t=x/\sqrt m$, $h=m^{-1/2}$, $C_x=[x-h,x+h]$. Let $p_x$ be this atom's mass, $w_x$ the standard Gaussian mass of $C_x$, and $e_x$ the conditional probability of a negative noisy sum $S=\sum Y_i$. Write $u(z)=Q(z/\sqrt\nu)$ and $\bar u_x=\mathbb E[u(Z)\mid Z\in C_x]$. We show for all sufficiently large $m$, with constants depending only on $r$, that
$$
x\ge A\quad\Longrightarrow\quad
p_x\le w_x\exp(-c x^4/m),\qquad e_x\ge\bar u_x.
$$
On $0<x<A$ we have $p_x/w_x=1+O_A(1/m)$ and $e_x=u(x)+O_A(1/m)$.

Indeed, for $t\le\delta$ with $\delta>0$ sufficiently small, Stirling gives
$$
\log(p_x/w_x)=-m[I(t)-t^2/2]+O((1+x^2)/m),\qquad
I(t)=\tfrac12[(1+t)\log(1+t)+(1-t)\log(1-t)].
$$
Here $I(t)\ge t^2/2+t^4/12$ by its series. Both $w_x/(2h\phi(x))$ and $\bar u_x/u(x)$ are $1+O((1+x^2)/m)$ by midpoint Taylor expansion of $\phi$ and $\phi u$ (Mills bounds give logarithmic first derivatives $O(1+x)$ and relative second derivatives $O(1+x^2)$ throughout the cell, with $xh\le1$). For $t\ge\delta$, $p_x\le e^{-mI(t)}$ by Chernoff, including $t=1$ by continuity, and $w_x\asymp h\phi(x)$, which suffices.

The conditional log transform per bit is
$$
K_t(a)=m^{-1}\log\mathbb E[e^{-aS}\mid x]
=\tfrac12\log(1+d\sinh^2 a)-t\,\operatorname{atanh}(r\tanh a).
$$
Its minimizer $\lambda$ solves $d\sinh\lambda\cosh\lambda=rt$. Write $J=-K_t(\lambda)$, $v=K_t''(\lambda)$. Then
$$
J'(t)=\operatorname{atanh}(r\tanh\lambda)\le r\lambda<t/\nu,\qquad
J(t)\le t^2/(2\nu)-c t^4.
$$
The last bound follows from $\lambda=\tfrac12\operatorname{asinh}(2rt/d)$ by Taylor expansion at zero and compactness elsewhere. Also $v=d+O(t^2)$ by symmetry and $v$ stays bounded away from zero.

For clarity, the needed tail approximation for $t\le\delta$ is
$$
e^{mJ}e_x=H(\lambda\sqrt{mv})+O((1+x)/m),\qquad
H(b)=e^{b^2/2}Q(b)=\int_0^\infty e^{-by}\phi(y)\,dy.
$$
Under the normalized tilt by $e^{-\lambda S}$ let $\chi$ be the characteristic function of $S$. Inverting on the odd lattice and summing the negative odd sites gives
$$
e^{mJ}e_x=\frac1{2\pi}\int_{-\pi/2}^{\pi/2}
\frac{\chi(a)}{\sinh(\lambda+ia)}\,da .
$$
All tilted bit probabilities stay in a compact subinterval of $(0,1)$, so $|\chi(a)|\le e^{-cm a^2}$ there by the product formula. Near zero,
$$
|\chi(a)-e^{-mv a^2/2}|
\le C e^{-cm a^2}m(t|a|^3+a^4).
$$
Indeed the mean vanishes, the third cumulant per bit is smooth and zero at $t=0$, and the fourth log derivatives are uniformly bounded near zero. Interpolating the two log exponents gives the displayed bound. Replacing $1/\sinh z$ by $1/z$ costs $O(\lambda/\sqrt m+1/m)$ by the removable difference $O(|z|)$. Replacing $\chi$ by the Gaussian costs $O(t/\sqrt m+1/m)$ using $|\lambda+ia|\ge |a|$, with exponentially small tails. Extending to the line gives $H$ by the Laplace representation of $1/(\lambda+ia)$. For $t\ge\delta$ the same characteristic function estimate in the inversion for the single tilted site $-1$ gives mass $2\phi(1/\sqrt{mv})/\sqrt{mv}+O(1/m)$, hence $e_x\gtrsim e^{-mJ}/\sqrt m$.

Since $H(b)\asymp(1+b)^{-1}$ and $|H'(b)|\lesssim(1+b)^{-2}$ for $b\ge0$ by the integral, $\lambda\sqrt{mv}=(x/\sqrt\nu)(1+O(t^2))$ gives
$$
\log(e_x/u(x))=m[t^2/(2\nu)-J(t)]+O((1+x^2)/m)
$$
for small enough $\delta$ and large $m$. Thus the quartic gain dominates the cell error for $x\ge A$ large. For $t\ge\delta$ the single-site lower bound already wins exponentially. This proves the comparisons.

Now $e_x\le1/2$ by monotonicity in the number of positive bits and reflection. For $F(a)=a^q+(1-a)^q$, convex and decreasing on $[0,1/2]$, the contribution $p_x F(e_x)$ for $x\ge A$ is at most
$$
e^{-c x^4/m}\int_{C_x} F(u(z))\phi(z)\,dz
$$
by Jensen. We compare positive halves, doubling by reflection. On the central cells the total absolute discrepancy is $O_A(q^2\theta^q/m)$ for some $\theta<1$ by the compact estimates and midpoint Taylor expansion of $F(u)\phi$ (both output probabilities are uniformly below $\theta$ for large $m$). Choose a fixed interval $[B,B+1]$ with $B>A+2$ and $\Phi(B/\sqrt\nu)>\theta$. For large $m$ it is covered by tail cells, giving a saving at least $c_B\Phi(B/\sqrt\nu)^q/m$. Uncovered Gaussian mass only helps. This proves strictness uniformly for large $m$. Each remaining width has both probabilities uniformly below one and loses for large $q$ by the same fixed-interval argument. Finally the compact estimates, reflection and tightness by unit variance give convergence to $G_q$ for fixed $q$, proving the assertion.

For the joint limit write half the stability as a Gaussian integral on the positive axis with integrand $(p_x/w_x)F(e_x)$ on $C_x$, zero outside the cells. Substitute $Z=\sqrt\nu(b+z/b)$, $b=Q^{-1}(1/q)\sim\sqrt{2\log q}$. Cancel the density factor $\sqrt\nu\,\phi(\sqrt\nu b)/b$ in numerator and denominator, leaving weight $e^{-\nu z-\nu z^2/(2b^2)}$. For fixed $z$ and finite $D$, $x=Z+O(h)$ and $q u(x)\to e^{-z}$ by Mills' ratio since $bh\to0$. Expanding $I$ and $J'$ above gives
$$
I(t)-t^2/2=t^4/12+O(t^6),\qquad
t^2/(2\nu)-J(t)=r^4(2+d)t^4/(12d^3)+O(t^6).
$$
Since $x^4/m\to4\nu^2 D$, the mass ratio tends to $e^{-\nu^2 D/3}$ and $q e_x\to e^{-z+(2+d)D/(3d)}$. For $D=\infty$ the mass ratio alone tends to zero wherever covered, by the tail bound. For domination, $p_x/w_x$ is uniformly bounded and $e_x\ge c u(Z)$ on every cell by the comparisons and Mills bounds ($xh\le1$), adjusting constants for finitely many small widths. Thus $F(e_x)\le2e^{-cq u(Z)}$, and for $-b^2\le z\le0$ Mills bounds give $q u(Z)\gtrsim e^{|z|/2}$. The same domination works for $F(u(Z))$. The limiting denominator integral is $\int_{\mathbb R}e^{-\nu z-e^{-z}}dz=\Gamma(\nu)$. Translating $z$ in the numerator gives the claimed factor $e^{-\nu^2D/3-\nu(2+d)D/(3d)}$.

**Proof of Claim 2.** Write $T=T_r$ on the $k$ bits. By Borell's two-set inequality replace all Gaussian sections by upper half-spaces in the same coordinate preserving each volume. Indeed, for each source bit string the integral of the noisy function over any Gaussian set of mass $a$ is then bounded above by the rearranged integral over the upper half-space of mass $a$, by summing the two-set bounds over noisy bit strings. Taking suprema after subtracting $ca$ gives the comparison for $(u-c)_+$, hence for convex $F$ by integrating against $F''$ and using equal means.

Write section thresholds as $\sqrt d\,h_y/b$, where $b=Q^{-1}(1/q)$, allowing infinite thresholds. Balance says $\mathbb E_y\Phi(\sqrt d\,h_y/b)=1/2$. With $s=Z/\sqrt\nu$ define
$$
P_q(h)=\mathbb E_{s,x}\big[T(\Phi(s-h/b))(x)\big]^q
$$
where the power is taken before expectation. The desired ratio is $R_q(h)=(P_q(h)+P_q(-h))/(2P_q(0))$.

On bounded $h$ we have convergence with four continuous derivatives
$$
P_q(h)/P_q(0)\longrightarrow L(h)=\mathbb E_x(Te^h)^{-\nu}.
$$
Indeed substitute $s=b+z/b$. After canceling the common density factor $\sqrt\nu\,\phi(\sqrt\nu b)/b$, the weight is $e^{-\nu z-\nu z^2/(2b^2)}$. Mills' ratio gives $qQ(b+(z-h_y)/b)\to e^{h_y-z}$ locally uniformly with four derivatives by direct differentiation. Thus the limiting integrand is $e^{-\nu z}\mathbb E_x\exp(-e^{-z}Te^h(x))$, integrating to $\Gamma(\nu)L(h)$.

Here are domination details. For $s\ge0$, put $a=TQ(s-h/b)(x)$. Each derivative of $a$ of orders one through four is bounded by $C(1+|z|)^4a$ by the Gaussian derivative formulas and Mills bounds. Consequently the differentiated powers through order four are bounded by $C(1+|z|)^{16}e^{-qa/2}$ for large $q$ (absorb powers of $qa$). For $-b^2\le z\le0$, $qa\ge c e^{|z|/2}$ by comparing $Q(s+C/b)$ with $Q(b)$ using Mills bounds. For $s<0$ the original integral and derivatives are $O(q^4(3/4)^{q-4})$ before normalization. These estimates justify the convergence. Moreover if $\max h_y\to+\infty$, $P_q(h)/P_q(0)\to0$ even with other entries arbitrary: $a\ge p Q(s-\max h_y/b)$ with $p=((1-r)/2)^k>0$. This gives the same domination for order zero (use $(1-p/2)^q$ on $s<0$), and pointwise vanishing by comparison with any fixed positive maximum. Balance forces both extremes to diverge in opposite directions if $\|h\|_\infty\to\infty$, since the largest absolute deviation of a section volume from $1/2$ requires an opposite deviation at least $2^{-k}$ as large.

For bounded balanced sequences every limit has mean zero. The reverse hypercontractive bound $L(h)\le e^{-\nu\mathbb Eh}$ is strict for nonconstant $h$. To see the strictness, for one bit with values $\pm a$ the log of $L$ is
$$
\log\cosh(\nu w)-(\nu/2)\log(1+d\sinh^2a),\qquad w=\operatorname{atanh}(r\tanh a).
$$
Its derivative for $a>0$ is $\nu[r\tanh(\nu w)-d\sinh a\cosh a]/(1+d\sinh^2a)$, negative and at most $-c a^3$ near zero since $w\le ra$. Constants factor out. Apply the one-bit inequality last in the noise operation, then Cauchy–Schwarz to the geometric mean of the two remaining inverse powers and induct on the sections. Strictness follows if either section is nonconstant or the two constant sections differ.

It remains to exclude arbitrarily small perturbations. At zero the Hessian of $R_q$ on a direction $f$ is a positive multiple of $\|Tf\|_2^2-r^2\|f\|_2^2$: differentiating gives coefficients proportional to $\mathbb E F''(\Phi(s))\phi(s)^2$ and $-\mathbb E F'(\Phi(s))s\phi(s)$, with the latter equal to $-1/(1+\nu)$ times the former by integration by parts. The multiple stays bounded away from zero by the derivative convergence (differentiate $L$). Write $h=c+f$ with $\mathbb Ef=0$. Balance gives $|c|=O(\|f\|_2^3/b^2)$ near zero by Taylor expansion and $|c|\le\|f\|_\infty$. Constants here may depend on $k$.

If nonzero balanced perturbations tending to zero had $R_q\ge1$ along $q\to\infty$, pass to a limit of $f/\|f\|_2$. Evenness removes all odd Taylor terms. The quadratic term forces the limit to be linear since $T$ acts by $r^j$ on Walsh level $j$. The quadratic term is always at most $O(\|f\|_2^6)$ on these perturbations. But the limiting fourth-order term on any unit linear direction is strictly negative by the one-bit derivative bound and factorization of $L$ over independent bits. Taylor's integral remainder and the four-derivative convergence now contradict $R_q\ge1$. Together with the unbounded and bounded nonzero limit cases this proves Claim 2.

For the equivalence, an unrestricted cube bound transfers to the rearranged thresholds by replacing the Gaussian coordinate by a normalized sum of fresh bits. The joint CLT for any fixed integer number of noisy copies gives convergence of all polynomial moments, hence of continuous $F$ by uniform approximation. Threshold ties have vanishing mass. Correct the resulting $o(1)$ balance error by changing that fraction of vertices, costing $o(1)$ by $L^1$ contraction and Lipschitz continuity. The converse ignores the Gaussian coordinate.

## Verification

First attempt. The problem is open with `lean_status: pending`, so there is no frozen statement to check. This is an unverified analytic argument. I rechecked the odd-lattice inversion factor, the endpoint $t=1$, and the zero Hessian on linear perturbations. No numerical evidence is used.

## Dead ends

The hybrid comparison does not give a common order threshold. The smallest transition probability decays exponentially in $k$, and the quartic deficit on the normalized equal-weight linear direction scales as $1/k$. Ordinary absolute CLT error also loses the sign of the majority gap at large widths. I found no counterexample or proof for unrestricted balanced functions.

## References

- No earlier filenames in this problem. Repository searches for NICD and symmetric stability found related background in `attempts/li-medard-conjecture/2026-12-06-gemini-4-neon-bregman-fourier-coupling.md`.
- Mossel and O'Donnell, https://arxiv.org/pdf/math/0406504 , introduction and §5. Claim 1 gives constant one in Open Problem 2 for fixed noise and sufficiently many players, leaving uniformity in noise open.
- Mossel, O'Donnell, Regev, Steif and Sudakov, https://arxiv.org/pdf/math/0410560 , Theorems 3.2 and 4.1. The latter gives the unrestricted exponent up to subpolynomial factors.
- Mossel and Neeman, https://arxiv.org/pdf/1210.4126 , Theorem 1.1 for Borell's comparison.
- Javanmard, Mirrokni and Woodruff, https://arxiv.org/pdf/2612.11578 , abstract and Fig. 1. The sharp integer ceiling nine does not settle the real threshold.
- Web searches included “NICD Open Problem 2 asymptotic constant”, “Conjecture O majority non-interactive correlation asymptotic large k 2026”, and “symmetric q stability beyond 9”. I did not locate either uniform-in-width strictness or the fixed-bit Gaussian extension in the sources checked. No priority claim.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
