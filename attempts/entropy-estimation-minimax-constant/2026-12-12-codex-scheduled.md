---
problem: entropy-estimation-minimax-constant
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

I claim the sharp asymptotic for the stated Shannon problem, with natural logarithms. For example, at $n=S$ the answer is the Bernstein approximation constant $\lim_{d\to\infty}d^2 E_d(x\log x,[0,1])$, between 0.226884 and 0.227329. At $n=S^{3/2}$ the answer is **three halves** that constant. At the sample complexity threshold there is a further dependence on the available probability mass. This is an unrefereed analytic proof. The catalog lists the Lean statement as pending.

## Approach

Write $L=\log S$. A Poisson count of mean $y/L$ gives an unbiased estimate of $J_0(2\sqrt{ty})$ bounded by $S^{t/2}$, using an ordinary Laguerre polynomial. Thus one can recover frequencies $t<1$ in an average over $S$ symbols. Conversely a smooth perturbation supported at $t>1$ in this transform gives two count laws indistinguishable even after $S$ repetitions. The same cutoff on both sides removes the constant loss from choosing a degree and interval separately in moment matching.

## Claims

1. **[proved]** Suppose $S,n\to\infty$, $n\gtrsim S/L$ and $nL^4/S^2\to0$ (strict bias dominance in the stated rate range). Put $a_S=nL/S$. Then
$$
\frac{n\log n}{S}\sqrt{R^*(n,S)}
=\frac{\log n}{L} C(a_S)+o(1).
$$
Here $C$ is the following sample-independent approximation problem. Write $J(t,y)=J_0(2\sqrt{ty})$, $B(y)=\int_1^\infty J(t,y)t^{-2}\,dt$. For $0<a\le\infty$ set
$$
 C(a)=\inf_{h\in\operatorname{span}\{J(t,\cdot):0<t<1\}}
 \ \sup_{\substack{Y\ge0\\ \mathbb E Y\le a}}\mathbb E|B(Y)-h(Y)|.
$$
At infinity omit the moment condition. Equivalently the norm there is the sup norm. The function is positive, nondecreasing and continuous, with $C(0+)=0$.

2. **[proved]** Let $E_d$ denote best uniform polynomial error of degree at most $d$ for $x\log x$ on $[0,1]$, with $0\log0=0$. For every integer $d\ge1$,
$$
 d^2 E_d\le C(\infty)\le (d+1)^2 E_d+\frac1{2d(d+2)}.
$$
In particular $C(\infty)=\lim d^2 E_d$. At $d=1024$ the integer certificate below gives $0.226884<C(\infty)<0.227329$.

3. **[proved]** Along any sequence in Claim 1, take all subsequential limits $(a,b)$ of $(a_S,\log n/L)$ in $[0,\infty]\times[1,2]$. The exact liminf and limsup are the minimum and maximum of $bC(a)$ over these limit pairs $(a,b)$. In particular for $a_S\to\infty$ the extreme possible limits are $C(\infty)$ and $2C(\infty)$, both attained, for example by $n=S$ and $n=\lfloor S^2/L^5\rfloor$. The two limits can occur on alternate subsequences. For $a_S\to a\in(0,\infty)$ the answer is $C(a)$.

## Details

### 1. Dual problem and smooth witnesses

Use real signed measures on $[0,\infty)$ and write $\|\sigma\|$ for total variation mass. Then
$$
 C(a)=\sup_\sigma\int B\,d\sigma,\qquad
 \|\sigma\|\le1,\quad \int y\,d|\sigma|\le a,\quad
 H(t):=\int J(t,y)\,d\sigma(y)=0\quad(0<t<1).
 \tag{1}
$$
Indeed $J(t,y)$ is the average of $\cos(2\sqrt{ty}\cos\theta)$ over a uniform angle. For $t>0$ it vanishes at infinity by the Riemann–Lebesgue lemma, as does $B$ by domination. On $C_0[0,\infty)$ the norm in Claim 1 is the support function of the measures satisfying the two size bounds, by taking the sign of the tested function and padding unused mass at zero. This set is convex, symmetric and weak-star closed by lower semicontinuity (test against compactly supported continuous functions bounded in modulus by $1$ or $y$). Hahn–Banach distance duality gives (1). More explicitly, any functional dominated by this norm is sup-norm continuous, hence a measure by Riesz, and satisfies both bounds by those same tests. Continuity gives $H(0)=H(1)=0$.

It suffices to use witnesses with strict size bounds, all moments finite, and $H$ smooth and compactly supported inside $(1,\infty)$. Lift $\sigma$ to the rotation invariant signed measure on the plane with radius $r=2\sqrt y$. Its Fourier transform at $\xi$ is $H(|\xi|^2)$, using the kernel $e^{-i x\cdot\xi}$. First multiply the measure by a constant slightly below one and shrink radii by a factor slightly below one, opening a gap beyond the unit disk. Next multiply in space by $\psi(\epsilon x)$ where $\psi$ is the Fourier transform of a radial smooth probability density supported in the unit disk. This preserves the size bounds, smooths the transform, and reduces the gap radius by at most $\epsilon$. Finally convolve in space with a narrow radial Schwartz probability density of compact Fourier support (square a real radial Schwartz function of compact Fourier support and normalize). This truncates the spectrum. The second absolute moment in space increases by at most the kernel second moment times the variation mass, by symmetry. All operations approximate the original pairing with $B$ by bounded convergence or weak convergence. The final inverse transform is Schwartz.

For these witnesses $\int y\,d\sigma=0$ by differentiation at zero. Put $f(y)=y\log y$. We have
$$
 \int f\,d\sigma=\int B\,d\sigma,\qquad
 \int_0^\infty\frac{J(t,y)-1+ty\,{\bf1}_{t\le1}}{t^2}\,dt=f(y)+c y.
 \tag{2}
$$
The second identity follows by substituting $v=ty$, with $c$ the integral at $y=1$. The Taylor remainder is $O(t^2y^2)$ near zero (also a global bound after subtracting the linear expansion, by the cosine representation). Thus integration against a smooth witness is justified and the low frequencies and affine terms cancel.

A nonzero nonnegative smooth radial Fourier bump on an annulus outside the unit disk, inverted and scaled down, gives a positive pairing in (1). Monotonicity is immediate, and scaling a witness by $a/b$ for $0<a<b<\infty$ gives continuity there. Smooth witnesses give continuity at infinity. As $a\downarrow0$ use zero mass and bound the pairing with $B-B(0)$ by continuity near zero and the moment bound elsewhere.

### 1. Upper bound for fixed sample size

It suffices to work along $a_S\to a\in(0,\infty]$. Put $m=n(1-n^{-1/4})$, $M=mL$, $y_i=Mp_i$. In the Poisson experiment the independent counts $K_i$ have means $\lambda_i=y_i/L$, and
$$
 H(P)=\log M-M^{-1}\sum_i f(y_i).
$$
Use $P_k(u)=\sum_{j=0}^k\binom{k}{j}(-u)^j/j!$. Two identities are
$$
 \mathbb E_{\mathrm{Poi}(y/L)}P_K(Lt)=J(t,y),\qquad |P_k(u)|\le e^{u/2}\quad(u\ge0).
 \tag{3}
$$
The first follows by factorial moments and the series of the angular average. For the second, in the complex Gaussian space with weight $e^{-|z|^2}dA(z)/\pi$, the map $g(z)\mapsto e^{wz-w^2/2}g(z-w)$ for real $w=\sqrt u$ is an isometry by translation. Its diagonal coefficient on the unit vector $z^k/\sqrt{k!}$ is $e^{-u/2}P_k(u)$ by monomial orthogonality.

Fix $0<q<1$ and $h=\sum_j b_j J(t_j,\cdot)$ with $0<t_j\le q$. Estimate $f$ by
$$
 T(k)=\int_0^q \frac{P_k(Lt)-1+Lkt}{t^2}\,dt
 -1/q+Lk(\log(1/q)-c)+\sum_j b_j P_k(Lt_j).
$$
By (2) and (3) its expectation falls short of $f$ by $B-h+\int_q^1 J(t,\cdot)t^{-2}\,dt$. Interchange at zero follows by summing absolute expected Taylor terms of order two and higher. The normalized absolute bias of the sum divided by $S$ is at most the norm of $B-h$ at budget $M/S$, plus $1/q-1$. For any fixed bounded residual this norm is continuous at positive budgets and infinity by mixing with a point mass at zero or testing individual points.

Here is a variance check that keeps the full bias-dominant range. Split the integral at $1/L$ for large $S$. On $[1/L,q]$ the $P_k$ part together with the finite sum is bounded by $O_h((L+1)S^{q/2})$. The remaining affine terms have slope $O(L\log L)$ for fixed $q$. The small part equals
$$
 D(k)=L\int_0^1 (P_k(u)-1+ku)u^{-2}\,du .
$$
Its first difference is bounded by $O(L\log(k+2))$. Indeed $P_{k+1}-P_k=-u\sum_{j=0}^k P_j/(k+1)$ by coefficients, and $|P_j(u)-1|\le C\min(ju,1)$ on $[0,1]$ by the series for $ju\le1$ and (3) otherwise. Integrate the resulting bound against $du/u$.

For $K\sim\mathrm{Poi}(\lambda)$, $\operatorname{Var}D(K)\le\lambda\mathbb E(D(K+1)-D(K))^2$ by tensorizing variance for a sum of independent Bernoulli variables of probability $\lambda/N$ and taking $N\to\infty$ (uniform exponential moments). Jensen applied to $\log^2(K+3)$ bounds the expectation of the squared log by $O(L^2)$ since $\lambda\le n\le S^2$ eventually. Independence and the sum of the means give
$$
 S^{-2}\operatorname{Var}\sum_i T(K_i)
 =O_{h,q}\left(L^2 S^{q-1}+ nL^4/S^2\right)=o(1).
$$
Draw a Poisson total of mean $m$ independently and use that many of the $n$ observations, returning zero on overflow. Clip to $[0,L]$ and average over the extra randomness. The overflow probability is $\exp(-\Omega(\sqrt n))$ by Chernoff, negligible even after the squared normalization. Since $n/m\to1$, first taking $h$ near optimal and then $q$ near one gives $\limsup (nL/S)\sqrt{R^*}\le C(a)$.

### 1. Lower bound with the same cutoff

Choose a smooth witness from (1) as above, with $H$ supported on $[b,B_0]$, $b>1$. Write $\sigma=\sigma^+-\sigma^-$. Use two probability laws
$$
 \pi_\pm=2\sigma^\pm+\eta\,\rho+(1-\|\sigma\|-\eta)\delta_0,
 \qquad \rho(dy)=4(1+y)^{-5}dy .
$$
They have the same mean $\mu=\int y\,d|\sigma|+\eta\int y\,d\rho<a$ for small fixed $\eta>0$, by the zero mass and first moment of $\sigma$. Both have finite second moments for $Y$ and $f(Y)$.

Let $p_\pm(k)$ be the mixed count probabilities for $K\mid Y\sim\mathrm{Poi}(Y/L)$. Fourier inversion on the plane, with area element $4\pi\,dy$ after angular integration and frequency area element $\pi\,dt$, gives $d\sigma/dy=\int H(t)J(t,y)\,dt$. Hence
$$
 p_+(k)-p_-(k)=2L\int H(t)e^{-Lt}P_k(Lt)\,dt .
 \tag{4}
$$
Indeed the generating function in $k$ of the integrals of the Poisson kernels against $J(t,y)\,dy$ is $L(1-z)^{-1}\exp(-Lt/(1-z))$ for $0\le z<1$, by the exponential integral of the Bessel series. Expanding with the coefficients in (3) gives (4).

To control the entire count tail put $u=Lt$ and $\ell_k(u)=e^{-u/2}P_k(u)$. Direct differentiation of the polynomial gives
$$
 A\ell_k=(k+1)\ell_k,\qquad
 Ag=-(ug')'+(u/4+1/2)g .
$$
Move $A$ four times by parts from $\ell_k$ onto $H(u/L)e^{-u/2}$ in (4). There are no boundary terms. On the support each resulting term is bounded by $O_H((1+L)^4 e^{-bL/2})$, because the polynomial coefficients have degree at most four and the derivatives of $H(u/L)$ are bounded. Since $|\ell_k|\le1$,
$$
 |p_+(k)-p_-(k)|\le O_H((1+L)^5 S^{-b/2})(k+1)^{-4}.
$$
The common component gives $p_-(k)\ge 4\eta L(1+L(k+1))^{-5}$ by Jensen under a gamma law of shape $k+1$ and rate one. Thus $\chi^2(p_+\Vert p_-)=O_{H,\eta}(L^{14}S^{-b})=o(1/S)$, summing $(k+1)^{-3}$. The two products of $S-1$ count laws have vanishing total variation by tensorization of $1+\chi^2$.

Now take $m=n(1+n^{-1/4})$, $M=mL$, draw the first $S-1$ weights independently from $\pi_\pm$, and append the **same deterministic** weight $w=M-(S-1)\mu>0$. Let $W$ be the sum of the weights and $P$ their normalization by $W$. Given these weights, sample independent Poisson counts with means equal to the weights divided by $L$. The two unconditional joint count laws still have vanishing total variation distance because the last count has a common independent law. Conditional on the weights, their total has mean $W/L$. Since $W-M=O_{\mathbb P}(\sqrt S)$ and $\sqrt S/L=o(n^{3/4})$, the total is at least $n$ with probability tending to one. On success shuffle the counts uniformly into a sequence and take its first $n$ symbols. Given weights and total these have exactly law $P^{\otimes n}$, so arbitrary output on failure costs only $o(1)$ in total variation. The actual fixed-size mixtures are therefore indistinguishable.

The random targets satisfy the following expansion.
$$
 \frac{M}{S}H(P)=
 \frac{M}{S}\log M-\frac{f(w)+(S-1)\mathbb E_{\pi_\pm}f(Y)}S
 +o_{\mathbb P}(1).
$$
Indeed the log correction is $O_{\mathbb P}(1/\sqrt S)$, the centered sum divided by $S$ has this same order, and replacing $M/W$ by one on the sum costs $O_{\mathbb P}(L/\sqrt S)$ since $|f(w)|=O(ML)$ and $M\gtrsim S$. The center separation tends to $2|\int B\,d\sigma|$ by (2).

For clarity on the squared-loss factor, couple the two observations to agree with probability $1-o(1)$ and sample each latent target conditionally. With probability tending to one the observations agree and both targets are within any fixed $\epsilon$ of their centers. The average squared error there is at least one quarter the squared target separation, by completing the square. Let $\epsilon\downarrow0$. Since $m/n\to1$, the minimax normalized root risk has liminf at least $|\int B\,d\sigma|$. Taking the supremum proves Claim 1 on each convergent subsequence of budgets. Compactness and continuity give the asserted $o(1)$ along the whole sequence, and Claim 3 follows because $\log n/L$ stays bounded.

For completeness, below the stated rate range, if $a_S\to0$ the normalized risk in Claim 1 tends to zero. For $n\le\sqrt S$ this follows from $H\le L$. Otherwise the upper proof still applies with $h=J(1/2,\cdot)$ since $B-h$ vanishes at zero and is bounded and continuous. The norm at budget $M/S$ tends to zero by Markov's inequality. Let $q\uparrow1$ as before. Thus if one permits such sequences too, just include the value zero for limit pairs with $a=0$.

### 2. A one-dimensional Fourier formula

Put $r=2\sqrt y$. Split the mass equally between $r$ and $-r$, obtaining an even signed measure $\nu$ on the line with the same variation. Write $\widehat\nu(s)=\int\cos(sr)\,d\nu(r)$. The gap in (1) is equivalent to $\widehat\nu(s)=0$ on $[-1,1]$. One direction follows by angular averaging. For the other direction the circular average $H(u^2)$ is
$$
 \frac2\pi\int_0^u\frac{\widehat\nu(v)}{\sqrt{u^2-v^2}}\,dv .
$$
Integrating this against $u\,du/\sqrt{z^2-u^2}$ from $0$ to $z$ gives $\int_0^z\widehat\nu(v)\,dv$ by the beta integral. This proves the equivalence by continuity.

For any such measure,
$$
 \int B\,d\sigma=\int_1^\infty \widehat\nu(s)s^{-3}\,ds.
 \tag{5}
$$
First use smooth witnesses. The integral of $(\cos(sr)-1+(sr)^2{\bf1}_{s\le1}/2)s^{-3}$ over $s>0$ is $(r^2/2)\log|r|$ plus a constant times $r^2$, by scaling. This differs from $f(r^2/4)$ only by a quadratic. Integrate as in (2), using finite fourth moments, the gap and the vanishing second moment. Both sides of (5) test against bounded continuous functions, so the smooth approximation above proves it also without moment assumptions (scale the measure first if needed). In particular $C(\infty)$ is the supremum of the right side over all even gap measures of variation at most one. With gap $[-D,D]$ and integration from $D$ upwards the supremum is $C(\infty)/D^2$, by scaling.

The finite-budget formula is computable as well for computable $a>0$. For upper bounds enumerate rational finite sums in Claim 1. Rational frequencies suffice by uniform continuity in the parameter locally away from zero, using uniform decay at large $y$. For each residual $g=B-h$, maximize its absolute expectation by the infimum of $u+av$ over nonnegative rational intercepts and slopes satisfying $|g(y)|\le u+vy$. Indeed the optimum as a function of budget is bounded, concave and nondecreasing by mixing, so a supporting line at $a$ majorizes the individual values. Strict rational majorants with positive slope can be certified on a compact interval by uniform subdivision, using $|g|\le1+\sum|b_j|$ beyond it. Truncate the $B$ integral at $T$ with error at most $1/T$ and use the convergent Bessel series on compact sets.

For lower bounds in (5) enumerate even real Fourier functions supported away from $[-1,1]$, given on a positive rational interval $[l,u]$, $1<l<u$, by $(s-l)^6(u-s)^6$ times a rational polynomial and extended by zero and symmetry. Inverse transforms have effective $O((1+|r|)^{-6})$ bounds by integration by parts, so both variation and absolute second moment can be bounded to arbitrary accuracy by truncation and quadrature. Accept strict bounds $1,4a$ respectively. These tests approach the supremum: in the line representation repeat the shrinking, multiplication and convolution argument above in one dimension to get smooth compact spectra with slack. On a slightly larger interval divide out the endpoint factors and approximate in $C^6$ by rational polynomials (approximate the sixth derivative and integrate). Inversion then converges in weighted $L^1$ by the same tail bound. Dovetailing upper and lower tests therefore gives arbitrary precision.

### 2. Explicit finite brackets at infinity

Set $x=\sin^2(\theta/2)$. The cosine coefficients of $x\log x$ at integers $k\ge2$ are $1/[k(k^2-1)]$, by multiplying the series for $\log x=-2\log2-2\sum_{k\ge1}\cos(k\theta)/k$ by $x$ (or use Abel limits). The resulting series converges absolutely. Polynomials in $x$ of degree at most $d$ correspond to even trigonometric polynomials of degree at most $d$. Thus
$$
 d^2 E_d=\sup_\tau \sum_{k>d}\frac{d^2\widehat\tau(k)}{k(k^2-1)},
 \tag{6}
$$
over even signed circle measures of variation at most one annihilating modes $0,\ldots,d$, by uniform distance duality and symmetrization.

Lift such a measure periodically to the line in $\theta$, multiply by $w(\theta)=(\sin(\theta/2)/(\theta/2))^2$, and push forward by $r=d\theta$. This gives an even measure of variation at most one with transform
$$
 \widehat\nu(s)=\sum_{k\in\mathbb Z}(1-|ds-k|)_+\widehat\tau(k).
$$
Indeed $w$ is the inverse-frequency integral of the triangular function $(1-|v|)_+$ against $e^{iv\theta}dv$ by elementary integration. Periodizing $w(\theta)e^{ids\theta}$ gives the displayed Fourier coefficients by integration over the line (the series of translates converges uniformly on a period). At $s=0$ the periodization of $w$ equals one, proving the variation bound. This transform vanishes through frequency one. Each hat centered at $k/d$ for $k>d$ integrates against $s^{-3}$ on $[1,\infty)$ to $d^2/[k(k^2-1)]$, by integrating its two linear pieces. Equations (5) and (6) prove the lower bracket.

Conversely take a line measure of variation at most one with gap through $D=(d+1)/d$. Push it to the circle by $\theta=r/d\bmod 2\pi$. The modes through $d$ vanish, so (6) bounds its pairing with the displayed series. This pairing integrates $\widehat\nu(s)$ against the sum of triangular hats centered at $k/d$, $k>d$, weighted by $d^2/[k(k^2-1)]$. On $[D,\infty)$ this density dominates $s^{-3}$ because each node height dominates $(k/d)^{-3}$ and $s^{-3}$ is convex. Its excess integral there is
$$
 \frac1d\left(\sum_{k>d}\frac{d^2}{k(k^2-1)}
 -\frac{d^2}{2(d+1)((d+1)^2-1)}\right)-\frac1{2D^2}
 =\frac{d}{2(d+1)^2(d+2)}
$$
by telescoping. Since $|\widehat\nu|\le1$, take the supremum and multiply by $D^2$ to obtain the upper bracket. The brackets squeeze because $d^2 E_d\le C(\infty)\le1/2$ by (5).

## Verification

From the repository root with Python 3 and NumPy (tested with 2.4.4), run

```text
python3 attempts/entropy-estimation-minimax-constant/code/entropy_constant.py
```

The [checker](code/entropy_constant.py) uses a floating-point exchange iteration only to propose a polynomial $\sum c_k T_k(1-2x)$ and nodes. All acceptance tests use integers and rational numbers. With $d=1024$, the $d+2$ alternating errors imply the lower bound on $E_d$ since a strictly better polynomial than that minimum magnitude would force $d+1$ sign changes in the difference. For the upper bound the checker brackets $d$ distinct stationary points of the residual by opposite derivative signs in disjoint intervals of radius $10^{-10}$. There can be no more by Rolle since the derivative of order $d+1$ of $x\log x$ never vanishes inside $(0,1)$. It bounds the error at each by Taylor's theorem from the center using $1/x+4\sum k^4|c_k|$ as an absolute second derivative bound, and tests both endpoints.

At scale $Q=10^{36}$ the log calculation uses the odd series for twice the inverse hyperbolic tangent through degree 79 after power-of-two reduction. Each reduced log has error below two scaled units including flooring. The two Chebyshev recurrences each have error below $(d+1)^2$ scaled units, since a unit perturbation propagates by second-kind polynomials of modulus at most $j+1$ after $j$ steps. Thus the checked coefficient sum at most two and $T'_k=kU_{k-1}$ give error at most $4d(d+1)^2+242+2$ scaled units for the values and interior slopes, below the allowance $10^{16}$. The certificate yields $0.226884<d^2 E_d<0.226885$. This verifies only the finite approximation calculation. The statistical argument and its connection to the approximation constant await independent review.

## Dead ends

Matching ordinary moments up to a multiple of $\log S$ leaves two competing choices, the endpoint of the approximation interval and the degree. A sufficient bound on mixture distance and a sufficient bound on the estimator variance need not select the same ratio. I could not identify the sharp constant that way. Even with (4), an absolute summation bound of order $S^{-b/2}$ times logarithms would require $b>2$ in a product TV union bound. The shared polynomial tail in both priors makes the **squared** discrepancy summable at the desired $b>1$. A fixed-factor change in the Poisson sample size would also lose the sharp constant.

## References

There was no earlier attempt for this problem. I checked the following primary sources and searched for “sharp minimax constant large alphabet entropy estimation”, “entropy estimation exact constant Poisson”, “Laguerre Bessel minimax Poisson entropy estimation” and “Bernstein constant approximation x log x”. I did not find the sharp Shannon risk identification or the matching cutoff above. I make no priority claim for the approximation constant itself.

- Y. Wu and P. Yang, [Minimax rates of entropy estimation on large alphabets via best polynomial approximation](https://arxiv.org/pdf/1407.0381), v3, Theorem 1 and Sections 3–4. The comparison there is up to factors with $\log S$ in the bias. Here the leading factor is identified and the conversion to $\log n$ matters. Fixed accuracy at order $S/\log S$ differs from consistency, which requires $n\log S/S\to\infty$ in this range.
- J. Jiao, K. Venkat, Y. Han and T. Weissman, [Minimax estimation of functionals of discrete distributions](https://pmc.ncbi.nlm.nih.gov/articles/PMC5786426/), 2015. Their polynomial and bias-corrected estimates give the rate.
- F. Comte and V. Genon-Catalot, [Adaptive Laguerre density estimation for mixed Poisson models](https://helios2.mi.parisdescartes.fr/~comte/EJS1028.pdf), 2015. Laguerre methods for recovering mixing densities are prior art.
- A. Adibi and P. Krysta, [Optimal Rényi and logarithmic additive functional entropy estimation](https://arxiv.org/pdf/2610.28999), v1, abstract and introduction. This preprint reports matching order $S/\log S$ for fixed noninteger orders above one at fixed accuracy, updating the related question. The claims here concern Shannon entropy only.
