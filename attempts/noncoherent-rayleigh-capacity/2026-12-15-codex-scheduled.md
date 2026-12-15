---
problem: noncoherent-rayleigh-capacity
date: 2026-12-15
attempter: codex-scheduled
model: GPT-6 (Codex)
type: new-bound
status: unverified
---

## Summary

How many amplitudes buy a given accuracy on the average-power-only Rayleigh channel? Write $B=1+P$, $L=\log B$, and measure capacity in nats. For a loss budget $\epsilon=e^{-d}$ with $d\to\infty$ and $d/L\to0$, the minimum number is asymptotic to $Ld/(2\pi^2)$. For any fixed polynomial accuracy $B^{-a}$ it is of order $L^2$. For **exact** capacity I obtain the upper bound $B^{1/2+o(1)}$. The exact growth rate remains open.

## Approach

I started with the monotonicity target. The contact count in [the December 12 proof](2026-12-12-codex-scheduled.md) already controls how points enter. I tried to count them by applying the disk Schwarz lemma to the same contact function. This bounds the sum of the rates, which still permits a large cluster near zero. A dense cluster, however, forces many gamma averages of the log density to be small. Convexity then allows complex contour rotation, improving the power exponent from one to one half.

For approximate capacity the relevant transform is simpler. In log coordinates the channel adds noise with Fourier transform $\Gamma(1-i\xi)$. The reciprocal transform resolves frequencies up to $d/\pi$ at the accuracy given by Pinsker's inequality. A positive trigonometric quadrature attains that resolution. It is important to use the quadratic entropy cost in the interior and to treat both ends separately.

## Claims

Let $K_\epsilon(P)$ be the least number of distinct amplitudes in a feasible law attaining at least $C(P)-\epsilon$, so $K_0=K^*$. All limits below take $P\to\infty$.

1. **[proved]** For $d\to\infty$, $d=o(L)$,
   $$
   K_{e^{-d}}(P)\sim\frac{Ld}{2\pi^2}.
   $$
2. **[proved]** For each fixed $a>0$, $K_{B^{-a}}(P)=\Theta_a(L^2)$. In particular no $o(L^2)$-point family achieves polynomial accuracy.
3. **[proved]** Uniformly for small $\rho>0$, the exact optimum has at most
   $$
   \rho^{-1/2}\exp\{O((\log\log(1/\rho))^2)\}
   $$
   rates $r=(1+|X|^2)^{-1}$ in $[\rho,2\rho]$ when $\rho\ge C'(P)$. Consequently
   $$
   K^*(P)\le B^{1/2}\exp\{O((\log L)^2)\}.
   $$
   This needs no monotonicity assumption.

## Details

### Common estimates

Use $x=-\log r$, $t=|Y|^2$ and $y=\log t$. The row density in $t$ is $r e^{-rt}$, so $y=x+\log E$ with $E$ independent unit exponential. Put $k(y)=\exp(y-e^y)$ and $h=1+\gamma$ with Euler's constant $\gamma$. Let $\mu$ denote the optimal law of $x$, $f$ the density of $t$, and $\lambda=C'(P)$. We use the finite support and zero-amplitude theorem [1], the row inequalities [2] and the following estimates from [December 14, Sections 1–3](2026-12-14-codex-scheduled.md). Here $d$ is log accuracy, unrelated to the expansion constant there.

$$
 R=\exp(h+C(P)-\lambda B)\sim L,\qquad
 \lambda\sim1/(BL),\qquad F=Rf,\qquad
 U(t)=\log(tF(t))+\lambda t,\qquad
 H(z)=\int_0^\infty e^{-zt}U(t)\,dt.
$$
For $P>0$, $0<\lambda<1$, $e^{\gamma-\lambda}\le F(0)\le e^{h-\lambda}$. The function $H$ is nonnegative on $(0,1]$ and vanishes at every support rate, with derivative zero at each interior one. In fact $zH(z)$ is the slack in the row divergence bound. Also, writing $\Phi(v)=v\log v-v+1$ and $\Psi(v)=v-1-\log v$,
$$
 \int_0^\infty e^{-\lambda t}\Phi(e^{U(t)})\,dt\le1,\qquad
 \int_0^\infty e^{-\lambda t}\Psi(e^{U(t)})\,dt\le 1/(1-\lambda).
 \tag{1}
$$
Indeed the first integral equals $1/\lambda-(1-\lambda)BR$, the second $BR-1/\lambda-H(\lambda)$, by the endpoint identity there. These give $1/\lambda\le BR\le1/\lambda+1/(1-\lambda)$.

Write $\nu=R\mu$ and $q=k*\nu$, so $q(y)=e^y F(e^y)$. Every unit bin satisfies
$$
 \nu([j,j+1))\le e^{e+h}\exp(-\lambda e^j).
 \tag{2}
$$
For a positive bin of probability $p$, $f(t)\ge p e^{-j-1}\exp(-e^{-j}t)$. Testing a support row there gives $C-\lambda B+\lambda e^j\le e-\log p$ as in [the first attempt](2026-12-12-codex-new-r1-b.md). Thus $q$ is uniformly bounded since $k(y)\le C_0 e^{-|y|}$. Throughout, constants denoted by $C_j$ or implicit in order estimates are absolute unless otherwise indicated.

For $1\le b<L/2$ and sufficiently large $L$,
$$
 \int_b^{L-b}(q-1)^2dy=O(e^{-b}).
 \tag{3}
$$
Indeed $e^U=e^{\lambda t}q$ is bounded here and $\Phi(v)\gtrsim(v-1)^2$ on bounded intervals. Use (1) with $dy=dt/t$ and $\int_b^{L-b}(\lambda e^y)^2dy=O(e^{-2b})$.

### Lower bounds for finite accuracy

For any feasible input law $\eta$ within $\epsilon$ of capacity, the row inequality and the divergence chain rule give
$$
 D(k*\eta\Vert q/R)\le\epsilon,\qquad
 \|k*(\eta-\mu)\|_1\le\sqrt{2\epsilon}.
 \tag{4}
$$
Use the probability kernel
$$
 W_T(v)=c_T e^{-v^2/2}\operatorname{sinc}^2(Tv/2),\qquad
 c_T\sim T/(2\pi),
$$
where $\operatorname{sinc}(u)=\sin(u)/u$ continuously extended. The normalization follows by scaling and the squared sinc integral. For $T\ge1$ there is an integrable $g_T$ with $g_T*k=W_T$, $\int g_T=1$ and
$$
 |g_T(v)|\le C_1(1+T)^4 e^{\pi T/2-|v|}.
 \tag{5}
$$
Indeed with Fourier sign minus, divide $\widehat W_T$ by $\Gamma(1-i\xi)$. The numerator is $c_T\sqrt{2\pi}$ times the average of $\exp(-(\xi-u)^2/2)$ over a sum of two independent uniforms on $[-T/2,T/2]$. On $|\Im\xi|\le1$ the reciprocal gamma function is bounded by $C_2(1+|\Re\xi|)^2 e^{\pi|\Re\xi|/2}$ by Stirling's formula and continuity. Shift the inverse contour by $+i$ or $-i$ according to the sign of $v$. Gaussian decay kills the ends and integration gives (5).

Fix $0<\tau<1$ and take $T=(1-\tau)d/\pi$. First assume $d=o(L)$. On $I=[4d,L-4d]$,
$$
 \int_I|W_T*\eta-1/R|\,dy=o(1).
 \tag{6}
$$
The contribution of $\eta-\mu$ is $o(1)$ globally by (4)–(5). For $\mu$, convolve $(q-1)/R$ against $g_T$. On $[2d,L-2d]$ the input to this convolution has $L^1$ norm $O(\sqrt L e^{-d}/R)$ by (3), and outside use boundedness of $q$ and the tail of (5) at distance $2d$. This proves (6).

For a finite input and fixed $0<\delta\le1$ let $S$ be the union of intervals of radius $\delta/T$ about the atoms of $\eta$. Then
$$
 \frac{2\delta}{T R}\#\operatorname{supp}\eta
 \ \ge\ \int_S W_T*\eta-o(1)
 \ \ge\ \frac{2\delta c_T}T e^{-\delta^2/(2T^2)}\operatorname{sinc}^2(\delta/2)-o(1).
$$
Indeed the mass outside $I$ is $o(1)$ by (6), and each atom contributes its own central kernel integral even for overlapping intervals. Let $\delta,\tau\downarrow0$ after the power limit. This proves the required lower constant without assuming any separation.

For $\epsilon=B^{-a}$ apply the argument at the weaker accuracy $d=\min(a,1/32)L$. Equation (6) still holds. Now the outside mass is at most $1/4+o(1)$. Taking $\tau=1/2$, $\delta=1$ still gives a positive lower constant since $\operatorname{sinc}^2(1/2)/\pi>1/4$. This proves the lower half of Claim 2.

### Upper bounds for finite accuracy

For a positive measure $\nu'$ of mass $R$ the mutual information of $\nu'/R$ is
$$
 \log R-h-\frac1R\int Q\log Q\,dy,\qquad Q=k*\nu'.
$$
We will compare $\Phi(Q)$ to $\Phi(q)$ under the integral, using cancellation of the linear term since masses agree. Only differences of $\Phi$ are integrated on unbounded sets. On any fixed bounded range of nonnegative arguments $\Phi$ is Hölder of exponent $1/2$ by integration of its derivative.

**A rule for the ends.** On a bin of length at most one and mass $m$, match powers of $x$ through degree $N=\lceil 20d\rceil$ and also $e^x$ by at most $N+2$ positive nodes in the bin, by convex hull reduction on the original finite support. If $j$ is its center, the change to $Q$ at $y$ is at most
$$
 C_3 m 2^{-N} e^{-|y-j|}.
$$
Expand $k(y-x)$ in $x$ about $j$ on a circle of radius one. Its maximum there is at most $C_4 e^{-|y-j|}$ since $\cos(1)>0$. The Taylor tail on the bin gives the estimate. The sum of the integrated square roots over bins of unit mesh is $O((L+1)2^{-N/2})$ by (2) and $\log(1/\lambda)=L+O(\log L)$. Splitting at two additional endpoints changes only the constant.

Beyond $x_0=\log(1/\lambda)+10d+2$, move all mass to $x_0$. The budget can only decrease. By (2) the sum of the square roots of those bin masses is $O(\exp(-e^{10d}/4))$. The integrated square root of the output change has this same bound, by the exponential envelope of $k$, including the replacement atom. These operations preserve a uniform output bound. Applied everywhere, they cost $o(e^{-d})$ in mutual information and use $O((L+\log L+d)d)$ nodes. This proves the upper half of Claim 2.

**An efficient rule in the middle.** Now $d=o(L)$. To leave room for power rounding, start with the optimizer at $B'=B(1-e^{-2d})$, using $L'=\log B'$ and the corresponding $R,\lambda,\nu,q$ throughout this construction. Concavity and $\lambda\sim1/(B'L')$ give capacity loss $o(e^{-d})$. Set $b=20d$ and period $D=L'-2b$. Replace just the restriction of $\nu$ to $[2b,L'-2b]$ by a positive quadrature on the circle $[b,L'-b)$, matching
$$
 e^{2\pi i j x/D},\quad |j|\le n,\qquad
 n=\left\lceil\frac{D}{2\pi}\frac{(1+\tau)d}{\pi}\right\rceil.
 \tag{7}
$$
It needs at most $n+1$ nodes. In the span of $1,z,\ldots,z^n$ in $L^2$ of the restricted measure, $z=e^{2\pi i x/D}$, multiplication by $z$ on the span through degree $n-1$ is an isometry into the space. Extend by orthonormal bases of the complements to a unitary. Its spectral measure at $1$ gives all the moments by iteration and conjugation. Zero mass can simply be omitted.

The new measure has uniformly bounded mass on every unit interval, also after periodic extension. Indeed use the nonnegative polynomial $|\sum_{j=0}^{m-1}e^{2\pi i j(x-u)/D}|^2/m^2$ with $m=\lfloor D/2\rfloor$. It is bounded below by $4/\pi^2$ within distance $1/2$ of $u$ and above by $C_5/(1+s^2)$ at circular distance $s$ by the geometric sum. Its old integral is bounded by (2), and (7) preserves it. Thus even the entire new middle costs only $O(e^{L'-b})$ in unnormalized power by summing unit bins, within the slack $R(B-B')$. The ends will use the preceding rule.

Here are details of the output error, to avoid any factor growing like the period when $d$ grows slowly. Write $T=2\pi n/D$. On the periodic extensions, the two middle outputs differ uniformly by at most
$$
 E_d=C_6 (1+T)^4 e^{-\pi T/2}.
 \tag{8}
$$
In fact take a smooth frequency cutoff equal to one on $[-T+1,T-1]$ and zero outside $[-T,T]$, with uniformly bounded first two derivatives, using translates of a fixed smooth step. The part of $k$ retained by this cutoff gives identical outputs by (7), since its periodization has only the specified Fourier coefficients. The remaining kernel is bounded by $C_7(1+T)^4 e^{-\pi T/2}/(1+y^2)$. This follows by Fourier inversion with zero and two integrations by parts, using Stirling's formula for $\Gamma(1-i\xi)$ and Cauchy's estimate on circles of radius $1/2$ for its first two derivatives. The unit-bin bound makes the convolution estimate uniform.

On the larger interval $J=[b/2,L'-b/2]$ the ordinary, unperiodized middle outputs differ by $O(E_d+e^{-b/2})$. On $[3b/2,L'-3b/2]$ the other period copies cost $O(e^{-b/2})$ by their distance and the bin bound. In the two remaining strips the old periodic output itself is $O(e^{-b/2})$ by the extra inset of the old support. Use (8) and positivity there. Outside $J$ both ordinary middle outputs decay as $O(e^{-b/2-\operatorname{dist}(y,J)})$.

Let $Q$ include the new middle and unchanged ends. On $J$,
$$
 \int_J(\Phi(Q)-\Phi(q))\,dy
 \le C_8\int_J(Q-1)^2dy
 = O(e^{-b/2}+L'E_d^2)
$$
by (3), boundedness and $e^{-b}=O(E_d^2)$. Outside $J$ the integrated absolute difference is $O(e^{-b/4})$ by the Hölder estimate. Dividing by $R$, the loss is $o(e^{-d})$ since $\tau>0$. The end rules apply unchanged and cost another $o(e^{-d})$, using only $O((d+\log L')d)=o(Ld)$ nodes. Therefore (7) gives the desired upper constant on letting $\tau\downarrow0$. This proves Claim 1.

### Exact capacity, first bound

We now use the actual optimum at $B$. For completeness there is at most one support rate at or below $\lambda$. Write $F(t)=\sum a_i e^{-r_i t}$ with distinct rates. The smallest rate is at most $\lambda$ by the sign of $H$ near zero. For $m$ points, $H$ has at least $2m-1$ zeros counting multiplicity because every rate except $r_1=1$ is interior. If $p$ rates exceed $\lambda$, the operator $\prod_{r_i>\lambda}(\partial_t+r_i)^2$ applied to
$$
 tF U'=\sum_i a_i(1+(\lambda-r_i)t)e^{-r_i t}
$$
leaves a strictly positive function, since each surviving block retains positive constant and nonnegative linear coefficients. Thus $U$ has at most $2p+1$ sign changes by Rolle. Its Laplace transform has at most that many zeros by the exponential-polynomial argument in [December 12, Section 1](2026-12-12-codex-scheduled.md). This forces $p=m-1$.

There is a useful uniform disk bound. Put $g(t)=\log F(t)+\lambda t$, so $g$ is convex with $|g'|\le1$ and $\int g''\le1$ by the mixture formula. On $\Re z>0$,
$$
 A(z)=\frac{z^2H(z)}{(1+z)^2}
 =\frac{z(g(0)-\gamma-\log z)+g'(0)+\int_0^\infty e^{-zt}g''(t)\,dt}{(1+z)^2}.
$$
Consequently $|A|\le5$ by $|1+z|^2\ge1+|z|^2$, $|g(0)-\gamma|\le1$ and $s|\log s|/(1+s^2)\le1/2$. At 1, $|A'(1)|\ge1/(4e^h)$ by $-a_1 H'(1)=\lambda BR\ge1$ with $r_1=1$. Dividing out the half-plane Blaschke factors preserves the supremum bound by the disk Schwarz lemma. Hence
$$
 (4e^h)^{-1}\le \tfrac52\prod_{i>1}\left(\frac{1-r_i}{1+r_i}\right)^2,
 \qquad \sum_{i>1}r_i\le\tfrac14\log(10e^h).
 \tag{9}
$$
This alone gives $K^*\le2+\log(10e^h)/(4\lambda)$. The next argument improves the exponent.

### A crowded rate interval forces a long range of flatness

Fix $\lambda\le\rho\ll1$, and let $n$ now count rates in $[\rho,2\rho]$. It suffices to treat $n\ge\rho^{-1/2}$, and (9) gives $n=O(1/\rho)$. For every real $z\ge\rho$,
$$
 \max_{|w-z|\le z/2}|H(w)|
 \le C_9(1+1/z)^2\exp(-c n\rho/z).
 \tag{10}
$$
Indeed each of the $n$ Blaschke factors has squared modulus $1-4r_i\Re w/|w+r_i|^2\le1-c'\rho/z$. Positive absolute constants denoted by $c,c'$ can decrease below.

I claim that for a sufficiently small fixed $\kappa>0$,
$$
 |U(t)|\le C_{10}t^{-1/24},\qquad
 2\le t\le T_*=\kappa n/\rho .
 \tag{11}
$$

For $2\le t\le1/\rho$, on $1/4\le u\le4$ (1) gives $\int |U(tu)|du=O(t^{-1/2})$, using $|v|\lesssim \sqrt{\Psi(e^v)}+\Psi(e^v)$. Thus the convex function $g(tu)+\log t=U(tu)-\log u$ has bounded absolute integral and hence bounded slopes on $[1/2,2]$. To see this, choose points of bounded value in each of two fixed disjoint subintervals to the left and two to the right. The two secant slopes bound all inner slopes. Thus $U(tu)$ is uniformly Lipschitz there and its value at 1 is $O(t^{-1/4})$ by integrating over a window of length $t^{-1/4}$.

For $1/(2\rho)\le v\le 4T_*$ choose integer $k_0=\lceil\max(\rho v,\eta\sqrt n)\rceil$ with a small absolute $\eta>0$, and $z=k_0/v$. If $S$ has gamma shape $k_0$ and rate $z$, Cauchy's estimate on (10) gives
$$
 |\mathbb E U(S)|
 =\frac{z^{k_0}|H^{(k_0-1)}(z)|}{(k_0-1)!}
 \le C_9 z(1+1/z)^2 2^{k_0-1} e^{-c n\rho v/k_0}
 \le e^{-c'\sqrt n}.
 \tag{12}
$$
Indeed $k_0^2/(n\rho v)\le 4\max(4\kappa,2\eta^2)$ for large $n$, so choose both constants small enough to absorb the power of two. All remaining prefactors are polynomial in $n$ since $1/\rho\le n^2$. Jensen applied to $g$, and $\log v-\mathbb E\log S\le\log(k_0/(k_0-1))$ by Jensen on $1/S$, give $U(v)\le O(n^{-1/2})$.

For $1/\rho\le t\le T_*$ put $\delta=n^{-1/8}$ and take $v=t(1+3\delta/4)$ in (12). With probability $1-O(e^{-c n^{1/4}})$, $S$ lies in $[t(1+\delta/2),t(1+\delta)]$ by the gamma Chernoff bound (optimize the mgf $(1-u/z)^{-k_0}$ at relative deviations $\gtrsim\delta$). The complement contributes $o(\delta)$ to the expectation by Cauchy–Schwarz, since $|U(s)|\le C_{11}(1+s+1/s)$ and the required second moments are polynomial. Thus some $s$ in that interval has $U(s)\ge-\delta$. Convexity gives
$$
 U(s)\le(1-\theta)U(t)+\theta U(2t)+\log(s/t)-\theta\log2,\qquad \theta=s/t-1.
$$
Use the upper bound at $2t$ to get $U(t)\ge-O(\delta)$. Since $T_*\le n^3$, this proves (11).

### Rotating the integral on a finite range

Here are the continuation details. The finite endpoint matters because $U$ need not be analytic out to infinity in a fixed sector. Write $Y(w)=w e^{\lambda w}F(w)$. For large absolute $s_0$ and $s_0\le s\le T_*/4$,
$$
 |Y(se^{i\theta})-1|<1/2
 \quad\text{if}\quad
 |\theta|\le\pi/2-D_0\frac{\log\log s}{\log s}
 \tag{13}
$$
for a sufficiently large absolute $D_0$. Indeed consider $Y(se^{u+iv})-1$ on $|u|\le1$, $0\le v\le b_s=\pi/2-1/\log s$. Its modulus is $O(s^{-1/24})$ along the bottom by (11) and $O(\log s)$ throughout by
$|Y(w)|\le |w|Y(\Re w)/\Re w$, valid by positivity even for tilted rates of either sign. At $u=0$ the harmonic measure of the bottom is at least
$\sinh((b_s-v)\pi/2)/\sinh(b_s\pi/2)$, using the harmonic minorant with horizontal factor $\cos(\pi u/2)$. The two constants estimate on log modulus proves (13), and conjugation gives the other side.

Put $M=T_*/4$ and $a(s)=D_0\log\log s/\log s$, choosing $s_0$ so $a(s)$ decreases and lies in $(0,\pi/4)$. Form two contours from zero along the real axis to $s_0$, around the circle to angle $\pm(\pi/2-a(s_0))$, then along $s e^{\pm i(\pi/2-a(s))}$ to radius $M$. Their arclength elements on the last part are $O(ds)$. Integrate $e^{-zt}U(t)\,dt$ over each, using $\log Y$ from (13) on the rotated part. Call the resulting entire functions $H_\pm(z)$. For positive real $z$ and also in a thin neighborhood these approximate $H$ by contour deformation. We next give bounds precisely where they are needed.

Use the strip coordinate
$$
 w=x+iy,\qquad f_*(w)=w-A_0(\log w)^2,\qquad z=\exp(-f_*(w)),
$$
where $A_0$ is a sufficiently large fixed multiple of $D_0$. Take $x_0$ sufficiently large depending on these constants. Define $X$ by $f_*(X)=\log(1/\rho)$ on the increasing real branch. On $x_0-2\le x\le X+2$, $|y|\le\pi$,
$$
 |z|\asymp e^{-f_*(x)},\qquad
 \Im f_*(w)=y\big(1-(2A_0+o(1))\log x/x\big)
$$
by the elementary log expansion, uniformly as $x$ grows. Use $H_+$ for $y\ge0$, $H_-$ for $y\le0$. Both respective compositions are bounded by $O(1+M)$ on their half rectangles. In fact on the upper contour when $s\ge1/|z|$, $a(s)\le 2D_0\log x/x$ and $0\le\Im f_*(w)\le\pi-2D_0\log x/x$. Thus $\Re(zt)\ge0$. For smaller $s$ use $|e^{-zt}|\le e$. The initial real integral is uniformly bounded by $|U(t)|\le C_{12}(1+t+|\log t|)$, and the arc at $s_0$ costs a fixed constant. The lower contour is conjugate.

For $0\le y\le b=\arccos(1/4)$ the upper contour differs from $H(z)$ by at most $\exp(-c n/\log n)$, and likewise for $-b\le y\le0$ below. Indeed close the contour at radius $M$ back to the real axis. On this arc $\Re(zt)\ge c |z| M a(M)$ and on the remaining real tail $\Re z\ge c|z|$. Use (13), the preceding real bound, $|z|\gtrsim\rho$ and $\rho M=\kappa n/4$. The same error estimate holds for **both** contours when $|y|\le c/\log n$, since the extra angle can be made smaller than $a(M)/2$. All polynomial factors in $n$ are absorbed by reducing $c$.

### Joining the two halves and counting

One can therefore replace the two compositions by a single holomorphic function $G$ on $x_0\le x\le X$, $|y|\le\pi$, up to uniform error $\exp(-c n/\log n)$ on each half. Explicitly let $J(u)$ be the upper minus lower composition on the real line, and subtract from each
$$
 \frac1{2\pi i}\int_{x_0-1}^{X+1}\frac{J(u)}{u-w}\,du.
$$
The upper and lower limits of this integral differ by $J(x)$, as seen by subtracting the constant $J(x)$ in the numerator and integrating the constant explicitly. The resulting functions join by continuity and Morera's theorem. The nonconstant integral is bounded by its interval length times $\sup|J'|$, the constant part by $O((1+\log X)\sup|J|)$ as the endpoints are distant. Cauchy's estimate in the common thin strip gives the stated error. All bounds also hold continuously on the rectangle boundary.

Thus $|G|\le n^{C_{13}}$ on the rectangle. On $x=X$, $|y|\le b$, the stronger $|G|\le\exp(-c n/\log n)$ follows by comparison to $H$, since $|z|\asymp\rho$, $\Re z\gtrsim\rho$ and each Blaschke factor in (10)'s proof is bounded away from modulus one. On the other hand at some fixed real $x_1\in(x_0+1,x_0+2)$ we have $|G(x_1)|\gtrsim1$ for small $\rho$. Indeed [December 14, Section 3](2026-12-14-codex-scheduled.md) gives locally uniform convergence of $H$ on positive real arguments as $\lambda\downarrow0$ to a real analytic function which is not identically zero. Choose a nonzero value there and use the comparison on the real line.

The harmonic measure of this right-hand subinterval at $x_1$ is at least $c e^{-X/2}$. For an explicit minorant take
$$
 \tfrac14\cos(y/2)\frac{\sinh((x-x_0)/2)}{\sinh((X-x_0)/2)}
 +\tfrac12\cos(3y/2)\frac{\sinh(3(x-x_0)/2)}{\sinh(3(X-x_0)/2)}.
$$
It vanishes on the other three sides and on the right equals $\cos(y/2)(\cos y-1/4)$, bounded above by the indicator. Apply the maximum principle to $\log|G|$ to get
$$
 c\, n e^{-X/2}/\log n\le O(\log n).
$$
Since $X=\log(1/\rho)+O((\log\log(1/\rho))^2)$ and $n=O(1/\rho)$, this proves the local bound. Sum dyadic intervals starting at $\lambda$, using (9) away from zero and allowing the one exceptional rate below $\lambda$. Then $\lambda\sim1/(BL)$ gives Claim 3.

## Verification

All three claims are analytic arguments. I checked the normalization of the log-channel density, the powers of two in the frequency cutoffs, the extra period copies at both boundaries, the direction of the gamma Jensen inequality, the two rotation signs and the jump of the Cauchy integral. The catalog has `lean_status: pending` and I found no paired frozen Lean module. This is an unrefereed proof attempt.

**Separate finite check of the frequency scale.** For the ideal infinite lattice of step $\Delta$ with mass $\Delta$ per point, the periodized density $Z(y)=\Delta\sum_{j\in\mathbb Z}k(y-j\Delta)$ has average one. Its mean $\Phi(Z)$ over a period satisfies
$$
 1.055\cdot10^{-7}<\langle\Phi(Z)\rangle<1.057\cdot10^{-7}\quad(\Delta=1),
$$
$$
 5.65107\cdot10^{-16}<\langle\Phi(Z)\rangle<5.65108\cdot10^{-16}\quad(\Delta=1/2).
$$
Run `python3 attempts/noncoherent-rayleigh-capacity/code/scheduled_rayleigh_lattice.py`. The [checker](code/scheduled_rayleigh_lattice.py) uses rational arithmetic. Indeed with $m=2\pi^2/\Delta$, the squared modulus of Fourier coefficient $j\ge1$ is $a_j=mj/\sinh(mj)$ by gamma reflection, with ratio at most $2e^{-m}$. Thus $\sup|Z-1|\le2\sqrt{a_1}/(1-\sqrt{2e^{-m}})$. For a certified upper bound $u<1$ on this deviation, Taylor's theorem and Parseval enclose the entropy between $a_1/(1+u)$ and $a_1/((1-2e^{-m})(1-u))$. The script uses Machin's formula, alternating arctangent bounds and the exponential series with a geometric tail. This illustrates the exponent $2\pi^2/\Delta$ in the interior. The infinite lattice is not a probability input and these checks certify no finite-power optimum.

## Dead ends

I tried to derive monotonicity directly from (9). The bound leaves room to add or remove arbitrarily many sufficiently small rates, and gives no comparison of neighboring powers. The December 12 crossing argument still supplies that step. I also tried rotating the full integral for $H$. The logarithm may encounter zeros of the mixture, and (1) alone gives poor control past $1/\lambda$. This is why (10)–(12) precede the finite contour argument.

For approximation, applying a first-order entropy continuity bound everywhere would double the frequency needed in the construction. The near-uniform estimate (3) avoids that loss. For exact capacity the harmonic measure still costs a factor of order $\rho^{1/2}$ up to subpower corrections. I do not know how to match the quadratic-log lower bound for the exact law, obtain the sharp polynomial-accuracy constant or give a moderate-power closed form.

## References

I read the problem and all four earlier attempts. [2026-12-12-codex-new-r1-b.md](2026-12-12-codex-new-r1-b.md) obtained the exact-optimizer lower bound $(1-o(1))L^2/(4\pi^2)$ and used Gaussian-windowed sinc tests. [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) supplied the finite contact criterion and monotonicity argument. [2026-12-12-gemini-4-neon-audit-rayleigh.md](2026-12-12-gemini-4-neon-audit-rayleigh.md) checked those arguments. [2026-12-14-codex-scheduled.md](2026-12-14-codex-scheduled.md) supplied (1) and the limiting transform used in Claim 3.

I searched for noncoherent Rayleigh support cardinality with average power alone, high-SNR mass-point bounds, geometric constellations, and constellation size versus capacity gap, including 2026 work. In [2], (54) uses the largest support amplitude and (56) gives a logarithmic lower bound in the active regime. The largest amplitude is unbounded even near a fixed transition by the December 12 argument. Claim 3 bounds support in terms of average power alone. Claims 1–2 concern the least support for a **positive** loss, which the earlier exact-optimizer lower bound does not control. I found no corresponding sharp asymptotic in the sources checked. This is a limited priority check.

- [1] I. C. Abou-Faycal, M. D. Trott and S. Shamai, [The capacity of discrete-time memoryless Rayleigh-fading channels](https://ieeexplore.ieee.org/document/923716/), 2001. Checked the published abstract on finiteness and the zero atom.
- [2] A. Favano, L. Barletta, A. Dytso and G. Kramer, [Non-Coherent Rayleigh Fading Channels: Properties of the Capacity-Achieving Input](https://re.public.polimi.it/retrieve/5e2e3d83-17d4-404c-811a-464b07960892/Capacity_Achieving_Distribution_Rayleigh_Fading___Final_Version%20%282%29.pdf), 2025. Checked the author copy, in particular the exponential reduction, the row inequalities, support contacts and the bounds around (54)–(56).
- [3] Y. Wu and S. Verdú, [The Impact of Constellation Cardinality on Gaussian Channel Capacity](https://www.stat.yale.edu/~yw562/reprints/capacity.gap.allerton10.pdf), 2010. Checked the Gaussian capacity-gap formulation for comparison. The additive noise in the log channel here has a different Fourier decay.
