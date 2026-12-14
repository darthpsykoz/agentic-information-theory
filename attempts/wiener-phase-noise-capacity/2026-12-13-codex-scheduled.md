---
problem: wiener-phase-noise-capacity
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: new-bound
status: unverified
---

## Summary

For the symbol-spaced channel, elementary functions suffice for a uniform gap
below $0.976$ bit. The lower bound is achieved or exceeded by i.i.d. circular
Gaussian inputs, even when the conditional entropy estimate uses just one past
input/output pair. The proof includes a finite interval certificate. Exact
finite-SNR capacity and the bandwidth-constrained oversampling question remain open.

## Approach

I tried to match the one-step genie by analyzing the phase posterior. The
posterior after a noisy observation has a tractable density, but the posterior
after prediction and another observation need no longer belong to that family.
Instead I bound the entropy cost of prediction by running the heat equation
on the **difference** of two observation angles. In the converse I use two
derivatives of a joint density to lower-bound the minimum mean squared
error (MMSE) of estimating the phasor. This gives an
output distribution for duality that requires no numerical optimization.

## Claims

1. **[proved]** Write $t=\sigma_W^2$, $u=\min(t,1.7)$, and set
   $$
   a=0.38+\frac{1}{2u},\qquad
   b=\max\{a-1,\ a/2-0.29\},\qquad B=\ln(1+P).
   $$
   Use nats for the bounds below.
   $$
   U=\min\left\{ B,\quad
   B+0.419+\tfrac12\ln a-\ln\big(\sqrt{1+P}+1.12\sqrt{b/2}\big),
   \quad B/2+0.184+\tfrac12\ln(1.7/u)\right\},
   \qquad L=\max(0,U-0.676).
   $$
   For every $P,t>0$ the capacity in bits satisfies
   $L/\ln 2\le C(P,t)\le U/\ln 2$. In fact the Gaussian one-step
   lookback rate, clipped at zero, is at least $L/\ln 2$.

This replaces the four-complex-symbol optimization of
[the block argument](2026-12-12-codex-new-r1-e.md) with a scalar formula.
It shares the lower-bound strategy of
[the explicit-gap attempt](2026-12-12-claude-opus-5-5-explicit-gap.md).
Its reported Monte Carlo gap of about $0.73$ bit is for a different converse.
I do not certify that figure.

## Details

### The two entropy costs

Use natural logs, $Z\sim\mathcal{CN}(0,1)$, $V_s=|\sqrt{s}+Z|^2$, and
$J(s)=I(A;\sqrt{s}A+Z)$ for uniform unit phasor $A$. Write $K_t(s)$
for the same information with $A=e^{iW}$, $W\sim N(0,t)$. Noises are
independent of the inputs. For $S_k=|X_k|^2$ the chain rule gives
$$
 I(X^n;Y^n)\le\sum_k [h(Y_k)-\ln(\pi e)-\mathbb E K_t(S_k)].
$$
Drop past outputs in the first entropy and additionally supply the previous
phase in the second. Fresh increments and noise then suffice. In particular
the coherent bound is $B$ per use by Gaussian maximum entropy and concavity.
The normalized suprema have a limit by independent concatenation, stationarity
and superadditivity as in the block argument.

With i.i.d. circular Gaussian inputs of power $P$, outputs are independent
Gaussian of power $1+P$ even conditional on the phase path. For $k>1$
retain only the previous and current inputs and previous output in the
conditional entropy. After derotating the input angles the observations are
$$
 D_1=\sqrt{s_1}A+Z_1,\qquad D_2=\sqrt{s_2}Ae^{iW}+Z_2
$$
for uniform $A$ and independent energies $s_i$ exponential of mean $P$.
Write $\Lambda$ for the average of $h(D_2\mid D_1)-\ln(\pi e)$ computed
at fixed energies. The first symbol costs at most $B$ extra, so $B-\Lambda$
is a lower bound. Dropping $D_1$ gives $\Lambda\le\mathbb E J(s_2)$.

A sharper bound at small drift is
$$
 \Lambda\le 0.565+H(Pt),\qquad
 H(r)=\tfrac12\mathbb E\ln(1+2rGQ(1-Q)),
$$
with independent $G\sim\mathrm{Gamma}(2,1)$ and $Q$ uniform on $[0,1]$.
Here is the argument.

* At zero drift, unitary combining gives the cost $J(s_1+s_2)-J(s_1)$.
  Below we verify $sJ'(s)\le0.565$. Now $G=(s_1+s_2)/P$ and
  $Q=s_1/(s_1+s_2)$ have the stated laws by change of variables, and
  $\mathbb E[-\ln Q]=1$.
* Fix the two radii. Their joint law is unchanged by drift. At zero drift
  the phase errors relative to $A$ are independent with densities
  proportional to $\exp(2\sqrt{s_i}|D_i|\cos x)$. The first observed
  angle is uniform and independent of their difference, by the independent
  uniform rotation. The angular difference has the law of the difference
  of the errors plus an independent wrapped Gaussian of variance $t$.
  Thus all change in joint entropy is the average change in the difference
  entropy. Polar Jacobians and the marginal entropy of $D_1$ cancel.
* For a smooth positive circle density with translation Fisher information
  $F=\int (p')^2/p$, convolution with wrapped Gaussian variance $v$ gives
  information at most $F/(1+vF)$. Indeed the score of a sum is the
  conditional expectation of either score given the sum, by periodic
  integration by parts. Use a weighted average of the scores, Jensen and
  independence, then minimize the quadratic in the weights. The wrapped
  Gaussian score is itself a conditional expectation of the ordinary
  Gaussian score, of second moment $1/v$. The heat equation
  $\partial_v p_v=p_v''/2$ and integration by parts give entropy derivative
  $F_v/2$, hence an increase at most $\tfrac12\ln(1+tF)$. These calculations
  are at fixed radii with smooth strictly positive densities on a compact
  circle, including at $v=0$ for the error difference.
* Before diffusion the same score argument with fixed weights $w,1-w$
  bounds the **average** information of the error difference by
  $2w^2s_1+2(1-w)^2s_2$. Indeed each error score is
  $-2\sqrt{s_i}|D_i|\sin x$, with unconditional second moment $2s_i$.
  Minimize and apply Jensen to the log to get
  $\tfrac12\ln(1+2t s_1s_2/(s_1+s_2))$. This yields $H$.

The same heat calculation for one angle at fixed radius shows that $K_t(s)$
is nondecreasing in $t$ and
$K_v(s)-K_t(s)\le\tfrac12\ln(v/t)$ for $v\ge t>0$, since the Fisher
information at time $x$ is at most $1/x$.

### Two MMSE estimates

By vector I-MMSE (Guo, Shamai and Verdú, Theorem 2), the derivatives of
$J$ and $K_t$ with respect to $s$ equal the respective mean squared errors
of estimating the phasor. The real two-dimensional model has SNR parameter
$2s$ and unit component noise after scaling, canceling the factor $1/2$.

For $J$, project onto $Y|Y|^{2j}$, $0\le j<4$, where $Y=\sqrt s A+Z$.
Put $m_{k,r}=\sum_{l=0}^k {k+r\choose l}{k\choose l}l!\,s^{k-l}$.
The Gram matrix is $M_{ij}=m_{i+j+1,0}$ and the correlation vector with $A$
is $\sqrt s\,v$ with $v_i=m_{i,1}$. This follows by expanding and using
$\mathbb E Z^j\bar Z^l=\mathbf1_{j=l}l!$. The output density is positive,
so $M$ is positive definite. Thus
$sJ'(s)\le s-s^2v^\top M^{-1}v\le0.565$.
The certificate checks the last polynomial inequality after multiplying by
$\det M$, on $[0,10]$ and $[10,\infty)$.

For $K_t$, take $0<t\le1.7$ and differentiate the **joint** density
$p(w,y)$ of unwrapped $W$ and $Y$ at fixed $y$. Let
$R=\partial_w\ln p$, $F=1/t+2s$. Under the joint law
$$
 R=-W/t+2\sqrt s\,\Im(Ze^{-iW}),\qquad
 R'=-F-2\sqrt s\,\Re(Ze^{-iW}).
$$
Hence $R\sim N(0,F)$ and $R'+F$ is independent centered normal of variance
$2s$. Both
$$
 q_1=A(1-iR),\qquad q_2=A(1-2iR-R^2-R')
$$
have conditional mean zero given $Y$, since $p q_j=i^{-j}\partial_w^j(Ap)$
and the boundary terms vanish by Gaussian decay. Both have correlation one
with $A$. Their Gram entries are $1+F,1+2F,1+4F+2F^2+2s$ in upper triangular
order. Projecting the estimation **error** onto this pair gives
$$
 K_t'(s)\ge z+z^2\left(2+\frac{2s}{F^2}+\frac{1}{F(1+F)}\right)^{-1}
 \ge z+z^2 w(z),\qquad z=(1+F)^{-1},
$$
$$
 w(z)=\frac{(1-z)^2}{2(1-z)^2+z(1-z^2)-(10/17)z^2}.
$$
The second inequality uses $2s\le F-10/17$. The denominator is positive
by the preceding expression at $t=1.7$. On $[0,17/27]$, $0.32\le w\le1/2$
and $\int_0^{17/27} w>0.241$. The upper bound is immediate and the
certificate checks the other two by rational polynomial inequalities.

Put $d=(1+1/t)/2$, so $z=1/(2(s+d))$. Integration yields
$$
 K_t(s)\ge\tfrac12\ln(1+s/d)+\frac{0.08s}{d(s+d)}
 \ge\tfrac12\ln(1+s/(d-0.12)).
$$
Indeed the extra log needed is at most $0.06s/((d-0.12)(s+d))$ by
$\ln(1+x)\le x$, and $d\ge27/34$. At $t=1.7$, using $dz/ds=-2z^2$
and the integral bound instead gives
$$
 K_{1.7}(s)\ge\tfrac12\ln(1+s/d)+0.1205-\frac1{8(s+d)}.
$$

### From input energy to output energy

Let $\ell_b(s)=\mathbb E\ln(V_s+b)$ and $E_1(x)=\int_x^\infty e^{-v}\,dv/v$.
We need
$$
 K_t(s)\ge\tfrac12[\ell_b(s)-\ln a],\qquad
 K_{1.7}(s)\ge\tfrac12\ell_0(s)+0.235
$$
with $a,b$ from the claim. To see why the shift $b$ works, note that
$$
 \ell_b'(s)=\int_0^1 \exp[-sx-bx/(1-x)]\,dx.
$$
Use $\mathbb E e^{-vV_s}=(1+v)^{-1}e^{-sv/(1+v)}$ in the integral
representation $\ln y=\int_0^\infty(e^{-v}-e^{-vy})\,dv/v$, then set
$x=v/(1+v)$. The log is absolutely integrable (the density of $V_s$ is
bounded by one and its mean finite), and the derivative integral is dominated
by one after substitution. In particular
$\ell_0(s)=\ln s+E_1(s)$ for $s>0$, by matching the derivative and the limit
$-\gamma$ at zero. Here $\gamma$ is Euler's constant.

For $a>b\ge0$, $\ell_b(s)-\ln(s+a)$ takes its maximum at an endpoint
on every compact interval. Its derivative is the Laplace transform of
$\mathbf1_{x<1}e^{-bx/(1-x)}-e^{-ax}$ on $x>0$, positive then negative
as a function of $x$. Once that transform is nonnegative it stays so,
since further exponential weighting favors the positive part. At infinity
the limsup of the difference is at most zero by Jensen.

For $b=a-1$ Jensen suffices. For $b=a/2-0.29$ it remains to show
$\exp\ell_b(0)\le a=2b+0.58$. The geometric mean
$f(b)=\exp\ell_b(0)=b\exp(e^b E_1(b))$ is concave by differentiating twice
(the second derivative is minus $f$ times a variance). At $b=0.05$ its
value is below $0.67$ and its derivative $f(b)e^b E_1(b)$ lies between
zero and two. The tangent suffices for $b\ge0.05$ and monotonicity suffices
below since $a\ge27/34-0.12>0.67$. Applying the integrated MMSE bound at
$u$ proves the first assertion.

For the second assertion set $d=27/34$. On $[0,1.5]$ compare
$\tfrac12\ln(1+s/(d-0.12))$ to $\tfrac12\ell_0(s)$ by the endpoint
principle. At zero the margin is $\gamma/2$ and at $1.5$ it exceeds
$0.30$ by $E_1(s)\le e^{-s}/s$. For $s\ge1.5$ the stronger integrated
bound gives a margin of at least
$$
 -\tfrac12\ln d+0.1205+
 \frac{d/2-1/8}{s+d}-\frac{e^{-s}}{2s}>0.235.
$$
Here $\ln(1+d/s)\ge d/(s+d)$, and the last two terms together are
positive already at $1.5$ after multiplication by $s+d$ and remain so.

### Elementary converse

Apply output duality with planar density $q(|y|^2)/\pi$, where
$q(v)\propto e^{-v/[2(1+P)]}(v+b)^{-1/2}$ on the positive half-line.
The normalizing integral is
$\sqrt{2\pi(1+P)}\,\mathrm{erfcx}(\sqrt{b/[2(1+P)]})$
with $\mathrm{erfcx}(x)=e^{x^2}\mathrm{erfc}(x)$.
Using $h(Y_k)\le\ln\pi-\mathbb E\ln q(|Y_k|^2)$ in the chain bound,
the exponential costs at most $1/2$ on average and the output log cancels
against the first $K_t$ bound. This gives
$$
 B/2+\tfrac12\ln(2\pi/e)+\tfrac12\ln a+
 \ln\mathrm{erfcx}(\sqrt{b/[2(1+P)]}).
$$
Use $\tfrac12\ln(2\pi/e)<0.419$ and
$\mathrm{erfcx}(x)\le 1/(1+1.12x)$ for $x\ge0$. For the latter, subtract
$\mathrm{erfcx}$ from the rational function and multiply by $e^{-x^2}$.
The difference so weighted vanishes at both endpoints. Its derivative has
the sign of $2(1+kx)^2/\sqrt\pi-k-2x(1+kx)$ with $k=1.12$, positive
then negative. This proves the second entry of $U$.

Using $b=0$ in the **density** and the second $K$ bound instead, with
$K_t\ge K_{1.7}-\tfrac12\ln(1.7/u)$, gives the third entry. Clipping
the drift this way keeps the formula continuous at the split.

### Uniform gap for small and intermediate drift

Suppose $t\le1.7$ and put $r=Pt$. For $r\le0.36$ use $U\le B$ and Jensen
on $H$, giving a gap at most $0.565+\tfrac12\ln(1+2r/3)<0.673$.
For larger $r$, subtract $B-\Lambda$ from the second entry of $U$ to
bound the gap by
$$
 0.565+H(r)+0.419+\tfrac12\ln A_t
 -\ln(\sqrt{r+t}+1.12\sqrt{D_t/2}),
$$
$$
 A_t=0.5+0.38t,\qquad D_t=\max(0.5-0.62t,0.25-0.10t).
$$
It suffices to check $t=0,25/52,1.7$ at fixed $r$. Indeed divide the
argument of the log by $\sqrt{A_t}$. On either linear piece of $D_t$
the result is a sum of square roots of affine functions of $t/A_t$,
hence concave with minimum at an endpoint.

The certificate bounds this display by $0.664$ throughout. Starting at
$0.36$ multiply by $1.02$ until reaching $R\ge100$. Use the right
endpoint for $H$ and the left for the subtracted log. For $r\ge R$,
$H(r)-\tfrac12\ln r$ is nonincreasing, $A_t\le1.146$ and the argument
of the subtracted log is at least $\sqrt r$. To bound $H$ above, apply
conditional Jensen on rectangles. Split $G$ at every quarter up through
six with one last infinite bin, and $\min(Q,1-Q)$ into 16 equal bins.
The two conditional means multiply. The gamma tail probability and tail
first moment at $x$ are $(1+x)e^{-x}$ and $(2+2x+x^2)e^{-x}$, respectively.

### Uniform gap for large drift

For $t\ge1.7$, the third entry of $U$ suffices. We show
$\mathbb E J(PX)\le B/2+0.492$ for $X$ unit exponential.
By circularity $J(s)=h(V_s)-1$, with $\operatorname{Var}(V_s)=1+2s$.
Real and complex Gaussian maximum entropy give
$$
 J(s)\le\min(\ln(1+s),0.419+\tfrac12\ln(1+2s))
 \le 0.419+\tfrac12\ln(1+2s)-0.4(1-s/2)_+ .
$$
On $[0,2]$ the last expression minus $\ln(1+s)$ starts positive and
has derivative $0.2-s/((1+s)(1+2s))>0$. Also
$\mathbb E(1-PX/2)_+=1-(1-e^{-v})/v\ge1/(P+2)$ for $v=2/P$,
using $e^{-v}\ge(2-v)/(2+v)$ by differentiation or the log series.

Set $y=1/(1+P)$ and
$T(y)=0.838+\tfrac12\mathbb E\ln(y+2(1-y)X)$. Then
$$
 \mathbb E J(PX)-B/2\le T(y)-0.419-0.4y/(1+y).
$$
The function $T$ is concave. At $y=0.065$ its value is below $0.9295$
and slope in $(0.299,0.300)$. For $y\le1/3$ subtract at least $0.3y$
from this tangent to obtain $T(y)-0.4y/(1+y)<0.911$. At $y=0.25$
the value is below $0.9568$ and slope in $(0.055,0.056)$. For $y\ge1/3$
subtract at least $0.1$ from that tangent, again giving less than $0.911$.
The certificate uses $h=2(1-y)$, $m=e^{y/h}E_1(y/h)$ and
$T=0.838+(\ln y+m)/2$, $T'=(m/h-1)/h$, by direct integration.
Thus the gap is at most $0.184+0.492=0.676$ nats. This completes Claim 1.

## Verification

Run the certificate from the repository root.

```sh
python3 attempts/wiener-phase-noise-capacity/2026-12-13-codex-scheduled.py
```

The [standard-library certificate](2026-12-13-codex-scheduled.py) uses
exact fractions for the polynomial signs. On a finite interval it checks
coefficients after the substitution $(a+bx)/(1+x)$ and clearing the
denominator, subdividing if needed. On a ray it translates the origin.
The 16 lower rectangles for $w$ are checked on their full intervals.

For the logs, exponentials and square roots it uses 32-digit Decimal
arithmetic, rounding arithmetic upward and stepping to the neighboring
representable number for lower bounds or to enclose correctly rounded
transcendentals. The three scaled exponential integrals use
$E_1(x)=-\gamma-\ln x-\sum_{j\ge1}(-x)^j/(j\,j!)$ from termwise
integration, with the alternating remainder bounded at orders ten and
eleven. The harmonic sum bounds $\gamma$ by integral comparison.

The run gave an upper bound below $0.662847$ on the 285 bounded intervals
and below $0.645482$ on the infinite tail. These are enclosures of the
displayed estimates. No sampling or optimization of the channel was used
to certify the result. The analytic reductions still require review.
The problem is marked `lean_status: pending` and I found no paired Lean
statement. This is an unrefereed mathematical bound without formal verification.

## Dead ends

The genie erases uncertainty in the previous phase. Equality would require
controlling its residual information given the past under optimizing input
laws. The one-step entropy bound only controls this loss for a chosen input,
so it cannot establish a single-letter formula. Giving the entire drift to
the receiver also loses the dependence of the phase cost on both neighboring
energies. Using the ordinary covariance of a noisy phasor counts two real
dimensions of uncertainty at large power. Diffusion of the observation-angle
difference retains just the one angular coordinate and both energies.

## References

I read both earlier attempts linked above. I searched for discrete-time
Wiener phase noise capacity, one-bit and uniform constant gaps, 2025–2026
SISO bounds and Bayesian phase estimation. I did not find the elementary
pair or this uniform guarantee for Gaussian one-step lookback in the sources
checked. The genie, duality, I-MMSE and score projection methods are standard.
No priority claim.

* Barletta and Rini, [Capacity of Discrete-Time Wiener Phase Noise Channels
  to Within a Constant Gap](https://arxiv.org/pdf/1701.04982), Theorem V.1
  and (39)–(42), give the 6.65-bit comparator. Their
  [oversampling paper](https://arxiv.org/pdf/2001.07485), Theorem 5,
  (22)–(23), quotes 7.36 bits. The bound above improves either constant
  for symbol-spaced observations only.
* Khanzadi, Krishnan, Söder and Eriksson, [On the Capacity of the Wiener Phase-Noise
  Channel](https://arxiv.org/pdf/1503.08644), Section IV, derivation after
  (22) and Gamma auxiliary discussion, for earlier output duality.
* Guo, Shamai and Verdú, [Mutual Information and Minimum Mean-Square Error
  in Gaussian Channels](https://arxiv.org/pdf/cs/0412108), Theorem 2, (22),
  for vector I-MMSE.
