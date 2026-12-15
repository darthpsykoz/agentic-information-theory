---
problem: bandlimited-peak-limited-awgn
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

At low SNR the first loss from the linear capacity law has order $\rho^{3/2}$.
Its exact coefficient is determined by one deterministic, isolated sign
change. A rational certificate locates the coefficient to within 2.3% of
its lower bound. At high SNR I get a smaller upper bound on the power
factor, prove the Gaussian block conjecture from the previous attempt
and compute the leading loss for large peak-to-average ratio.

## Approach

Use the duration convention and Claims 1–2 of
[2026-12-12-codex-new-r1-h.md](2026-12-12-codex-new-r1-h.md).
Time is in Nyquist intervals, peak one, band $[-1/2,1/2]$ in cycles
per interval, $\rho=A^2/(N_0 W)$ and $F=f(\rho)\log(2)/2$ in nats per
interval. Signals are real and square integrable, peak bounded everywhere,
with energy outside $[0,T]$ uniformly $o(T)$ and vanishing maximal error.
Use whole-line observation. Logs are natural unless marked.

Write $J(S)=\sup I(X;\sqrt\rho X+Z)$ for $X$ supported on $S$ and
independent standard Gaussian noise. Let $K_n$ be the closed set of
attainable consecutive sample blocks (taking closure without a duration
constraint). For odd $m$, $P_m$ is the set of $m$ samples of real
period-$m$ polynomials of degree at most $(m-1)/2$ bounded by one on
the entire line. The earlier attempt gives

$$
 F=\inf_n J(K_n)/n=\lim_{m\ {\rm odd}} J(P_m)/m,\qquad
 \gamma=2^c=e^{2v}/(2\pi e),\quad
 v=\lim_{m\ {\rm odd}}m^{-1}\log |P_m|,
$$

where bars on bodies denote volume. Thus periodic ensembles suffice for
converses and long feasible sample blocks suffice for achievability.
I tried to maximize the periodic mutual information by saturating the
scalar bound. Its failure suggests tracking the covariance forced by a
small power deficit. On the volume side I condition on pair differences
and use only those midpoints which give a determinant gain.

## Claims

1. **[proved]** For every finite $\rho>0$, $F<J([-1,1])$. As $\rho\downarrow0$,
   $$
   f(\rho)\log 2=\rho-\sqrt{2D/3}\,\rho^{3/2}+o(\rho^{3/2}),
   \qquad 1.025<\sqrt{2D/3}<1.0484.
   $$
   Here $D$ is the minimum of $\int_{\mathbb R}(1-g^2)$ over real
   continuous functions with distributional band $[-1/2,1/2]$,
   $|g|\le1$ and limits $-1,+1$ at $-\infty,+\infty$ respectively.
   In particular the wideband slope is zero.
2. **[proved]** The transition minimum is attained and $1.576<D<1.648665$.
3. **[proved]** With Catalan's constant $G=\sum_{j\ge0}(-1)^j/(2j+1)^2$ and
   $\beta=\sqrt2\exp(-2G/\pi)$,
   $$
   \gamma\le \frac{2}{\pi e}\big[1-(1-\beta)^2\big]<0.22381.
   $$
   This improves the $0.231561$ upper bound in
   [2026-12-12-gemini.md](2026-12-12-gemini.md).
4. **[proved]** For every fixed positive threshold, the Gaussian ball
   exponents of the sinc process and the odd cyclic interpolants agree.
   This proves Claim 5 of the Gemini attempt. For the extra total-energy
   constraint $T/r$ of its Claim 4, the high-SNR power factor satisfies
   $$
   1-r\gamma(1/r)\sim (2/\sqrt3)e^{-r/2}\qquad(r\to\infty).
   $$
   This replaces the earlier one-sided $O(r e^{-r/2})$ estimate.
   The order of limits is duration, then SNR, then $r$.

## Details

### 1. Low-SNR capacity

**Scalar bound.** If equality held, compactness and continuity of
Gaussian mixture entropy on bounded input sets would give for every
$n$ a maximizing law on $K_n$ with independent outputs and scalar-optimal
marginals. Strict concavity in the output law and injectivity of Gaussian
convolution give one scalar law and independent inputs. By symmetry and
positive capacity its support contains $\pm a$ for some $a>0$.
But for $s=1/2$, $t=2N+1/2$, the coefficients
$b_k=\operatorname{sinc}(s-k)-\operatorname{sinc}(t-k)$ are absolutely
summable and $\sum|b_k|\to\infty$ by summing between the two points.
Here $\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)$.
Choose $N$ and then a finite consecutive interval $I$ with
$a\sum_I|b_k|>2+\sum_{I^c}|b_k|$. The pattern $a\,\mathrm{sign}(b_k)$
on $I$ violates the cardinal expansion bound on $|X(s)-X(t)|$ even
in closure. This contradicts product support.

**Cost of a crossing.** Initially define $D$ by an infimum. Bounded bandlimited functions here have a common
Lipschitz constant and form a compact family locally in the uniform
topology. Indeed convolve with a fixed Schwartz kernel whose transform is
one near the band, then use Arzelà–Ascoli and distributional closure.
Any member of finite cost has limits of modulus one at both ends by
uniform continuity. Positivity of $D$ follows at a zero, and finiteness
also follows by smoothing the sign function with a nonnegative
bandlimited Schwartz probability kernel (square a real Schwartz function
of smaller band and normalize).

For each $\epsilon\in(0,D)$ there is a fixed $R$ such that if two
points $s<t$ have opposite signs with $|g|\ge1/2$ throughout their
respective radius-$R$ neighborhoods, then

$$
 \int_{s-R}^{t+R}(1-g^2)\ge D-\epsilon .
$$

Otherwise take a sequence with $R\to\infty$ and costs below this bound.
Cover the zeros between $s,t$ by unit neighborhoods of a maximal
one-separated set of such zeros. Its size is uniformly bounded since
each disjoint radius-$1/3$ neighborhood costs a fixed positive amount.
Pass to a subsequence with fixed size and each successive gap bounded
or tending to infinity. Group across bounded gaps. At least one group
has opposite signs immediately outside its covering interval (enlarge
the extreme radii to two), since the intervening gaps have no zeros.
Fix this group and orientation along a subsequence. Recenter there and
take a local limit. The group has bounded diameter, the zero-free
stretches outside it extend arbitrarily far, and the limit has total
cost at most $D-\epsilon$ by Fatou. Its two limiting signs are opposite,
a contradiction after a possible negation.

**Converse.** Randomize the origin and overall sign of an optimal
periodic polynomial. Both transformations on samples are orthogonal,
so averaging preserves optimality by concavity. Write
$\delta=1-\mathbb E X(0)^2$ and $R_X(t)=\mathbb E X(0)X(t)$.
An endpoint fails the neighborhood test with probability at most
$C_R\delta$, by the Lipschitz bound and integrating the expected deficit
on its enlarged neighborhood. The crossing estimate and stationarity
therefore give

$$
 R_X(t)\ge 1-C_{R,\epsilon}\delta-
          2|t|\delta/(D-\epsilon).
$$

Indeed the probability of opposite good signs is at most
$(|t|+2R)\delta/(D-\epsilon)$ and $1-|X(0)X(t)|$ has expectation at
most $2\delta$.

Take periods sufficiently large at each $\rho$ to approximate $F$
within $o(\rho^{3/2})$. For a fixed $B>0$ use consecutive blocks of
$n=\lfloor B/\sqrt\rho\rfloor$ samples, choosing periods large enough
that the final incomplete block contributes $o(\rho^{3/2})$ per sample.
For covariance $K$ of a full block, entropy subadditivity and Gaussian
maximal entropy give

$$
 F\le \rho(1-\delta)/2-\frac{\rho^2}{4n}\operatorname{tr}K^2+
 O(\rho^3 n^2)+o(\rho^{3/2}).
$$

This uses $\operatorname{tr}K^3\le n^3$. Along a subsequence realizing
the lower limit of the normalized loss take
$\delta/\sqrt\rho\to a$. An infinite $a$ gives infinite loss by the
linear bound. For finite $a$, use the squared positive part of the
correlation lower bound in the Toeplitz trace. Riemann summation gives

$$
 \liminf\frac{\rho/2-F}{\rho^{3/2}}\ge
 \frac a2+\frac12\int_0^B(1-u/B)(1-2au/(D-\epsilon))_+^2\,du .
$$

Periods can be taken with $m\rho^2\to\infty$ for all fixed $B$.
Send $B\to\infty$, then $\epsilon\downarrow0$. The result is infinite
for $a=0$, otherwise $a/2+D/(12a)\ge\sqrt{D/6}$.

**Achievability.** First choose a transition $g$ of cost $d$ arbitrarily
close to $D$, with strict spectral slack and tails $g-\mathrm{sign}$
decaying faster than any power. To see this, slightly dilate a finite-cost
competitor in time. Its difference from the sign is integrable by its
limits. Blend it with a fixed strictly subband smoothed sign using weight
$w(t/M)$ on the competitor, where $w$ is a bandlimited Schwartz function
in $[0,1]$ with $w(0)=1$ (square the normalized inverse transform of an
even nonnegative smooth bump). The cost converges by domination by twice
the sum of the two absolute differences from the sign. Products use
arbitrarily little extra band as $M$ increases.

Fix an integer $K_0\ge2$ and $\ell>0$. Use integer cell length
$L\sim\ell/\sqrt\rho$ and block length $H=K_0 L$. Within one block take
a grid with offset uniform on $[0,L)$ and independent fair signs on
the cells. Extend the two end signs to infinity. For this step waveform
$S$, replace each actual jump at $t_j$ by adding

$$
 \frac{\Delta S_j}{2}\big(g(t-t_j)-\mathrm{sign}(t-t_j)\big).
$$

The resulting function is a constant plus a sum of translates of $g$.
At every point it agrees with the nearest oriented transition up to
$O(L^{-4})$ by separation and rapid decay (use the constant if no jumps).
Scale down by $1+O(L^{-4})$ to ensure the global peak, and call the
result $U$. The factor can be deterministic. On the integer samples
inside the block,

$$
 \mathbb E\sum(1-U_i^2)\le K_0 d/2+o(1),\qquad
 \mathbb E\sum |U_i-S_i|=O(K_0).
$$

For the first estimate, on each nearest-jump region use that jump's
deficit plus the uniform tail error, then extend its nonnegative
deficit sum to all integers. Each of the $K_0$ potential jumps occurs
with probability $1/2$ independently of the offset. Averaging its
lattice sum over an integer number of periods gives $d$. The second
estimate follows by the same summation.

Take fresh independent blocks. Multiply each by the convolution of its
block indicator with a fixed nonnegative Schwartz probability kernel
of bandwidth within the slack, then add. These weights sum to at most
one for any finite train, so the waveform is feasible globally and
square integrable. On a block the sum over integer sites of one minus
its own weight is $O_g(1)$ by rapid kernel decay. Thus its own weighted
vector $V$ still obeys the two estimates above with an additional
$O_g(1)$, independent of $K_0,L$. The total interfering vector $W$ from
other blocks is independent of $V$ with $\|W\|^2=O_g(1)$ on that block.

The covariance $K_V$ has

$$
 \operatorname{tr} K_V^2\le H(2L/3+O(1))+O_g(H(K_0+1)).
$$

Indeed $S$ has correlation $(1-|i-j|/L)_+$ by the random offset. The
sum of absolute covariance changes is at most
$2H\mathbb E\sum |V_i-S_i|$ by boundedness and sign symmetry.
For any centered $V$ of norm at most $\sqrt H$,

$$
 I(V;\sqrt\rho V+Z)=\tfrac\rho2\operatorname{tr}K_V-
 \tfrac{\rho^2}4\operatorname{tr}K_V^2+O((\rho H)^3)
$$

uniformly when $\rho H\le1$. Indeed subtract the output divergence to
pure noise from the linear term. With likelihood ratio $q$ against
pure noise and $V'$ an independent copy,
$\mathbb E_Z(q-1)^2=\mathbb E e^{\rho V\cdot V'}-1
=\rho^2\operatorname{tr}K_V^2/2+O((\rho H)^3)$.
Also $\|q-1\|_{L^3(Z)}=O(\rho H)$ by averaging the exponential
likelihood after subtracting its linear Gaussian term, which cancels.
For a fixed shift of length $b\le1$ the remainder is bounded by
$C b^2(1+Z_1^2)e^{|Z_1|+1}$ in rotated coordinates by Taylor's theorem.
Now expand $q\log q$ at one with global cubic error on $[0,\infty)$.

Interference costs at most $\rho\mathbb E\|W\|^2/2$ in mutual information
by the chain rule applied to $(V,W)$ and comparison with pure noise.
Independence of the block inputs bounds total mutual information below
by the sum of their individual informations using only their respective
output blocks. Apply the $K_n$ limit to arbitrarily long finite trains.
After division by $H$ and passage to low SNR at fixed $K_0$,

$$
 \limsup\frac{\rho/2-F}{\rho^{3/2}}
 \le d/(4\ell)+\ell/6+O_g(1/(K_0\ell)).
$$

Send $K_0\to\infty$, choose $\ell=\sqrt{3d/2}$, then let $d\to D$.
This matches the converse. The energy per bit above its limiting minimum
is proportional to $\sqrt\rho$ to first order while rate is proportional
to $\rho$, giving the slope assertion.

### 2. Certifying the transition cost

**Attainment and lower bound.** For a finite-cost transition translate
one zero to zero and put $h=1-g^2$, $d=\int h$.
The nonnegative integrable function
$h$ has band $[-1,1]$. Its periodization of integer period $N$ is a
nonnegative trigonometric polynomial of degree at most $N-1$ and mean
$d/N$, by the Fourier coefficients (the transform vanishes at the
endpoints by continuity). The equality is pointwise. Indeed write
$h=h*\phi$ with a Schwartz reproducing kernel as above. Summing absolute
values of translates of $\phi$ gives a uniform bound, and convolution
with $h$ gives uniform convergence of the tails on compact intervals.

For any second zero $t$ of $g$, the polynomial has values at least one
at both $0,t$. By Fejér–Riesz it is a squared modulus with $N$ consecutive
frequencies. The two evaluation rows have squared norms $N$ and absolute
inner product $|\sum_{j=0}^{N-1}e^{2\pi i jt/N}|$. The squared coefficient
norm is $d/N$. Hence $2\le d(1+|\operatorname{sinc}t|)$ in the limit.

In particular a transition of cost below $1.65$ cannot have a second
zero with $|t|\ge2$ since $1/(2\pi)<1/6$. The trial function below
has cost below $1.65$. Hence for a minimizing sequence translated as
above we may assume the correct signs outside $[-2,2]$. A locally
uniform subsequential limit has cost at most $D$ by Fatou and the
correct limits at infinity by uniform continuity and the inherited
weak sign inequalities. This proves attainment.

Now suppose a minimizer has $d\le1.576$.
For $|t|\ge1$ the sinc magnitude is at most $1/4$ (use
$(|t|-1)/|t|$ through $4/3$, then $1/(\pi |t|)$). Thus all zeros
are in $(-1,1)$. In particular $e_k=1-\mathrm{sign}(k)g(k)\in[0,1]$
for nonzero integers. Period one gives

$$
 d=1+2E-\sum_{k\ne0}e_k^2,\qquad E=\sum e_k.
$$

Thus $E\le0.576$ and $E(2-E)\le0.576$, so $E<0.35$.

For $x>0$ define $T(x)=\int_0^1 t^{x-1}(1-t)/(1+t)\,dt$.
The cardinal expansion with samples $\mathrm{sign}(k)$, zero at zero,
has value $1-(\sin\pi x)T(x)/\pi$. This follows by subtracting the
negative-index terms twice and the zero term once from the constant-one
expansion. Equivalently expand $(1-t)/(1+t)$ geometrically.
For clarity, symmetric partial sums for the sign samples converge
locally uniformly by alternating tails, giving an odd function tending to
the correct limits since $T(x)\le1/x$. They are uniformly bounded on
the line by splitting each half-sum on either side of the nearest
integer and using alternating cancellation. The limit therefore has
the prescribed distributional band. Correct it by subtracting
$\sum_{k\ne0}\mathrm{sign}(k)e_k\operatorname{sinc}(x-k)$.
The result equals $g$ since their difference is in $L^2$ (both differ
from the sign by $L^2$ functions), has this band and vanishes on the
integer lattice.

Where $\sin\pi x<0$, the upper peak bound and its reflected version
for $-g(-x)$ now give, for each $s=\pm1$,

$$
 \sum_{k\ge1}(-1)^k\left(\frac{e_{sk}}{k-x}+
                         \frac{e_{-sk}}{k+x}\right)\ge T(x).
$$

The [weights](code/transition_weights.txt) and
[checker](code/transition_bounds.py) certify the following positive
linear combinations of these inequalities:

$$
 E>0.3095,\qquad E-e_1/2>0.242,\qquad E-e_2/2>0.242 .
$$

Each row gives $1000x$, then five integer weights divided by $1000100$.
Split the first weight equally across signs for the first bound. The
next two pairs are the plus and minus weights for the other two bounds.
The checker compares coefficients individually through $k=79$. For
$k\ge80$ the sum of weights is below 32 and $x<48$, which suffices.
For right sides integrate the first 40 positive terms
$\sum_{j\ge1}((1-t)/2)^j$ against $t^{x-1}$. Reflection covers negative
indices. Finally average the two signs at $x=1.414$. The coefficients
$(-1)^k k/(k^2-x^2)$ are below $1.001$, and below $0.286$ for $k\ge3$.
Since $T(x)>0.2127$,

$$
 \max e_k\le\max\{2(E-0.242),(1.001E-0.2127)/0.715\}.
$$

Consequently $E(2-\max e_k)>0.576$ by checking both concave quadratics
at $0.3095,0.35$. This contradicts the cost identity.

**Upper bound.** Use the odd Beurling interpolant plus a rational
correction. For the two lists $a_k,b_k$ called A and B in the checker set

$$
 g(2x)=\left(\frac{\sin\pi x}{\pi}\right)^2
 \left[\sum_{j\ge1}\left(\frac1{(x-j)^2}-\frac1{(x+j)^2}\right)
 +\frac2x-Q(x)\right],\quad
 Q(x)=\sum_{k=1}^6\left(\frac{a_k}{x(x^2-k^2)}
                   +\frac{b_k x}{(x^2-k^2)^2}\right).
$$

All real poles are removable. The series after multiplication is a
difference of sums of squared sincs, dominated absolutely by one.
The remaining terms are entire of type at most $2\pi$ in $x$ and
bounded on the line, hence the rescaled function has the required band
by Paley–Wiener. Before correction the expression is nonnegative for
$x>0$. The absolute correction is at most $\sum(a_k+b_k)<1$ because
$(\sin\pi x/\pi)^2\le x|x-k|$ and also $\le(x-k)^2$.

Using $\sum_{j\in\mathbb Z}\operatorname{sinc}^2(x-j)=1$, for $x>0$,

$$
 1-g(2x)=(\sin\pi x/\pi)^2[B(x)+Q(x)],\quad
 B(x)=x^{-2}+2\sum_{j\ge1}(x+j)^{-2}-2/x .
$$

Here $B(x)-B(x+1)=1/[x^2(x+1)^2]$ and $B(\infty)=0$.
Telescoping gives $B>0$ and
$1/(3x^3)-1/(15x^5)\le B(x)\le1/(3x^3)$ by comparing the respective
first differences (after clearing denominators the lower comparison
has remainder $-(5x^2+5x+1)$ with denominator $15x^5(x+1)^5$).
For $x>6$ all terms are positive. On $(0,6)$ use eight exact differences
and the lower estimate at $x+8$. Multiply the resulting estimate for
$B+Q$ by $(x+8)^5\prod_{j=-6}^7(x+j)^2$. The checker proves the
polynomial nonnegative on 27 subintervals by mapping each to the
positive half-line and checking coefficient signs. Thus $|g|\le1$
everywhere by continuity and oddness, with integrable deficit by the
cubic tail.

Period one again computes the integral. Besides the unit deficit at zero,
the even positive sites have $g(2k)=1-b_k/4$ through six, then one.
For $x=1/2,3/2,\ldots,79.5$ use eight differences and the upper
estimate at $x+8$ to bound $g(2x)$ from below by positive rationals.
For $x\ge80$, $B(x)+Q(x)\le(1/3+2\sum a_k+4\sum b_k)/x^3$.
Use $1-g^2\le2(1-g)$ and bound the remaining half-integer sum of
$x^{-3}$ by its integral from $79.5$. Including reflection gives the
stated upper bound.

### 3. A volume bound from disjoint sample pairs

Pair the first $2n$ coordinates of $P_m$, with
$n=\lfloor m/2-\sqrt m\rfloor$ for large odd $m$. In pair $j$ write
the two samples as $s_j+d_j,s_j-d_j$, with Jacobian two and
$|s_j|\le1-|d_j|$. At time $2j+1/2$ the coefficient of $s_k$ is

$$
 B^{(m)}_{jk}=D_m(2(j-k)+1/2)+D_m(2(j-k)-1/2),
 \qquad D_m(t)=\frac{\sin\pi t}{m\sin(\pi t/m)} .
$$

Every principal submatrix on $I$ has determinant at least
$\exp(|I|(\Lambda-o(1)))$ uniformly, with
$\Lambda=2G/\pi-(\log 2)/2$. To prove this, replace $D_m$ by sinc.
The resulting Toeplitz kernel is the Fourier coefficient sequence on
$[-1/2,1/2]$ of

$$
 b(u)=\cos(\pi u/2)+\sin(\pi |u|/2).
$$

Indeed fold the integral of $2\cos(\pi \xi)e^{4\pi i(j-k)\xi}$ over
the unit band by $u=2\xi$ modulo one. Thus $b\ge1$. In an orthonormal
eigenbasis of any compression, each eigenvalue is the average of $b$
against the squared modulus of a unit Fourier polynomial. Those squared
moduli sum to $|I|$ pointwise. Jensen therefore gives log determinant
at least $|I|\int\log b=|I|\Lambda$. For the integral use
$b=\sqrt2\cos(\pi/4-\pi|u|/2)$ and
$\int_0^{\pi/4}\log(2\cos x)\,dx=G/2$ by integrating the real part
of the series for $\log(1+r e^{2ix})$ as $r\uparrow1$.

For the replacement error the two sine numerators are opposite.
It is bounded entrywise at lag $l$ by
$C/(m-2|l|-1/2)^2$ by differentiation of
$m^{-1}\csc(\pi t/m)-1/(\pi t)$ (removable at zero and simple poles
at $\pm m$). Absolute row sums are $O(m^{-1/2})$, proving the uniform
claim by eigenvalue perturbation.

Fix the differences and unpaired coordinates. Select
$I=\{j:1-|d_j|>\beta\}$ with $\beta=e^{-\Lambda}$.
Fix all unselected sums as well. The selected midpoint constraints
put the remaining sums in an affine inverse image of a cube, of volume
at most $(2\beta)^{|I|}e^{o(m)}$. Integrating the other sums and then
the differences gives

$$
 |P_m|\le e^{o(m)}2^{m-2n}
 \left(4\int_{-1}^1\min(1-|d|,\beta)\,dd\right)^n
 = e^{o(m)}2^m[1-(1-\beta)^2]^n .
$$

This proves Claim 3. Selection after conditioning is essential since
the full midpoint map alone would discard too much information.

### 4. Gaussian exponents and high peak-to-average ratio

Let $Y(t)=\sum_{k\in\mathbb Z}Z_k\operatorname{sinc}(t-k)$ for
independent standard normals. The series defines a smooth stationary
Gaussian process of covariance sinc by Fourier Parseval (on compact
intervals the series and derivatives converge in mean square in Sobolev
norms by the square-summable tails). Put
$p_T(u)=\Pr(\sup_{[0,T]}|Y|\le u)$,
$B(u)=\lim_{T\to\infty}-T^{-1}\log p_T(u)$ for $u>0$.
This finite continuous exponent follows from Gaussian correlation
and log concavity, as in Feldheim–Feldheim–Mukherjee. Below, Gaussian
correlation means Royen's product lower bound for intersections of
symmetric convex events. Apply it first on finite grids then by
continuity. In particular $B(u)=\inf_{T>0}-T^{-1}\log p_T(u)$.

**Coupling with a period.** Interpolate the same $Z_0,\ldots,Z_{m-1}$
using $D_m$ to get $Y_m$ with whole-period success probability $q_m(u)$.
On $[h,m-h]$ for integers $2\le h<m/2$ the difference and its first
derivative have variance at most $C/h$. Indeed omitted squared sinc
tails, including those of the derivative, sum to $O(1/h)$. For the
shared terms the kernel difference at lag $t$ is $\sin(\pi t)$ times
$m^{-1}\csc(\pi t/m)-1/(\pi t)$, so both difference and derivative
are bounded by $C/(m-|t|)$ in this range. Sum their squares.
Consequently the probability of discrepancy above $\eta$ in supremum
norm on the interior is at most

$$
 b_m=Cm\exp(-c_0 h\eta^2).
$$

Indeed on a unit interval bound the supremum by the absolute left
value plus the integral of the absolute derivative. Jensen applied
to the exponential of a small constant times $h$ times the square
of the latter integral bounds its expectation by a constant via the
pointwise Gaussian variance estimate.

At fixed $u$, the probability $Y_m$ obeys the threshold on a unit
interval is bounded below uniformly for large $m$ by some $a(u)>0$
by this coupling, stationarity and $p_1(u/2)>0$. For $0<\eta<u$,
Gaussian correlation gives

$$
 p_m(u-\eta)(1-b_m)a(u)^{2h}\le q_m(u),\qquad
 q_m(u)(1-b_m)\le p_{m-2h}(u+\eta).
$$

For the first inequality, the intersection controls the line, discrepancy, and the periodic
boundary strips. The second controls the periodic process and discrepancy.
Taking $h=\lfloor\sqrt m\rfloor$, then $\eta\downarrow0$, proves
$-m^{-1}\log q_m(u)\to B(u)$. In particular

$$
 B(u)=-\log u+\tfrac12\log(2\pi)-v+O(u^2)\quad(u\downarrow0)
$$

by integrating the Gaussian density over $uP_m$ inside the cube.
For the flat spectrum of variance $1/u^2$ in Gemini Claim 3(d), the
limiting root $\theta e^{(1-\theta^2)/2}=e^{-B(u)}$ therefore satisfies
$\theta^2/u^2\to\gamma$ as $u\downarrow0$. Every block bound in that
claim is at most $\gamma$, so taking the supremum over spectra at each
length and then sending length to infinity proves the asserted exactness.

**Large levels.** We next prove $B(u)\sim e^{-u^2/2}/\sqrt3$.
For fixed $T$, Pickands' theorem with
$1-\operatorname{sinc}t\sim\pi^2t^2/6$ and $H_2=1/\sqrt\pi$
gives one-sided exceedance probability asymptotic to
$T e^{-u^2/2}/(2\sqrt3)$. The intersection of the two signs is
exponentially smaller. Indeed an average of two oppositely signed values
would exceed $u$, and the maximum variance of those averages is strictly
below one since $\inf\operatorname{sinc}>-1$. Apply Borell–TIS to this
continuous Gaussian field on the square. Thus the infimum formula for
$B$ gives the desired upper estimate.

For a matching lower estimate take odd $m\sim u^{12}$, $h=\lceil u^8\rceil$,
$\eta=u^{-2}$. Use the same coupling on each of $N$ successive blocks
of length $m$ with the line process. The cyclic copies are independent
because the sample sets are disjoint. Let $Q$ be the single cyclic
success probability on its interior at $u+\eta$. By Gaussian correlation
between the full line event on $[0,Nm]$ and all discrepancy events,

$$
 p_{Nm}(u)(1-b_m)^N\le Q^N,\qquad
 B(u)\ge m^{-1}(1-Q+\log(1-b_m)).
$$

Here $b_m=O(m e^{-c_0 u^4})$. Also
$1-Q\ge 1-p_{m-2h}(u+2\eta)-b_m$ by the same coupling.
Pack the interior with intervals of fixed length $T$ separated by one.
Two distinct interval exceedances have joint probability at most
$4\exp(-(u-O_T(1))^2/(1+1/\pi))$ for large $u$. For each sign pair
use Borell–TIS on the average as above, since the absolute correlation
at separation at least one is at most $1/\pi$ and the expected supremum
is bounded by the sum of the two expected absolute suprema. There are
only polynomially many pairs. Bonferroni and the fixed-interval estimate
therefore give $\liminf e^{u^2/2}B(u)\ge T/((T+1)\sqrt3)$, since
$u\eta\to0$. Let $T\to\infty$.

**Energy constraint.** Use the Legendre formula of Gemini Claim 4(b)
for the extra total-energy bound per waveform. To clarify the period
limit in that attempt's Claim 4(a), the lower construction there gives
large odd multiples $bm$ of each fixed odd $m$. For any larger odd
$M$ take the greatest such multiple below or equal to $M$ and stretch
the periodic polynomial to period $M$. This preserves average power
and peak, and in orthonormal sample coordinates is an isometric embedding
times $\sqrt{M/(bm)}$ by Parseval. Mutual information cannot decrease
under this gain, and $bm/M\to1$ at fixed $m$. For a finite train in
the nonperiodic construction, omit weights outside the train, so the
sum of weights is at most one. Integrating the squared signal over the
line then costs at most the sum of the weighted single-block energies
by Jensen, and leakage past both outer ends is bounded by the first
absolute moment of the smoothing kernel times the dilation, independently
of train length.

In that formula put $\lambda=u^2/2$. The limiting normalized log
integral of $\exp(-\lambda\|x\|^2)$ over $P_m$ is
$\log(\sqrt{2\pi}/u)-B(u)$ by the cyclic identity.
Subtracting the unconstrained Gaussian entropy gives

$$
 -\tfrac12\log(r\gamma(1/r))
 =\sup_{u>0}\left[B(u)-\tfrac12(z-1-\log z)\right],
 \qquad z=u^2/r .
$$

The endpoint $\lambda=0$ is included by continuity of the log integral
per coordinate at zero (uniform Lipschitz bound one).
The value at $u=\sqrt r$ is $B(\sqrt r)>0$. Any competing positive
value must have $u\to\infty$ as $r\to\infty$, since $B(u)+\log u$
is bounded above on bounded intervals. Hence the penalty tends to zero
and $z\to1$. Its quadratic growth near one then gives
$|z-1|=O(\sqrt{B(u)})$, so $r|z-1|\to0$ exponentially. Thus
$B(u)\sim B(\sqrt r)$ along every such sequence. This proves Claim 4.

## Verification

Run from the root with ordinary Python 3 and assertions enabled.

```sh
python3 attempts/bandlimited-peak-limited-awgn/code/transition_bounds.py
```

The three nonnegative weight tests and the 27 polynomial subintervals
use integers and fractions only. The decimal constants use the alternating
Machin and Catalan series, the atanh series for $\log(2)/2$ and positive
Taylor lower sums for exponentials. The weights were found by floating
linear programming and the six correction pairs by searching a finite
rational-function family. Only the recorded witnesses enter the proof.
This checks the finite inequalities, not the analytic arguments.
The catalog has no paired Lean statement yet. These results are unreviewed.

## Dead ends

A product of scalar optimal priors fails by the finite forbidden pattern
in Claim 1. A single deterministic alignment for the independent signs
in the low-SNR construction gives covariance blocks of ones and squared
trace per site about $L$ instead of $2L/3$. Randomizing only one phase
for the entire code can convey only a negligible rate when the phase
takes finitely many values, so the proof refreshes it independently on
blocks whose length is fixed before the duration limit. For the Gaussian
comparison, additive probability errors at fixed level would overwhelm
the exponentially small success probability. Gaussian correlation turns
the discrepancy estimates into multiplicative bounds. I do not have an
exact minimizer for $D$, an exact evaluation of $\gamma$, or an explicit
capacity curve at intermediate SNR.

## References

- Both earlier attempts are linked above. The first supplies the operational
  reduction, the second the power-constrained duality and the question
  about Gaussian blocks.
- M. Peleg and S. Shamai, [Entropy 2024](https://www.mdpi.com/1099-4300/26/12/1049)
  and [Entropy 2025](https://www.mdpi.com/1099-4300/27/12/1192), especially
  §3.2, Conjecture 1 and §3.3. Their numerical $0.1785$ is still below
  the rigorous upper bound here. I found no low-SNR coefficient there.
  The [Tzachy et al. abstract](https://cris.technion.ac.il/en/publications/upper-bounding-the-capacity-of-bandlimited-awgn-channels-with-pea/)
  treats a peak constraint on the input to a filter.
- Y. Wang, J. Zhou and W. Zhang, [ITW 2018 author version](https://arxiv.org/pdf/1805.11898),
  Proposition 2 gives convergence of pulse-based lower factors to one
  at large PAPR. The asymptotic equivalent here concerns the optimum
  in the high-SNR limit.
- [Feldheim, Feldheim and Mukherjee](https://u.cs.biu.ac.il/~feldhen/Papers/FFM.pdf),
  Theorems 2–5 and Corollaries 2.4–2.5 for stationary ball exponents.
  Their fixed-measure results do not directly identify a simultaneous
  limit with discrete spectrum and observation length equal to its period.
  See also [Latała and Matlak on Royen's inequality](https://arxiv.org/abs/1512.08776)
  and [Albin and Choi](https://publications.lib.chalmers.se/records/fulltext/local_138459.pdf),
  (1)–(2) and the value of $H_2$ on p. 340.
- For the classical odd sign interpolant see Vaaler, “Some extremal
  functions in Fourier analysis,” Bull. Amer. Math. Soc., 1985.
  Its needed properties are derived above. Other standard results used
  are Fejér–Riesz factorization, Paley–Wiener, Gaussian concentration
  in the Borell–TIS form and Fourier sampling.
- Novelty searches included “bandlimited peak limited Gaussian capacity
  low SNR second order”, “PAPR wideband slope”, “bandlimited sign
  function transition extremal Beurling”, “Peleg Shamai 0.1785 volume
  2026” and “ball exponent high threshold stationary Gaussian sinc”.
  I did not locate the transition variational law, the selected-pair
  determinant bound or the stated PAPR equivalent in these sources.
  This is not an exhaustive priority claim.
