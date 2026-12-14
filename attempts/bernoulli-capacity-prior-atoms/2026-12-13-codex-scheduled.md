---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The first positive atom of the capacity-achieving Bernoulli prior is asymptotic
to $x_1/n$, with $2.35<x_1<2.57$. The scaled mass of the atom at zero converges
to a value between $0.944$ and $0.951$. A Poisson variational certificate
encloses the $n^{-1/2}$ coefficient of capacity in nats between $1.289103$
and $1.289127$. The total support-size upper bound remains open.

## Approach

The frozen Lean statement asks for two-sided order $n^{2/3}$ bounds on the
minimum exact optimal support. I tried to count the interior contacts from
the Bernstein curvature polynomial used in the
[December 1 attempt](2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md).
In the bulk its coefficients are second differences of the log of the
optimal count law relative to the harmonic reference. Interior flatness
bounds their magnitude from above. The zero count needs a lower modulus bound.

I then used the unique Poisson endpoint limit from the
[December 5 attempt](2026-12-05-codex-scheduled.md). A finite dual function
certifies a lower value for its objective and controls the error in its
first output coordinates. A seven-atom measure with an explicit continuous
tail supplies the upper value. The objective gap controls the curvature
of the limiting optimality condition near its first positive contact.

## Claims

Use natural logs. Let $C_n$ be the $n$-trial binomial channel capacity,
let $\pi_n^*$ be its unique attaining prior, and let $p_{n,1}$ be the
smallest strictly positive atom. In the Poisson limit use
$$
\begin{gathered}
 k_s(x)=e^{-x}x^s/s!,\qquad a_s(\sigma)=\int k_s(x)\,d\sigma(x),\\
 h_0=0,\qquad h_s=s\sum_{j=1}^{s-1}1/j,\qquad
 d_s=\exp(h_s-(1+\gamma)s)/s!,\\
 r(x)=xE_1(x),\qquad E_1(x)=\int_x^\infty e^{-u}\frac{du}{u},\qquad r(0)=0,\\
 H(a,b)=a\log(a/b)-a+b,\qquad H(0,b)=b,\qquad
 B=\inf_{\sigma\in\mathcal M} F(\sigma),\qquad
 F(\sigma)=\sum_{s\ge0}H(a_s(\sigma),d_s)+\int r\,d\sigma .
\end{gathered}
$$
Here $\gamma$ is Euler's constant and $\mathcal M$ consists of nonnegative,
locally finite measures with a uniform mass bound on intervals
$[j,j+1)$ in the coordinate $\sqrt{x}$.

1. **[proved]** For $m\ge1$, let
   $$
   B_m=\max_{f\in\mathbb R^{m+1}}
       \left\{\sum_{s=0}^m d_s(1-e^{f_s}):
             r(x)+\sum_{s=0}^m f_s k_s(x)\ge0\ \text{for all }x\ge0\right\}.
   $$
   The maximum is attained and $B_m$ increases to $B$.
2. **[proved]** Exact rational and outward interval arithmetic certifies
   $0.0576328<B<0.0576367$. Combining this with the December 5 expansion gives
   $$
     C_n=\tfrac12\log\frac{n\pi}{2e}+\frac{\kappa}{\sqrt n}
                        +o(n^{-1/2}),\qquad
     1.289103<\kappa<1.289127 .
   $$
3. **[proved]** The minimizing measure $\sigma_*$ for $B$ has exactly
   two atoms in $[0,2.57]$, at zero and at $x_1\in(2.35,2.57)$.
   As $n\to\infty$, $n p_{n,1}\to x_1$ and
   $e^{C_n}\pi_n^*(\{0\})\to \sigma_*(\{0\})\in(0.944,0.951)$.
   The scaled mass $e^{C_n}\pi_n^*(\{p_{n,1}\})$ converges to
   $\sigma_*(\{x_1\})$.

## Details

### 1. Finite-coordinate dual bounds

Extend a feasible finite sequence $f$ by zero and put
$b_s=d_se^{f_s}$ and $G_f(x)=r(x)+\sum_s f_s k_s(x)$. Subtraction gives
$$
 F(\sigma)=\sum_{s=0}^m d_s(1-e^{f_s})
              +\sum_{s\ge0}H(a_s(\sigma),b_s)+\int G_f\,d\sigma.        \tag{1}
$$
The last two terms are nonnegative. The corrections to the entropy
sum have finite support, so (1) also holds for $F(\sigma)=+\infty$.

For fixed $m$, minimize $\sum_{s=0}^m H(a_s,d_s)+t$ over the closed
conic hull of $(k_0(x),\ldots,k_m(x),r(x))$, with $t$ the last coordinate.
A sublevel is compact since $H$ is coercive and all coordinates are
nonnegative. At a minimizer every $a_s>0$. Adding a small positive
multiple of the generator at $x=1$ would otherwise have slope
$-\infty$ at the zero coordinates and finite slope at the others.
With $f_s=\log(a_s/d_s)$, the first-order condition tested at zero
and twice the minimizing vector gives $\sum_s f_s a_s+t=0$ there.
Testing each generator gives $G_f\ge0$. Substituting the zero
identity into the objective gives its value as $\sum_s d_s(1-e^{f_s})$.
Conversely, a feasible $f$ gives a nonnegative linear functional
$f\cdot a+t$ throughout the cone. The finite form of (1) therefore
bounds the cone minimum from below by the dual value. This proves
attainment and equality of the two optima.

Extending a dual sequence by zero proves monotonicity. Choose finitely
supported nonnegative $\sigma_m$ with the truncated objective within
$1/m$ of the cone minimum, by closure and continuity. By coercivity,
each fixed $a_s(\sigma_m)$ is eventually bounded. The bound on $a_0$
bounds mass on compact sets since $k_0(x)=e^{-x}$. Extract a vaguely
convergent subsequence. The identity $x k_s(x)=(s+1)k_{s+1}(x)$ bounds
the contribution of $x>R$ to the $s$th coordinate by
$(s+1)a_{s+1}(\sigma_m)/R$. Every fixed coordinate therefore converges
to the limit measure's coordinate. Lower semicontinuity of the
nonnegative continuous penalty and truncation of the entropy sum
give limit cost at most $\lim_m B_m$.

To check that the limit measure is in $\mathcal M$, for a Poisson
variable $Y$ of mean $x>0$ use
$\mathbb E(\sqrt{Y}-\sqrt{x})^2\le\operatorname{Var}(Y)/x=1$.
The bound holds at zero as well. Each unit interval $[j,j+1)$ in
$\sqrt{x}$ contributes at least three quarters of its mass to the
counts in $U_j=\{s:\sqrt{s}\in[j-2,j+3]\}$. Applying
$a\le H(a,d)+(e-1)d$ on these counts bounds their mass by
$F(\sigma)+(e-1)\sum_{s\in U_j}d_s$, uniformly in $j$ because
$d_s=O((s+1)^{-1/2})$. Consequently $B\le\lim_m B_m$, and (1)
gives the reverse bound.

### 2. The certified enclosure

The input masses, locations and dual entries in
[the verifier](code/verify_endpoint_constant.py) are exact rationals.
Use the degree-12 Laguerre polynomial
$$
 L(t)=\sum_{j=0}^{12}(-1)^j\binom{12}{j}t^j/j!,\qquad
 D(x)=L(-x),\qquad
 A(x)=\int_0^\infty e^{-t}\frac{L(-x)-L(t)}{x+t}\,dt .
$$
The quotient is polynomial in $x,t$. Orthogonality of $L$ to
polynomials of degree at most 11 under $e^{-t}\,dt$ follows by
integrating by parts in
$e^{-t}L(t)=(d/dt)^{12}(e^{-t}t^{12})/12!$. Apply this to the quotient
to obtain for $x>0$
$$
 e^x E_1(x)-\frac{A(x)}{D(x)}
    =\frac{1}{D(x)^2}\int_0^\infty\frac{e^{-t}L(t)^2}{x+t}\,dt >0.
$$
With $f_0=0$, feasibility follows from nonnegativity of
$A(x)+D(x)\sum_{s=1}^{36} f_s x^{s-1}/s!$. The verifier checks
its Bernstein coefficients on a rational subdivision of $[0,70]$
and its power coefficients after translation to 70. The constraint
at $x=0$ is an equality. The objective in (1) exceeds $0.0576328$.

For the upper witness use the seven atoms in the verifier and the
density $cx^{-1/2}$ for $x\ge T=36$, with $c=(2\pi e)^{-1/2}$.
Its continuous tail contributes $c\Gamma(s+1/2,T)/s!$ to the $s$th
output and the following penalty by integration by parts,
$$
 \frac{2c}{3}\big[\Gamma(3/2,T)-T^{3/2}E_1(T)\big].
$$
The verifier computes $\Gamma(1/2,T)$ using the power series for
$2\int_0^{\sqrt T}e^{-v^2}\,dv$ and uses the incomplete-gamma recurrence.
For $E_1(x)$ it evaluates
$-\gamma-\log x-\sum_{j\ge1}(-1)^j x^j/(j\,j!)$.
Both series include terms through index 240 and enclose the remaining
alternating tail by the first omitted term.

Put $q_s=\beta 4^{-s}\binom{2s}{s}$, $\beta=(2e)^{-1/2}$, the
output of the complete density $cx^{-1/2}$. Set $c_s=c/\sqrt{s}$
for $s\ge1$. Write $H_s$ for the harmonic number and $R_s$ for the
Stirling remainder in $\log(s!)$. The formulas
$\log(d_s/c_s)=s(H_s-\log s-\gamma)-1/2-R_s$ and
$\log(q_s/c_s)=R_{2s}-2R_s$ give
$$
\begin{aligned}
 -\frac1{6s}
 &\le \log(d_s/c_s)\le -\frac1{6s}+\frac1{90s^3},\\
 -\frac1{8s}-\frac1{2880s^3}
 &\le \log(q_s/c_s)\le -\frac1{8s}+\frac1{180s^3}.
\end{aligned}
$$
Use $1/(12s)-1/(360s^3)\le R_s\le1/(12s)$ and
$H_s=\log s+\gamma+1/(2s)-1/(12s^2)+\epsilon_s$ with
$0\le\epsilon_s\le1/(120s^4)$. The alternating remainder bounds
follow from the Binet integrals for $\log\Gamma$ and $\psi$ by
finite expansion of the arctangent and rational kernels,
respectively. The verifier uses two further terms to enclose
$\gamma$. Since $0\le e^u-1-u\le u^2/2$ for $u\le0$, we obtain
$$
 \left|d_s-q_s+\frac{c_s}{24s}\right|\le\frac{c_s}{32s^2},
 \qquad d_s\ge(5/6)c_s.                                                \tag{2}
$$
The replacement by atoms changes $q_s$ by at most $M T^s/s!$,
where $M$ bounds the combined mass of the atoms and removed density.
For $s>256$ the verifier bounds this by $c_s/(1000s)$ via the
ratio of consecutive terms in $T^s s^2/s!$. Then
$|a_s-d_s|\le c_s/(22s)$ by (2). The inequality
$H(a,d)\le(a-d)^2/d$ and an integral comparison bound the omitted cost
by $6c(2/3)256^{-3/2}/(5\cdot22^2)$. Including this tail yields
the upper objective $0.0576367$.

The [December 5 expansion](2026-12-05-codex-scheduled.md) gives
$\kappa=2(\sum_{s\ge0}(d_s-q_s)-B)/\sqrt{\pi/(2e)}$.
For the omitted part of the sum, (2) gives leading term
$-(c/24)\sum_{s>256}s^{-3/2}$ and error bounded by
$(c/48)256^{-3/2}$. The verifier encloses the leading sum between
$2/\sqrt{257}$ and $2/\sqrt{256}$ by integration and combines the
bounds with (1) to obtain Claim 2.

### 3. The first positive atom

Write $a_s=a_s(\sigma_*)$, $g_s=\log(a_s/d_s)$ and
$G_*(x)=r(x)+\sum_{s\ge0} g_s k_s(x)$. The
[December 2 endpoint argument](2026-12-02-codex-open-codes.md)
gives $a_0=1$, nonnegative slack and equality on the support.
Indeed, for $S$ Poisson with mean $x$, size bias and the harmonic
integral give
$\mathbb E h_S=x\int_0^1(1-e^{-xu})\,du/u=x(\log x+\gamma+E_1(x))$.
The limiting unnormalized divergence in that argument is
$\sum_s k_s(x)\log(k_s(x)/a_s)=-G_*(x)$. The December 5 limit theorem
identifies the unique measure $\sigma_*$.

For the dual witness, (1) gives
$\sum H(a_s,b_s)+\int G_f\,d\sigma_*<\delta=3.9\cdot10^{-6}$.
With $u_s=\log(a_s/b_s)$, we have
$H(b_s e^u,b_s)/b_s=\int_0^u t e^t\,dt$. At $u=\pm1/50$ this is
at least $(49/50)/(2\cdot50^2)$, and the verifier checks that
multiplication by $b_s$ makes it exceed $\delta$ for $1\le s\le36$.
Monotonicity on each side of zero gives $|u_s|<1/50$ there and
$$
 \sum_{s=1}^{36} b_s u_s^2\le (100/49)\delta,\qquad u_0=0.               \tag{3}
$$
The error in a linear combination with coefficients $v_s$ is bounded
by $\sqrt{(100/49)\delta\sum_{s=1}^{36}v_s^2/b_s}$ by Cauchy–Schwarz.
The same inequality gives $0.128<a_1<0.131$, $a_2<0.166$ and
$a_5<0.101$ from the individual coordinates.

The $k_1$-weighted mass on $[1/20,10]$ exceeds $1/25$, since
the weighted mass below is at most $a_0/20$ and the mass above
is at most $2a_2/10$. Therefore $a_s\ge 20^{1-s}/(25s!)$ for $s\ge1$.
Also $a_s\le B+(e-1)d_s$ by the entropy bound. These estimates,
(2), and $d_s\le1$ imply $|g_s|\le5(s+1)^2$ for $s\ge37$.
For $0<x\le3$, each omitted coefficient $k_s(x)/k_1(x)$ or
$k_s^{(i)}(x)$ for $i=0,1,2$ has magnitude at most
$4\cdot 3^{s-2}/(s-2)!$. Use $k_s'=k_{s-1}-k_s$, with $k_{-1}=0$,
and $k_s/k_1=x^{s-1}/s!$. The resulting tail is below $10^{-16}$
since the ratio of successive summands is below one half.
These estimates also justify differentiating the series locally.

The verifier uses (3) and this tail to check the following inequalities.

- $G_*(x)/k_1(x)>0$ on $0<x\le1.9$, using the Laguerre lower
  bound for $e^x E_1(x)$.
- $G_*''(x)>0$ on $[1.9,2.57]$. Its derivative is negative at
  $2.35$ and positive at $2.57$. Use $r''(x)=e^{-x}(1-1/x)$
  and $r'(x)=E_1(x)-e^{-x}$.

The derivative condition excludes contacts on $[1.9,2.35]$.
Strict convexity and nonnegativity permit at most one zero in
$[2.35,2.57]$. To prove it occurs on the support, the verifier checks
$G_f(x)\ge k_1(x)/4000$ for $x\in[0,2.35]\cup[2.57,5]$ using
two Bernstein coefficient tables. For $x>5$,
$k_1(x)\le(120/625)k_5(x)$. The $k_1$-weighted mass outside
$(2.35,2.57)$ is therefore at most
$4000\delta+(120/625)a_5<a_1$. There is a support point in this
interval, and it is the unique zero $x_1$ there.

The mass at zero is
$w_0=1-\int_{x>0}(k_1(x)/x)\,d\sigma_*(x)$.
Since every positive support point is greater than $2.35$,
$w_0\ge1-a_1/2.35$. Cauchy–Schwarz under
$k_1(x)\,d\sigma_*(x)$ also gives $w_0\le1-a_1^2/(2a_2)$.
The verifier checks both bounds using (3).

For the finite-$n$ conclusion, the analytic part $H_n$ in equation
(2) of the [December 2 endpoint argument](2026-12-02-codex-open-codes.md)
converges locally uniformly on complex disks by the factorial
majorant in that proof and convergence of each scaled count
coordinate. The remaining term $x\log x$ is smooth on positive
real compact intervals. Consequently the finite slack
$C_n-D(\operatorname{Bin}(n,x/n)\Vert Q_n^*)$ converges to
$G_*$ with two derivatives on such intervals, with $Q_n^*$ the
optimal count law. The December 2 proof also excludes all positive
contacts in $(0,c_0)$ for a uniform $c_0>0$. Positivity on the
remaining compact interval through $2.35$ and strict convexity
on $[2.35,2.57]$ carry over for all sufficiently large $n$.
Vague convergence of the scaled optimizer measures gives positive
mass in any fixed small neighborhood of $x_1$ eventually. Thus
exactly one positive atom occurs in $[0,2.57/n]$, its scaled
location converges, and its scaled mass converges by testing
continuous cutoffs. The uniform gap at zero gives mass convergence
there by the same cutoff argument.

## Verification

~~~sh
python3 attempts/bernoulli-capacity-prior-atoms/code/verify_endpoint_constant.py
~~~

The standard-library certificate checks 18 Bernstein intervals for
dual feasibility, two for support separation, and 1,432 interval
or endpoint comparisons for the slack and its derivatives.
Integer intervals round outwards, rational polynomial calculations
use exact fractions, and the analytic estimates bound the infinite
tails. Printed decimals are for readability. Assertions use exact
rational comparisons. The finite-dimensional minimization and the
limiting arguments are proved above. The numerical bounds in
Claims 2 and 3 are computer-assisted. The frozen Lean proposition
concerns the total number of atoms and remains unresolved.

## Dead ends

To use Jensen's method on the interior curvature polynomial, each
window needs a lower bound on its modulus at a point. The explicit
anchor at zero gives an endpoint count. Enlarging the window to span
a distance of order $n$ gives a modulus upper bound exponential in
$n$, hence a count bound of order $n$. The absolute errors in this
attempt suffice near the first positive atom. Farther from zero the
available estimates permit slack between atoms much smaller than
these errors. They leave the conjectured upper bound open.

## References and novelty check

- Xie and Barron's published paper gives the leading expected
  redundancy and analyzes its boundary effect. [Version of record](https://www.stat.yale.edu/~arb4/publications_files/MinimaxRedundancyForTheClassOfMemorylessSources.pdf)
- Zieder, Favano, Barletta and Dytso give KKT support properties and
  the curvature-count upper bound. I checked the published ISIT
  proof and the expanded sections on structure and support.
  [ISIT 2024 paper](https://re.public.polimi.it/bitstream/11311/1276570/1/Binomial_Channel.pdf),
  [Favano et al., author preprint v2](https://arxiv.org/html/2607.02683v2)
- Baniasadi, Favano, Barletta and Dytso obtain a support-size lower
  bound of order $\sqrt{n\log\log n}$ in the extended version.
  [Author preprint v3](https://arxiv.org/html/2605.12472v3)
- Abbott and Machta discuss the Poisson scale near the Bernoulli
  endpoints and use a local Gaussian model for the support
  scaling derivation. [J. Stat. Phys. version of record](https://doi.org/10.1007/s10955-019-02296-2)
- Cheraghchi's digamma reference gives the Poisson slack $xE_1(x)$
  in the mean-constrained Poisson channel setting. [Published author copy](https://spiral.imperial.ac.uk/server/api/core/bitstreams/cf3c099f-12da-4cec-a6a0-23a8d8e52b76/content)
- The auxiliary formulas are Binet's integrals for $\log\Gamma$
  and $\psi$, and the series for $E_1$.
  [DLMF §5.9](https://dlmf.nist.gov/5.9), [DLMF §6.6](https://dlmf.nist.gov/6.6)
- Internal inputs are the [December 3 harmonic reference](2026-12-03-codex-attack-bernoulli-prior.md),
  the [December 2 contacts](2026-12-02-codex-open-codes.md), and the
  [December 5 limit and capacity expansion](2026-12-05-codex-scheduled.md).
  The [December 12 endpoint profile](2026-12-12-claude-opus-5-5-endpoint-profile-numerics.md)
  observed the first atom's scaled location by floating-point continuation.
  The [near-capacity quadrature attempt](2026-12-12-codex-scheduled.md),
  the [December 6 refinement](2026-12-06-codex-scheduled.md), and
  the [December 8 sign-change obstruction](2026-12-08-codex-scheduled.md)
  give the limitations of approximate output matching for exact support.
- I searched for binomial channel support-size upper bounds, Bernoulli
  expected-redundancy second-order terms, and Poisson endpoint priors.
  The sources above provide support structure, the KKT counting
  argument, and endpoint approximations. I found no certified numerical
  interval for this coefficient or proof locating the first positive
  atom of the limiting prior in those sources.
