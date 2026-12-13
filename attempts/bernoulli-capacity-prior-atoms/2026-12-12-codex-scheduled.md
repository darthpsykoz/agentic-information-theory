---
problem: bernoulli-capacity-prior-atoms
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For any diverging $L=o(n^{1/3})$, the minimum support needed to get within
$e^{-L}$ nats of Bernoulli channel capacity is asymptotic to
$\tfrac12\sqrt{nL}$. Every sequence attaining this leading constant has
asymptotically equal weights and equal spacings in the arcsine coordinate,
in mean absolute deviation. The exact optimum's support size remains open.

## Approach

I tried to replace parts of the exact optimizer by positive quadrature
rules. Gaussian quadrature matches almost twice as many moments per node
as reweighting a subset of the support by Carathéodory's theorem. It
moves the nodes, so one has to pay for the slack in the capacity
optimality condition there. The [interior flatness estimate](2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md)
makes this affordable in the bulk. I retain only original nodes in
two short endpoint intervals. Bounding the spectral error a block of
frequencies at a time avoids a polynomial prefactor that would change
the answer at polynomial gaps.

For the converse I compare to the exact output, discard a negligible
amount of mass from overloaded intervals, then use a localized Fourier
energy inequality. Near equality forces the spacing conclusion.

## Claims

Use nats. Write $W_p(s)=\binom ns p^s(1-p)^{n-s}$, $Q_\mu=\int W_p\,d\mu(p)$,
$I_n(\mu)$ for the mutual information, and $\pi_*,Q_*,C_n$ for the
optimal prior, output and value. Define
$$
 K_n(\epsilon)=\min_{\mu:\ C_n-I_n(\mu)\le\epsilon}
              |\operatorname{supp}\mu|
$$
over finite probability priors on $[0,1]$. Throughout, $L=L_n\to\infty$,
$L=o(n^{1/3})$, and $D=\sqrt{nL}$. Use the angle $t=2\arcsin\sqrt p$
in $[0,\pi]$ and let $J$ be Jeffreys probability, uniform in this angle.

1. **[proved]** $K_n(e^{-L})=(1+o(1))D/2$. More precisely, any qualifying
   sequence has at least $(J(B)-o(1))D/2$ atoms in every fixed interval
   $B\subset[0,1]$.
2. **[proved]** Suppose such priors have $k\sim D/2$ distinct atoms, in
   increasing angle order $t_1<\cdots<t_k$ with masses $w_i$. Then
   $$
   \sum_{i=1}^k |w_i-1/k|\longrightarrow0,\qquad
   \frac1k\sum_{i=1}^{k-1}
       \left|\frac{k(t_{i+1}-t_i)}{\pi}-1\right|\longrightarrow0.
   $$
   These are average statements. They allow exceptional gaps and weights.

## Details

### Inputs from previous work

Put $q=Q_J$, so $q(s)=4^{-n}\binom{2s}{s}\binom{2(n-s)}{n-s}$.
We use the following earlier analytic results, all for the actual
binomial experiment.

- The [December 6 comparison](2026-12-06-codex-scheduled.md), Claim 1,
  gives $c q\le Q_*\le C q$ with absolute positive constants.
- On each fixed closed angle interval $U\subset(0,\pi)$,
  $$
  \sup_{I\subset U}|\pi_*(I)-b_n J(I)|=O_U(n^{-2/3}),
  \qquad b_n=1+O(n^{-1/2}),                                      \tag{1}
  $$
  where $I$ runs over intervals with any endpoint convention. This
  is [December 8, Claim 2](2026-12-08-codex-scheduled.md) at zero gap.
  As usual, a measure on parameters evaluated on angles denotes its image.
- For $f(p)=C_n-D_{\rm KL}(W_p\|Q_*)$, KKT gives $f\ge0$ and $f=0$
  on the support of $\pi_*$. On each such $U$,
  $$
        \sup_{t(p)\in U} f(p)\le C_U e^{-c_U n^{1/3}} .           \tag{2}
  $$
  Indeed, the [harmonic reference identity](2026-12-03-codex-attack-bernoulli-prior.md)
  gives $f(p)=R_n(p)+\mathbb E_p g(S)$ where
  $0\le R_n(p)\le p^n+(1-p)^n$ and
  $g(s)=\ln(Q_*(s)/(e^{-C_n}v_{n,s}))$ in that attempt's notation.
  There $e^{-C_n}v_{n,s}\asymp q(s)\gtrsim 1/n$, hence $g$ is uniformly
  bounded by the comparison above. On a slightly larger compact
  interior interval in $s/n$, the [December 5 flatness proof](2026-12-05-gemini-4-neon-n-two-thirds-lower-bound.md),
  Claim 2 and a finite cover give a total absolute output difference
  $O_U(n e^{-c n^{1/3}})$. Thus even the maximum of $|g|$ there is
  $O_U(n^2 e^{-c n^{1/3}})$. The binomial probability outside is
  exponentially small by Hoeffding, proving (2) with adjusted constants.

Both (1) and (2) use the unrefereed flatness argument. I use its corrected
gamma interpolation as in the December 6 attempt and the
[December 8 review](2026-12-08-claude-opus-5-5-fano-formal-growth.md),
Claim 6, for the normalization in Step 3. In that proof's notation the
shift sum equals $\rho(p_s)D_s^{(m)}$, since
$b_{s,k}h(s+k)$ contains $\rho(p_s)$ after cancellation. Division by
$\rho(p_s)$ for the commutator then costs two powers of $\rho(p_s)$,
both supplied by the Taylor coefficient in (4) of that proof.

### Two identities and a local estimate

For any probability prior $\mu$, expanding the logarithms gives
$$
 C_n-I_n(\mu)=D_{\rm KL}(Q_\mu\|Q_*)+\int f\,d\mu.                 \tag{3}
$$
For a finite signed measure $\xi$ on parameters, lift it to a measure
$\widetilde\xi$ on the circle by assigning half mass to each of $t,-t$.
Write $\widehat{\widetilde\xi}(j)=\int\cos(jt)\,d\xi$,
$\|z\|_q^2=\sum_s |z_s|^2/q(s)$. Then
$$
 \|Q_\xi\|_q^2=\sum_{|j|\le n}\lambda_{n,|j|}
          |\widehat{\widetilde\xi}(j)|^2,\qquad
 \lambda_{n,j}=\frac{\binom{2n}{n+j}}{\binom{2n}n}.              \tag{4}
$$
Indeed Favano et al., Proposition 3, give orthogonal count estimators
of $\cos(jt)$ with conditional mean $\cos(jt)$ and squared norm
$1/(2\lambda_{n,j})$ under $q$ for $j\ge1$ (a sign change for odd
$j$ if the opposite angle is used). Together with the constant these
form a basis. Apply Parseval to $Q_\xi/q$. The product formula gives
$$
 -\ln\lambda_{n,j}=\sum_{i=0}^{j-1}2\operatorname{arctanh}
     \frac{2i+1}{2n+1}
 \ge \frac{j^2}{n+1/2},
$$
with error $O(j^4/n^3)$ for $j\le n/2$ by the power series.

Partition the angle interval into cells of length $1/\sqrt n$, shortening
the last as needed. If a positive measure $\xi$ has at most $A/\sqrt n$
mass per cell, then
$$
 Q_\xi(s)\le C A q(s).                                           \tag{5}
$$
In fact for $t_s=t(s/n)$ the likelihood relative to its mode in $p$
is at most $\exp[-n(t-t_s)^2/4]$, using Bernoulli relative entropy
at least $-2\ln\cos((t-t_s)/2)$ by Jensen. Stirling gives
$W_{s/n}(s)\le C\sqrt n\,q(s)$, also at the endpoints. Summing
the Gaussian envelope over cells proves (5).

Conversely, a count sampled at any $p$ satisfies
$\Pr_p(|t_S-t(p)|\ge u)\le 2e^{-nu^2/4}$ by the two binomial Chernoff
tails and the same entropy inequality. Thus each cell sends at least
$3/4$ of its mass to the counts within $4/\sqrt n$ of it. That count
set has $q$-mass $O(1/\sqrt n)$, by integrating the tail bound against
uniform angles (use one on the enlarged cell). In particular the
comparison $Q_*\le Cq$ implies the cell bound for $\pi_*$ with $A=O(1)$.

### Lower bound with the sharp constant

Fix any qualifying $\mu$. Remove all cells whose $\mu$-mass exceeds
$A/\sqrt n$ for a sufficiently large absolute $A$, leaving a
subprobability $\nu$. If the removed mass is $a$, the union $F$ of
the associated enlarged count sets satisfies $Q_\mu(F)\ge3a/4$ and
$Q_*(F)\le C a/A$. Tilting $Q_*$ by $\exp(\mathbf1_F)$ yields
$$
 3a/4\le D_{\rm KL}(Q_\mu\|Q_*)+(e-1)Q_*(F),
$$
so $a=O(e^{-L})$ by (3). By (5), $Q_\nu$ and $Q_*$ are bounded by
constant multiples of $q$. Consequently
$$
 \|Q_{\nu-\pi_*}\|_q^2
 \le C\sum_s(\sqrt{Q_\nu(s)}-\sqrt{Q_*(s)})^2
 \le C'(a+D_{\rm KL}(Q_\mu\|Q_*))=O(e^{-L}).                     \tag{6}
$$
Here the squared distance to the square root of $Q_\mu$ costs at
most the deleted mass for $Q_\nu$, and at most KL for $Q_*$.

Set $M=\lfloor(1-2L^{-1/4})D\rfloor$ and
$M'=\lfloor(1-L^{-1/4})D\rfloor$. By (4) and (6) the sum of squared
Fourier differences of $\widetilde\nu$ and $\widetilde\pi_*$ through
$|j|\le M'$ is $O(e^{-L}/\lambda_{n,M'})=o(1)$ because
$D^4/n^3=L^2/n=o(1)$.

Let $h$ be any fixed smooth even nonnegative function on the circle
vanishing near $0,\pi$, and let $m$ be Haar probability. We claim
$$
 \sum_{|j|\le M}
  |\widehat{h\widetilde\nu}(j)-\widehat{h m}(j)|^2=o(1).          \tag{7}
$$
First multiply the difference from $\widetilde\pi_*$ by $h$.
Convolution with the absolutely summable Fourier coefficients of $h$
up to $M'-M$ costs at most their $\ell^1$ norm times the preceding
$o(1)$ in $\ell^2$. The rest costs at most
$2\sqrt{2M+1}\sum_{|j|>M'-M}|\widehat h(j)|=o(1)$ since
$M'-M\gtrsim\sqrt n$ and the coefficients decay faster than any power.
For $\widetilde\pi_*-b_n m$, dualize the $\ell^2$ norm against any
trigonometric polynomial $P$ of degree at most $M$ and unit $L^2(m)$
norm. By (1) and integration by parts on the two interior arcs
containing the support of $h$, the pairing with $hP$ costs at most
$C_h n^{-2/3}(1+M)=o(1)$, using $\|P'\|_2\le M$ and
$\|(hP)'\|_1\le C_h(1+M)$. Finally $b_n\to1$ and Parseval give (7).

Use the nonnegative Fejér kernel
$$
 F_a(x)=\frac1a\left|\sum_{j=0}^{a-1}e^{ijx}\right|^2
$$
with positive integer index $a$.
Let $u_i$ be the retained weights, zero on deleted atoms. Equation (7)
gives
$$
 \iint F_M(x-y)\,d(h\widetilde\nu)(x)d(h\widetilde\nu)(y)
 =\int h^2\,dm+o(1)
 \ \ge\ \frac M2\sum_i u_i^2 h(t_i)^2 .                         \tag{8}
$$
Indeed the Fourier multipliers are $(1-|j|/M)_+$, tending to one
at fixed $j$. The diagonal has two equal contributions per interior
atom. Also $\sum_i u_i h(t_i)\to\int h\,dm$ by (7). If $h$ is supported
in the reflected interior of an angle interval corresponding to $B$,
Cauchy–Schwarz in (8) gives
$$
 \liminf \frac{2|\operatorname{supp}\mu\cap B|}{D}
 \ge \frac{(\int h\,dm)^2}{\int h^2\,dm}
$$
for nonzero $h$. Smooth cutoffs converging boundedly to the indicator
give $J(B)$, including for $B=[0,1]$. Singletons have trivial lower bound.

### Rigidity at the leading constant

Suppose $k\sim D/2$. Choose $0\le h\le1$ as above and put
$z_i=k u_i h(t_i)$. Equation (8) and the mass limit imply
$$
 \limsup \frac1k\sum_i(z_i-1)^2\le\int(1-h)^2\,dm.
$$
Moreover $\sum_i(w_i-u_i h(t_i))\to1-\int h\,dm$ by positivity.
Letting cutoffs tend to one away from $0,\pi$ and applying
Cauchy–Schwarz proves the weight assertion.

The off-diagonal part of (8) has limsup at most
$\int h^2\,dm-(\int h\,dm)^2$, by Cauchy–Schwarz on its diagonal.
Fix $0<\delta<1$. For any adjacent gap at most $(1-\delta)\pi/k$,
the kernel at this difference is at least $c_\delta M$ for large
$n$, by the sine formula and $M/(2k)\to1$. If both $z_i,z_{i+1}$
are at least $1/2$, the two positive-angle atoms alone contribute
at least $c'_\delta/k$ to the off-diagonal sum. The fraction of gaps
having an end with $z_i<1/2$ is at most $8k^{-1}\sum_i(z_i-1)^2$.
Sending $h$ to one shows that only $o(k)$ gaps are this short.
Thus the mean negative part of $k(t_{i+1}-t_i)/\pi-1$ tends to
zero by letting $\delta\downarrow0$. The signed sum divided
by $k$ is at most $1/k$ since the gaps sum to at most $\pi$.
This proves Claim 2.

### Upper bound in the interior

Fix $0<\alpha<\pi/4$ and split $\pi_*$ into its restriction $\beta$
to $[\alpha,\pi-\alpha]$ in angle and the remaining measure $\gamma$.
Put
$$
 r=\left\lceil(1+L^{-1/4})D/2\right\rceil,\qquad d=2r .
$$
Replace $\beta$ by an $r$-node Gaussian quadrature $\beta'$ in $p$,
or keep it if it already has at most $r$ points. This preserves all
moments of degrees below $d$, hence all cosine moments below $d$,
and the nodes stay in the same interval. For completeness, if
there are more than $r$ points, the degree-$r$ monic orthogonal
polynomial has $r$ simple sign changes in the open convex hull
of the support. Otherwise multiplying by the product of the linear
factors at its sign changes contradicts orthogonality, since the
product with the polynomial has one sign and is nonzero somewhere
on the support. Interpolate at its roots and integrate the Lagrange
basis for the weights. Polynomial division by the orthogonal polynomial
gives exactness through degree $2r-1$, and integrating each squared
basis function gives positivity.

Every circle interval of length $1/d$ has $\widetilde\beta$-mass
$O_\alpha(1/d)$ by (1) since $d=o(n^{2/3})$. Thus
$\sup_x(F_d*\widetilde\beta)(x)=O_\alpha(1)$ by summing
$F_d(x)\le C d/(1+d^2\operatorname{dist}(x,0)^2)$ over
such intervals in circular distance. The convolution for
$\widetilde{\beta'}$ is identical by moment matching.

For $\rho$ either of these two lifts and any integer $b$,
$$
 \sum_{|j|<d}(1-|j|/d)|\widehat\rho(b+j)|^2
 =\iint e^{-ib(x-y)} F_d(x-y)\,d\rho(x)d\rho(y)
 = O_\alpha(1).
$$
The inequality uses the absolute value inside the integral and
positivity of the kernel. Thus on every block of $d$ consecutive
frequencies the unweighted squared sum is $O_\alpha(1)$ by centering
$b$ in the block. The same estimate for the difference follows by
the triangle inequality. Apply (4) to blocks starting at $\ell d$,
$\ell\ge1$, and their negatives, using exact cancellation below $d$.
This gives
$$
 \|Q_{\beta'-\beta}\|_q^2
 \le C_\alpha\sum_{\ell\ge1}e^{-\ell^2 d^2/(n+1/2)}
 =o(e^{-L}).                                                     \tag{9}
$$
The exponent of the first term exceeds $L$ by a quantity tending to
infinity. By (2), $\int f\,d\beta'=o(e^{-L})$ for fixed $\alpha$.

### Endpoint intervals

Set $R=\sqrt{L/n}$ and $m_0=\lceil 6L\rceil$. Partition each endpoint
interval into cells of angle length at most $R$, using length $R$ except
for the last cell. Within each nonempty cell preserve the mass and
the first $m_0$ powers of the angle by Carathéodory on its original
nodes, using at most $m_0+1$ nodes. The resulting $\gamma'$ has
$\int f\,d\gamma'=0$ and at most
$2(\alpha/R+1)(m_0+1)$ nodes.

As a vector in count space the entire function
$V(z)_s=\binom ns\sin^{2s}(z/2)\cos^{2(n-s)}(z/2)$ satisfies
$$
 \|V(z)\|_1=(|\sin(z/2)|^2+|\cos(z/2)|^2)^n
           =\cosh(\Im z)^n\le e^{n(\Im z)^2/2}.
$$
On a disk of radius $R$ about the midpoint of each cell this is
at most $e^{L/2}$. Cauchy's integral bound for the coefficient of
degree $j$ in $\ell^1$ is $e^{L/2}R^{-j}$. The cell lies within
radius $R/2$, so the Taylor tail above degree $m_0$ has norm at
most $e^{L/2}2^{-m_0}$. Moment matching and summation with the
original and replacement masses yield
$$
 \|Q_{\gamma'-\gamma}\|_1\le2e^{L/2}2^{-m_0}.
$$
Each endpoint cell had mass $O((1+\sqrt L)/\sqrt n)$ by the
cell bound for $\pi_*$. Each interval of length $1/\sqrt n$ meets
only a bounded number of endpoint cells, since $R\ge1/\sqrt n$ for
large $n$ and only two cells can be shortened. By (5) this bounds
$|Q_{\gamma'-\gamma}|/q$ by $O(1+\sqrt L)$ pointwise. Consequently
$$
 \|Q_{\gamma'-\gamma}\|_q^2
 \le C(1+\sqrt L)e^{L/2}2^{-m_0}=o(e^{-L}).                      \tag{10}
$$

For $\mu=\beta'+\gamma'$, use $Q_*\ge c q$ and
$D_{\rm KL}(Q_\mu\|Q_*)\le\chi^2(Q_\mu\|Q_*)$ in (3). Equations
(9)–(10) and the slack bounds give gap $o(e^{-L})$. Thus
$$
 \limsup K_n(e^{-L})/D\le \tfrac12+12\alpha,
$$
since $L/D\to0$. Taking $\alpha\downarrow0$ after the limsup
completes Claim 1.

## Verification

Run `python3 -B attempts/bernoulli-capacity-prior-atoms/code/20261212_sharp_support.py`.
It passed 30 exact quadrature checks (alternating binomial finite
differences), 120 signed spectral comparisons including degree cutoffs,
and 120 translated Fejér sums with rational circle coordinates. These
check finite identities. The asymptotics follow from the argument above,
including the cited unreviewed analytic estimates. There is no Lean
certification of these claims.

## Dead ends

I tried to use the same quadrature as an exact support reduction.
When $\beta$ has more than $r$ atoms and $2r\le n$, the integral
of the squared monic quadrature polynomial drops strictly to zero
on that piece. If the endpoint piece is held fixed, the count law
must change since the Bernstein basis spans degree $n$. Thus the
first term of (3) is strictly positive even if all new nodes happen
to be contacts. Also (2) controls slack from above only, so it does
not supply the lower modulus needed in the December 1 and December 8
zero-count arguments. At $L$ comparable to $n^{1/3}$, the factor
$M n^{-2/3}$ in (7) need no longer vanish, and (2) has a constant
depending on the endpoint cutoff. Neither the sharp constant nor
spacing conclusion is claimed in that regime. The frozen Lean
statement asks for two bounds at zero gap and is unchanged.

## References and novelty check

I read the eleven preceding attempts. In addition to the ones linked
above, [December 1](2026-12-01-claude-opus-5-5-kkt-continuation-and-literature.md)
counts curvature signs, the [arcsine proof](2026-12-02-codex-arcsine-support.md)
and [interval result](2026-12-02-codex-scheduled.md) give the sharp
near-capacity scale down to gaps of order $n^{-1/2}$ and the heavy-cell
argument, and [December 3](2026-12-03-codex-wave-bernoulli.md) treats
exact chi-squared approximation to $q$. The
[endpoint scaling](2026-12-02-codex-open-codes.md) and
[Poisson limit](2026-12-05-codex-scheduled.md) explain why endpoint
corrections matter. The December 6 attempt bounded the minimum support
up to constant factors for $A\ln n\le L\le n^{1/3}$. Here for every
fixed $a>0$ a gap $n^{-a}$ requires and permits
$(\sqrt a/2+o(1))\sqrt{n\ln n}$ atoms, and the same constant law
continues through all $L=o(n^{1/3})$ tending to infinity.

I searched for “binomial channel sharp number support near epsilon
capacity achieving inputs spacing arcsine quadrature”, “binomial channel
support cardinality upper bound 2026”, and the analogous AWGN question.
I checked the following primary texts. I found no sharp binomial
tradeoff over this whole range or rigidity statement for all
asymptotically minimal priors.

- Zieder, Favano, Barletta and Dytso, [binomial channel, author preprint](https://arxiv.org/pdf/2401.12818),
  Lemma 1 and (79)–(81), for KKT and the curvature bound.
- Favano, Baniasadi, Zieder, Barletta and Dytso, [binomial channel v2](https://arxiv.org/html/2607.02683v2),
  Proposition 3, (57)–(59), for exact spectral inversion.
- Baniasadi, Favano, Barletta and Dytso, [support size v3](https://arxiv.org/html/2605.12472v3),
  Theorem 4 and Section IV, for the $\Omega(\sqrt{n\log\log n})$
  exact-support bound and beta-binomial approximation problem.
- Abbott and Machta, [low-noise scaling](https://arxiv.org/pdf/1710.09351),
  Fig. 2 and constant-spacing argument. Their periodic calculation
  motivates testing for regular spacing.
- Barletta and Dytso, [near-capacity inputs for AWGN](https://arxiv.org/pdf/2604.14915),
  Sections II–III, and Firdaus, Barletta and Dytso,
  [AWGN support lower bound](https://arxiv.org/html/2612.01667),
  Theorem 1, for the analogous Gaussian approximation and weighted
  flatness problems.
