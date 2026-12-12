---
problem: talagrand-convolution-conjecture
date: 2026-12-12
attempter: codex-new-r1-h
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

Lu–Guo–Fang and Shaposhnikov already prove the requested cube inequality.
I derive matching leading constants for the supremum over dimensions and
inputs at large thresholds on the cube and in Gaussian space. A small-noise
example shows why the cube asymptotic misses the best all-threshold constant.

## Approach

Use Shaposhnikov's edge comparison with predictable weights chosen to match
the conditional information gain in expectation. Cap cumulative conditional
entropy as well as likelihood. This gives a deterministic variance budget,
so completing the variance with independent noise recovers the Gaussian
positive-part constant. Random translates of a point mass compensate for
the spacing of discrete likelihood levels.

## Claims

Write $L=\log s>0$, $p=(1+\rho)/2$, $q=1-p$,
$D(a)=((1+a)\log(1+a)+(1-a)\log(1-a))/2$ and
$R=(p/q)D(\rho)/\rho^2$. Set $P_\rho(s)=\sup_{n,f}s\mu_n(T_\rho f\ge s)$
under the stated hypotheses and $C_*(\rho)=\sup_{s\ge1}\sqrt{\log(e+s)}P_\rho(s)$.

1. **[proved]** The stated conjecture follows from Shaposhnikov, Theorem 3.3.
2. **[proved]** Along every sequence with $qL\to\infty$,
   $P_\rho(s)\sim\sqrt{R/(2\pi L)}$.
3. **[proved]** As $\rho\uparrow1$,
   $\sqrt{\log 2/(2e)}\le\liminf\sqrt q C_*(\rho)
   \le\limsup\sqrt q C_*(\rho)\le\sqrt{\log 2}/2$.
4. **[proved]** For the analogous Gaussian profile and constant,
   $P^G_\rho(s)\sim[4\pi(1-\rho^2)L]^{-1/2}$ for fixed $\rho$ as $L\to\infty$,
   and $\sqrt{1-\rho^2}\,C_*^G(\rho)\to1/\sqrt{4\pi}$ as $\rho\uparrow1$.

## Details

**1.** Increase strict thresholds to $s>1$ from below in the cited theorem
to get $P_\rho(s)\le\sqrt{p/(qL)}$. For $s\ge e$ use $\log(e+s)\le2L$,
and otherwise use Markov, including at $s=1$.

**2. Upper bound.** Under $Q$ draw $Z\sim f\mu_n$ and pass it through the
noise channel to $X$. The output density is $F=T_\rho f$. Let $F_i$ be
the prefix density and $a_i=E_Q[X_i\mid X_{<i}]$. Then $F_0=1$,
$F_i/F_{i-1}=1+a_iX_i$, $|a_i|\le\rho$. Stop at the first index $\tau$
where either $\log F_i\ge L$ or $\sum_{j\le i}D(a_j)\ge L$, defaulting to $n$.
Put $H=\sum_{i\le\tau}D(a_i)\le L+\log 2$,
$w_i=1_{i\le\tau}D(a_i)/a_i$ (zero at zero), and
$$
M=\sum_i w_iX_i,\qquad
S=\sum_i\frac{w_i(X_i-\rho Z_i)}{1-\rho Z_i\,\mathrm{sgn}(w_i)}.
$$
For $A=\{F\ge s\}$, Shaposhnikov's Lemma 3.1 gives
$$
E_Q[1_A S]-sE_\mu[1_A M]
=E_\mu\sum_i(w_iX_i)_+(F-s)(1_A(X)-1_A(X^{(i)}))\ge0.
$$
Indeed, pair the two values of $X_i$ given $Z$ and the other bits, moving
the negative term to the positive endpoint using the ratio of their
probabilities. The weight stays fixed under the flip $X^{(i)}$.

Both $M-H$ and $\log F_\tau-H$ are terminal values of centered prefix
martingales under $Q$, with second moments $O(L+1)$ uniformly. Indeed
$D(a)/a^2$ increases with $|a|$ from $1/2$ to $\log 2$ by the series
$D(a)=\sum_{k\ge1}a^{2k}/(2k(2k-1))$, so $w_i^2\le(\log 2)D(a_i)$.
The unstopped log increment has conditional variance
$(1-a_i^2)\operatorname{arctanh}^2(a_i)\le a_i^2\le2D(a_i)$
by $|t|\le|\sinh t|$. On $A$, either $H\ge L$ or $\log F_\tau\ge L$.
Thus with $b=s\mu(A)$ and $W=s1_A/F\le1$, Cauchy–Schwarz gives
$$
Lb\le E_Q[WM]+O(\sqrt{(L+1)b})
\le E_Q S_+ +O(\sqrt{(L+1)b}),
$$
since $E_Q W=b$ and $L-M\le |M-H|+|\log F_\tau-H|$ there.

With $Z$ revealed initially, the summands of $S$ are martingale differences
of absolute value at most $(p/q)\log 2$. Their conditional variances are
$w_i^2(1+\rho Z_i\,\mathrm{sgn}(w_i))/(1-\rho Z_i\,\mathrm{sgn}(w_i))$,
so their sum $V$ satisfies
$$
V\le(p/q)\sum_iw_i^2\le RH\le B:=R(L+\log 2).
$$
Hence $E_Q S_+\le\sqrt B/2$. For $qL\to\infty$ we have the sharper
$E_Q S_+\le(1/\sqrt{2\pi}+o(1))\sqrt B$. Normalize by $\sqrt B$,
so the maximum increment bound $\delta=O((qL)^{-1/2})$ vanishes.
Add $\sqrt{1-V/B}\,G$ with an independent standard normal $G$, which
can only increase the expected positive part. The resulting variable
converges to a standard normal. Indeed, let $Y_j,U_j$ be the normalized
partial sum and its accumulated conditional variance before adding $G$.
For fixed real $t$, Taylor expansion gives
$$
E_Q[e^{itY_j+t^2 U_j/2}\mid Z,X_{<j}]
=e^{itY_{j-1}+t^2 U_{j-1}/2}(1+O_t(\delta (U_j-U_{j-1}))).
$$
Here $U_j-U_{j-1}\le\delta^2$ and the conditional absolute third moment is
at most $\delta(U_j-U_{j-1})$. Telescoping using $U_n\le1$ gives expectation
$1+O_t(\delta)$ at the end. Multiplication by $e^{-t^2/2}$ gives the
characteristic function after adding the normal. Second moments equal one
after completion, giving uniform integrability. Finally $b=o(1)$ by claim 1,
so the comparison error is $o(\sqrt B)$ uniformly.

**2. Lower bound.** Take $n=\lceil(L+\log L)/D(\rho)\rceil$, $k=\lceil np\rceil$.
For a normalized point mass the output on $j$ matches is
$h_j=(2p)^j(2q)^{n-j}$. Then $\log h_k=nD(\rho)+(k-np)\log(p/q)$,
so $m=\lfloor h_k/s\rfloor\to\infty$ and $ms/h_k\to1$.
Let $\alpha=\Pr(\mathrm{Bin}(n,1/2)\ge k)$. We have
$$
h_k\alpha\sim\frac{p/\rho}{\sqrt{2\pi npq}}
\sim\sqrt{\frac R{2\pi L}}.
$$
Indeed $npq\rho^2\to\infty$ since $D(\rho)\le(\log 2)\rho^2$.
Stirling gives $h_k2^{-n}\binom nk=\Pr(\mathrm{Bin}(n,p)=k)
\sim(2\pi npq)^{-1/2}$ since $|k-np|\le1$ and $nq\to\infty$.
The ratio $\binom n{k+j}/\binom nk$ is at most $(q/p)^j$ and equals
$(q/p)^j(1+o(1))$ uniformly for $0\le j\le K/\rho$ at fixed $K$,
by multiplying successive ratios $(n-k-i)/(k+i+1)$ with total
log error $O((j+j^2)/(nq))$. The omitted geometric fraction is at most
$e^{-2K}$. Let $K\to\infty$ to get the factor $p/\rho$.

Average $m$ normalized point masses at independent uniform centers.
Any point matching at least $k$ bits of one center has output at least $s$.
The expected covered measure is $1-(1-\alpha)^m\sim m\alpha$ since
$m\alpha\le h_k\alpha/s\to0$. Some realization attains at least this
measure, proving the matching bound.

**3.** For the upper bound use $E_Q S_+\le\sqrt B/2$ in the comparison,
$b\le1$ and $qR\to\log 2$. Bounded $L$ contributes zero after scaling,
and for $L\to\infty$ the scaled error is $O(\sqrt q)$. For the lower bound
take one point mass, $n=\lfloor1/(2q)\rfloor$ and $s=(2p)^n$. Only the
center qualifies, so $b=p^n\to e^{-1/2}$ and $qL\to(\log 2)/2$.

**4.** Use Shaposhnikov §2 with Brownian motion $B_t$, $r=\rho^2$,
$F_t=E[f(B_1)\mid\mathcal F_t]$, $dQ=F_1\,dP$ and $A=\{F_r>s\}$.
Start with smooth bounded densities bounded away from zero with bounded
derivatives. Use $u_t=\nabla\log(P^{\rm heat}_{1-t}f)(B_t)$ until $r$,
stopping earlier when $F_t=s$ or $\int_0^t|u|^2=2L$, then use zero until $r$.
Set $u_t=-\int_0^r u_v\,dv/(1-r)$ thereafter,
$M_t=\int_0^t u_v\cdot dB_v$, $J_t=\int_0^t|u_v|^2\,dv$.
Then $J_1\le B_*:=2L/(1-r)$ by Cauchy–Schwarz. Equation (1) and
Lemma 2.3 there apply to this bounded adapted integrand with zero time
integral, giving
$$
sE_P[1_A M_r]=E_Q[1_A M_1],\qquad
E_Q e^{\lambda M_1-\lambda^2J_1/2}=1.
$$
Hence $M_1+\sqrt{B_*-J_1}\,G$ has law $N(0,B_*)$ under $Q$ by its
moment generating function, with $G$ independent. Under $Q$,
$N=M_r-J_r$ has second moment $E_Q J_r\le2L$ by Girsanov and isometry.
On $A$, either $J_r=2L$ or $M_r-J_r/2=L$ by continuity and Itô's formula,
so $M_r\ge2L-|N|$. As above, with $b=sP(A)$ and $W=s1_A/F_r$,
$$
2Lb\le E_Q[(M_1)_+]+\sqrt{2Lb}
\le\sqrt{B_*/(2\pi)}+\sqrt{2Lb}.
$$
This passes to all densities by normalized smooth approximation in $L^1$,
contraction and Fatou for strict tails (the inequality bounds $\sqrt b$
by the positive quadratic root), then to closed tails by increasing
thresholds from below. Here $F_r$ has the OU output law under $P$.
For fixed $r$ first get $b=O_r(L^{-1/2})$, then substitute back.
For $r\uparrow1$ multiply by $\sqrt{(1-r)/L}$ and use $b\le1$,
again discarding bounded $L$ for the scaled supremum.

For the lower bound take the input density relative to standard Gaussian
of a one-dimensional $N(x/\rho,\epsilon)$, with $\epsilon>0$ small.
By reversibility the tilted output law is $N(x,v^2)$, $v^2=1-r+r\epsilon<1$.
Choose $x=\sqrt{2(L+\log v)}$ for large $L$. Its density ratio at $x+y$
has log $L+xy-(v^{-2}-1)y^2/2$, so $0\le y\le 2x/(v^{-2}-1)$ qualifies.
By Mills' ratio this interval has standard Gaussian mass asymptotic to
$1/(sv\sqrt{4\pi L})$. Let $\epsilon\downarrow0$ after $L\to\infty$,
then use the fixed-$r$ limit as a lower bound for the scaled supremum.

## Verification

First attempt. The problem file is open with lean_status pending and
there is no paired frozen statement. I checked the written normalization,
threshold equality, zeros of $f$ (the noisy density is positive), stopping
overshoot and the binomial ratios for both $\rho\to0$ and $\rho\to1$.
No Lean verification, independent review or numerical evidence is claimed.

## Dead ends

Using just one center leaves a rounding loss when $s$ lies between levels.
Also, the normal completion on the cube needs small normalized jumps.
Extrapolating claim 2 to the all-threshold constant would predict
$\sqrt{\log 2/(2\pi)}$ after scaling, strictly below claim 3's example.
The exact cube supremum in the transition regime $qL\asymp1$ remains
undetermined here.

## References

- No earlier attempt filenames. Repository searches for Talagrand convolution,
  the two 2026 proof IDs and perturbed reverse heat found only the problem
  entry. Web and literature searches combined “Talagrand's convolution
  conjecture” with “Boolean cube”, “sharp”, “asymptotics”, “constant”,
  “Shaposhnikov” and “Ornstein Uhlenbeck”. I found no matching asymptotic
  formulas in the sources checked. No priority claim.
- [Lu, Guo and Fang, 2026](https://arxiv.org/pdf/2608.15515), abstract and
  introduction, for the discrete resolution and normalization.
- [Shaposhnikov, 2026, v2](https://arxiv.org/pdf/2609.11290v2), §§2–3,
  particularly (1), Lemmas 2.3 and 3.1–3.2 and Theorems 2.5 and 3.3.
  The fixed-$\rho$ leading coefficients above refine the respective
  upper bounds $1/\sqrt{2(1-\rho^2)}$ and $\sqrt{p/q}$ at large thresholds.
- [Lehec, 2016](https://www.numdam.org/articles/10.5802/afst.1492/),
  journal abstract, confirming removal of the Gaussian iterated logarithm.
  Also checked the abstracts of [Chen](https://arxiv.org/abs/2511.19374)
  for the earlier cube bound and [Marsh](https://arxiv.org/abs/2611.14869)
  for the finite-state extension.
