---
problem: reverse-epi-log-concave-constant
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

I claim $C_1^*=2$ for independent log-concave densities on the line. Equality requires opposite one-sided exponentials of equal scale, up to translations. The proof uses a sharp bound for the Gini mean difference, a quantile inequality involving the squared density, and an exact polynomial certificate. This is a written solution claim awaiting review.

## Approach

Write $s_X=\exp(h(X)-1)$, using natural logarithms. This normalization makes $s_X$ the scale for an exponential. With primes denoting independent copies, put
$$
G_X=E|X-X'|,\qquad T_X=2\int_{\mathbb R} f_X^2.
$$
For $S=X+Y$, $G_S$ can be written using the survival functions of $|X-X'|$ and $|Y-Y'|$, and $T_S$ using their derivatives. An entropy bound tangent at the Laplace law needs precisely the combination $G_S-L^2T_S$. Increasing hazard rates control both terms together. For unequal input scales the proof needs a quantitative estimate of $T_X$ when $G_X$ approaches $s_X$.

## Claims

1. **[proved]** For any log-concave density on the line, with $x=(1-s_X T_X)_+$,
   $$
   0\le x\le 1-2/e,\qquad G_X\le s_X(1-x^2/9).
   $$
   Equality in $G_X\le s_X$ holds exactly for translated or reflected one-sided exponentials.

2. **[proved]** For independent real log-concave inputs,
   $$
   e^{2h(X+Y)}\le 2\big(e^{2h(X)}+e^{2h(Y)}\big).
   $$
   Equality holds precisely for $(X,Y)$ distributed as $(b+aE,c-aE')$ with $a\ne0$, $b,c\in\mathbb R$ and $E,E'$ independent standard exponentials.

3. **[proved]** Along any sequence with entropy power ratio tending to 2, center each input at its median and rescale both by $1/\min(G_X,G_Y)$. Up to simultaneous reflection chosen for each pair, their densities converge in $L^1$ to those of $(E-\log 2,\log 2-E')$.

## Details

### Preliminaries

A one-dimensional integrable log-concave density is bounded, continuous on the interior of its interval support and has exponentially bounded tails. These facts follow by extending secants of its concave logarithm, using a descending secant towards each infinite end. Values at endpoints can be chosen by interior limits. The entropy and moments used below are finite. We use Prékopa's log-concave marginal theorem for convolution and survival functions.

Write $Q$ for a quantile function and $p(u)=f(Q(u))$ for $0<u<1$. Then $Q'=1/p$ and $p$ is concave since its a.e. derivative is $(\log f)'(Q(u))$, nonincreasing. The functions are locally absolutely continuous. Changes of variables and integration of the quantile spacings between two independent uniform ranks give
$$
h=-\int_0^1\log p,\qquad G=2\int_0^1\frac{u(1-u)}{p(u)}\,du,\qquad T=2\int_0^1 p.
$$
If $M=\sup p$, concavity bounds $p$ below by the tent with height $M$ at a maximizing rank and zero at the two ends (use the one-sided ramp at an endpoint maximum). Integrating its negative logarithm gives
$$
-\log M\le h\le 1-\log M.
$$
Also $T\ge 2e^{-h}$ by Jensen, proving the asserted range of $x$.

### Claim 1. Reduction to a decreasing density

Replace each nonempty superlevel interval of $f$ by one of the same length with left endpoint zero. The resulting decreasing rearrangement is log-concave because superlevel lengths at heights $M e^{-t}$ are concave in $t$ by interval inclusion and log-concavity. Equimeasurability preserves $h,T$. It can only increase $G$. Indeed, by layer cake, sample an interval at level $v$ with density equal to its length, then a uniform point inside. For two independent levels the intervals are nested. Given lengths $a\ge b>0$ and center displacement $d$, the conditional expected distance is
$$
a/4+(b^2/12+d^2)/a,
$$
by integrating first over the larger interval. The rearrangement maximizes $|d|$ at $(a-b)/2$.

Scale to $s_X=1$, so $h=1$, and work with the rearranged density. Its profile $p$ is nonincreasing. Put
$$
\ell(u)=\log((1-u)/p(u)).
$$
Its integral is zero. Since $p(u)/(1-u)$ is nondecreasing by concavity,
$$
-1/(1-u)\le \ell'(u)\le0
$$
a.e. In particular $\ell(0+)\le 1$ by integration against the zero-mean condition. If $\ell=0$ identically, $p=1-u$ gives an exponential by integration of $Q'$. Otherwise choose $q$ with $\ell(q)=0$. Define
$$
A=\int_0^1\ell_+=\int_0^1\ell_-,\quad
P=\int_0^1 2u\ell_+,\quad J=qA-P,\quad D=-\int_0^1 2u\ell.
$$
Here $\ell_-=\max(-\ell,0)$. We have $J\ge0$ by monotonicity on $(0,q)$ and $A\le q$. The derivative bound gives $\ell_-(u)\le\log((1-q)/(1-u))$ for $u>q$, so $A\le1-q$. Moreover
$$
x\le D\le(2-q)A+J,\qquad 0\le D=\int_0^1 u(1-u)(-\ell')\,du\le1/2.
$$
Indeed $T=\int 2(1-u)e^{-\ell}\ge1-D$ by the tangent bound for the exponential and $\int\ell=0$. For the upper bound on $D$ use $\int 2u\ell_-\le2A$. Integration by parts is justified by the endpoint bounds just obtained.

### Claim 1. Two layer integrals

Since $G=\int 2u e^\ell$, its deficit $1-G$ equals the loss on $\ell<0$ minus the gain on $\ell>0$. For $t>0$ let $z(t)$ denote the length of $\{\ell>t\}$. We first show
$$
\int_0^1 2u(e^{\ell_+}-1)\,du=\int_0^\infty e^t z(t)^2\,dt
\le qA+A^2/2-J/2.
$$
For $z=z(t)>0$, integrating the derivative bound up to $q$ yields $q-z\ge(1-q)(e^t-1)$. Write $K(t)=\int_0^t z(v)\,dv$. Then $tz\le K(t)\le A\le1-q$. It follows that
$$
z(e^t-1-t)\le zt(e^t-1)/2\le(q-z)/2,
$$
where the first inequality integrates the chord upper bound for $e^v-1$ on $[0,t]$. Thus $e^t z\le(q+z)/2+K(t)$. Multiply by $z$ and integrate, using $\int z=A$, $\int z^2=P$ and $\int K z=A^2/2$.

For the negative side write $w(t)=|\{u:\ell(u)<-t\}|$ and $B(t)=\int_t^\infty w(v)\,dv$. If $w(t+v)>0$ for $t,v>0$, integrating $-\ell'\le1/(1-u)$ from $1-w(t)$ to $1-w(t+v)$ gives $v\le\log(w(t)/w(t+v))$. Hence $w(t+v)\le e^{-v}w(t)$, also when the smaller tail is empty. Consequently $B\le w$, $B(0)=A$ and $B'=-w$ a.e. The loss is
$$
\int_0^1 2u(1-e^{-\ell_-})\,du
=\int_0^\infty e^{-t}(2w-w^2)\,dt.
$$
If $q\ge1/4$, then $w\le 3/4$. With $V(b)=b-b^2/3$ we have
$$
2w-w^2-V(B)-wV'(B)=(w-B)(1-w-B/3)\ge0.
$$
Integrating against $e^{-t}$ gives loss at least $V(A)$ by differentiating $e^{-t}V(B(t))$. If $q<1/4$, use $2w-w^2\ge w\ge(B+w)/2$ to get loss at least $A/2$.

### Claim 1. Combining the estimates

For $q<1/4$, use $D\le 2A$ and $A\le q$ to get $1-G\ge(1/2-q-A/2)A\ge A/8>4A^2/9\ge D^2/9$. For $q\ge1/4$, write $R=(1-q-A)A+J\ge0$. The two layer integrals give
$$
1-G\ge A^2/6+R/2,\qquad D\le (1+A)A+R.
$$
If $A\ge2/9$, then $9(1-G)\ge2/27>(27/100)^2\ge x^2$ since $e<68/25$. If $A<2/9$, use $D\le1/2$ to obtain
$$
D^2\le (1+A)^2 A^2+R\le 3A^2/2+R.
$$
For the first step, when $D>(1+A)A$, factor the difference of squares and bound the sum by $2D$. This proves Claim 1's inequality, strictly $G<1$ for nonzero $\ell$.

To recover equality before rearrangement, its rearranged law must be exponential. The superlevel lengths are then strictly varying. Almost every pair of levels must share either a left or a right endpoint by the conditional distance formula. Choose a level sharing an endpoint with almost every other level, using Fubini. If both groups of levels had positive measure, a pair from different groups would share neither endpoint since lengths differ from that of the chosen level. Thus one endpoint is fixed almost everywhere, giving the stated equality laws by layer cake. A one-sided exponential of scale $s$ has $G=s$ directly.

### Claim 2. Two entropy bounds for the sum

For any of our densities, Jensen applied to $u(1-u)/p(u)$ gives
$$
h\le 2+\log(G/2).
$$
The bound that will be sharp here is, whenever $L>0$ and $LM\le1/2$,
$$
h\le\log(2L)+\tfrac12+\frac{G-L^2T}{2L}. \tag{1}
$$
Indeed for fixed $u$, on $0<v\le1/2$ the function
$$
-\log v-u(1-u)/v+v
$$
is maximized at $m=\min(u,1-u)$, since its derivative is $(v-u)(v-1+u)/v^2$. Integrate at $v=Lp(u)$ and compare with $-\log m-1+2m$, whose integral is $\log 2+1/2$. Equality in (1) requires $Lp(u)=m$ a.e., giving a translated Laplace law of scale $L$.

Relabel and rescale so $G_X=r\ge G_Y=1$. Write $s=s_X$, $b=s_Y$, hence $s\ge r$, $b\ge1$. Let $U,V$ be the survival functions on $[0,\infty)$ of $|X-X'|,|Y-Y'|$, respectively. The signed differences have even log-concave densities, so $U,V$ are log-concave, start at one and integrate to $r,1$. Their negative derivatives on the positive ray are twice those densities, with initial values $T_X,T_Y$ by continuity of autocorrelations. Put
$$
H=\int_0^\infty UV.
$$
Independence and symmetry give
$$
G_S=r+1-H,\qquad T_S=\int_0^\infty U'V'. \tag{2}
$$
In fact averaging the absolute value over both signs gives the maximum of the two magnitudes, whose mean is the sum of means minus the mean minimum. For $T_S$ evaluate the density of $S-S'$ at zero by convolution and double it.

### Claim 2. Large ratios

A log-concave survival function starting at one with integral $a$ crosses $e^{-t/a}$ at most once from above, in the weak sense. Its log plus $t/a$ is concave and starts at zero, and the two integrals agree. Thus integrating against a decreasing bounded nonnegative weight gives at least the exponential's weighted integral, by subtracting the weight at the crossing. Replacing first $U$ then $V$ in $H$ yields $H\ge r/(1+r)$. Hence
$$
\frac{e^{2h(S)}}{e^{2h(X)}+e^{2h(Y)}}
\le\frac{e^2}{4}\left(1+\frac{r^2}{(1+r)^2(1+r^2)}\right).
$$
We used the Jensen bound and $(r+1-r/(1+r))^2=r^2+1+r^2/(1+r)^2$. The bracket decreases for $r\ge1$ by differentiation. At $r=9/4$ it is $17689/16393<8/(68/25)^2$, so the ratio is uniformly below 2 for $r\ge9/4$. The elementary bound $e<68/25$ follows by summing through $1/5!$ and bounding the tail by $(1/6!)/(1-1/7)$.

### Claim 2. Joint use of the two identities

Now let $1\le r\le9/4$ and take $L=(r+2)/3$. If $LM_S>1/2$, the peak bound gives $h(S)<1+\log(2L)$, enough because $L\le(r+1)/2\le\sqrt{(s^2+b^2)/2}$. Otherwise use (1).

Write $\alpha=-U'/U,\ \beta=-V'/V$ on their positive supports. These hazards are nondecreasing. Let $a_1,a_2$ be their expectations under the probability density $UV/H$ on the common positive interval. Then
$$
a_1+a_2=1/H,\qquad T_X\le a_1\le 1/r,\qquad a_2\le1.
$$
The sum follows by integration of $-(UV)'$. For the upper bound on $a_1$, weighting the density $U/r$ by decreasing $V$ can only decrease the mean of increasing $\alpha$, whose original mean is $1/r$. Likewise use $V$ weighted by $U$ for $a_2$. These covariance signs follow by taking two independent draws and multiplying differences. The lower bound uses the initial hazard. The same covariance argument for the two nondecreasing hazards gives $T_S\ge H a_1 a_2$ by (2). All products here are integrable since the difference densities are bounded and integrable. Outside the common positive interval the derivative product vanishes a.e.

Set $x=(1-sT_X)_+$ and $t=(1-x)/s\le T_X$. Consequently
$$
H+L^2T_S\ge\frac{1+L^2 a_1a_2}{a_1+a_2}
\ge\frac{1+L^2t}{1+t}.
$$
Indeed the derivative in $a_2$ has sign $L^2a_1^2-1\le0$ since $L\le r$. After increasing $a_2$ to 1 the derivative in $a_1$ has sign $L^2-1\ge0$, so we can decrease $a_1$ to $t$.

Substitution into (1) and (2) shows that $h(S)\le 1+\tfrac12\log(2(s^2+1))$ follows from
$$
1+\log\frac{s^2+1}{2L^2}
\ \ge\ \frac{r+(1-L^2)t/(1+t)}{L}. \tag{3}
$$
The left side has derivative at least 1 in $\log s$ for $s\ge1$. The right side, keeping $x,r$ fixed, has derivative $(L^2-1)t/(L(1+t)^2)\le(L^2-1)/(4L)<1$. By Claim 1 it suffices to use $s=r/d$ for $d=1-x^2/9$.

### Claim 2. Exact scalar certificate

Write $y=r-1$, $c=(1-x)d$, $A_0=r^2+d^2$ and $B_0=2L^2d^2$. At this endpoint $t=c/r$ and the logarithm in (3) has argument $A_0/B_0\ge1$. Use $\log z\ge2(z-1)/(z+1)$ for $z\ge1$, by differentiation. Clearing the positive denominator $(A_0+B_0)L(r+c)$ leaves
$$
P(y,x)=(3A_0-B_0)L(r+c)
 -(A_0+B_0)\big[r(r+c)+(1-L^2)c\big]\ge0.
$$
Here is the finite arithmetic part of the proof. Put $k=27/100$. The following substitutions, with $0\le u,v\le1$, cover $[0,5/4]\times[0,k]$. In each of the first two rows the substituted polynomial is divisible by $u^2$. The table gives the degrees and a strict lower bound for every tensor Bernstein coefficient after the indicated division.

| $(y,x)$ | Divide by | Degrees in $(u,v)$ | Lower bound |
|---|---|---|---|
| $(ku,kuv)$ | $u^2$ | $(9,7)$ | $1/100$ |
| $(kuv,ku)$ | $u^2$ | $(9,4)$ | $1/100$ |
| $(k+(5/4-k)u,kv)$ | $1$ | $(4,7)$ | $1/100$ |

The [exact arithmetic certificate](code/reverse_epi_certificate.py) expands $P$ and checks the divisions and coefficients. Explicitly, for power coefficients $p_{ij}$ of bidegree $(n,m)$ the coefficient at $(a,b)$ is
$$
\sum_{i\le a,\ j\le b}p_{ij}
\frac{\binom ai\binom bj}{\binom ni\binom mj}.
$$
This follows by taking factorial moments of independent binomial counts with parameters $(n,u),(m,v)$. Thus the polynomial value is a convex combination of these coefficients. This proves positivity away from $(y,x)=(0,0)$, where $P=0$, completing (3).

If the ratio is 2 we must have $r=1$, $x=0$, $s=r/d=1$ by strictness above, and $b=1$ since we replaced it by 1. Both inputs are therefore one-sided exponentials of unit scale by Claim 1. Equality in (1) forces the sum to be Laplace, ruling out equal orientations by support. Opposite orientations do give a Laplace law with entropy $1+\log 2$ and attain 2. Undoing the normalizations proves Claim 2.

### Claim 3. Compactness after normalization

By the large-ratio bound, eventually both normalized input Gini means belong to $[1,9/4]$. Their peaks are at most 1 by Claim 1 and $h\le1-\log M$. For a median-centered variable $Z$, $E|Z|\le G_Z$ by optimality of a median for absolute loss. Thus the densities also have a common exponential envelope. In detail, at least half the mass lies in $[-5,5]$, so there is a point there with density at least $1/20$. In each of $[6,56]$ and $[-56,-6]$ there is a point with density at most $1/40$. Extending the two log secants outwards gives an envelope with decay rate $(\log 2)/61$ outside $[-56,56]$. If a chosen outer point has zero density, that tail vanishes beyond it.

Every sequence has a subsequence with a.e. convergence of both densities. For example, the densities are unimodal with modes in $[-56,56]$, so take convergent modes, then a diagonal subsequence at rational points on both sides. Monotonicity gives convergence at continuity points of the limiting branches. The envelope gives $L^1$ convergence and mass one. Log-concavity passes to the limit. To see this, on compact intervals strictly between two positive points of convergence, the logs are eventually bounded above and below by concavity and the peak bound. On smaller interior intervals they are equicontinuous by secant bounds, so the limit there has a continuous concave logarithm. Exhaust the interior of the convex hull of positive convergence points and put zero outside.

The sum densities converge uniformly by the $L^1$ convergence and peak bounds, and inherit an exponential envelope by convolution (halve the decay rate). Entropies therefore converge by dominated convergence, using $|z\log z|\le C\sqrt z$ on $[0,1]$. The Gini means converge by the same tail control, and the medians stay zero. Claim 2 identifies each subsequential limit as one of the two normalized orientations. Thus the distance in the sum of the two $L^1$ norms to this two-element set tends to zero, proving Claim 3.

## Verification

Run `python3 attempts/reverse-epi-log-concave-constant/code/reverse_epi_certificate.py` with assertions enabled from the repository root. I checked all 170 coefficients with rational arithmetic. The minima in rows one and three are $8287273992513519/500000000000000000$ and in row two $243/10000$. These are polynomial bounds on full regions, with no floating-point inference or sampling. The computation checks only the final polynomial step. The analytic argument and the reduction to the polynomial require review.

The problem file has `lean_status: pending`. I found no paired statement under `lean/InfoTheory/Problems/`. This claim concerns the stated independent, one-dimensional problem. It has no Lean certification or independent referee check.

## Dead ends

The survival comparison alone with Jensen gives at best $9e^2/32$ at equal scales. The Jensen step is strict for a Laplace output since $u(1-u)/p(u)$ varies with $u$. Equation (1) fixes that loss. Choosing $L=1$ in normalized units still asks at $s=r$ for $r-1\le\log((r^2+1)/2)$, false for every $r>1$ by differentiation. Taking $L>1$ requires control of the initial hazard of the larger input's absolute difference. This led to the squared correction in Claim 1.

The stronger two-law inequality $e^{h(X+Y)}\le e^{h(X)}+e^{h(Y)}$ remains outside this proof for unequal entropies. The sharp i.i.d. positive-sum, symmetric and higher-dimensional constants are also separate questions.

## References

- [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md) gave a strict improvement on $2\pi/e$ via rearrangement and Fourier tests. I used its nested-interval coupling for absolute distance.
- [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md) proved the stronger entropy-length bound for opposite monotone half-line inputs and gave an overlap penalty for general inputs. Claim 2 removes the shape restriction for the entropy-power question.
- J. Melbourne, P. Nayar and C. Roberto, [Minimum entropy of a log-concave variable with fixed variance](https://perso.pages.math.cnrs.fr/users/cyril.roberto/Articles/Melbourne-Nayar-Roberto.pdf), author-hosted Springer text, Corollary 2.3. Their $2\pi/e$ covers uncorrelated inputs. Here independence is essential to (2).
- B.-X. Han, G. Zhan, C. Zhou and Z.-N. Zhu, [Sharp Rogers–Shephard Inequalities for Rényi Entropy](https://arxiv.org/pdf/2610.15716), Section VIII.A, (60), and the common-law result described there. Their independent copies can have different positive scales in the difference. Claim 2 allows unrelated input shapes.
- Z. Fu and J. Li, [A reverse entropy power inequality for i.i.d. log-concave random variables](https://arxiv.org/pdf/2510.09206), v4, Conjecture 1.1, on the sharper i.i.d. question.
- S. D. Kominers, [The Ball–Nayar–Tkocz conjecture on entropy norms](https://hexagonmath.org/2612.01485v1), preliminary preprint, abstract and provenance. The announced norm result assumes central symmetry of the joint law, which excludes the equality examples here.
- I searched for “sharp reverse EPI independent log-concave entropy real line”, “Gini mean difference log-concave differential entropy sharp exponential”, “Gini reverse entropy power” and “two different Rogers Shephard independent laws log concave” including December 2026 preprints. I found no earlier proof of the general constant 2 or the quantitative Gini estimate in these sources. This is a limited priority check.
