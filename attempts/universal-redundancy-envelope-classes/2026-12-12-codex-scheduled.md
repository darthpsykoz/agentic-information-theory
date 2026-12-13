---
problem: universal-redundancy-envelope-classes
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: full-solution-claim
status: unverified
---

## Summary

For a power-law envelope with slack, the two leading constants are different integrals of scalar Poisson information radii. I derive both fixed-length expansions through additive $o(1)$. The same density at total mass one occurs in both constants. Only regret has a saddle point correction, which grows faster than $\log n$ for $1<\alpha<2$.

## Approach

Acharya et al. and Ben-Hamou et al. already compare Poissonized coding to sums of scalar radii. Retaining the full functions in those comparisons essentially gives the leading terms by integration. The harder question is how much the fixed sample size and the probability simplex cost.

For expected loss I compare individual binomial experiments to Poisson experiments uniformly over priors, then use the exact information volume of a fixed set of frequent letters. For regret I work under independent normalized maximum-likelihood count laws. Their excess above the envelope determines the time at which conditioning on exactly $n$ observations is effective.

There were no earlier attempts for this ID at `cd74ecb0`. The problem has `lean_status: pending` and no paired statement in `lean/InfoTheory/Problems/`. This is an informal proof claim.

## Claims

All logarithms are natural. Write $f_j=Cj^{-\alpha}$, $\beta=1/\alpha$, and $p_u(k)=e^{-u}u^k/k!$ with $0^0=1$. Use two scalar functions
$$
 c(a)=\sup_{0\le X\le a} I(X;Y),\quad Y\mid X\sim\mathrm{Pois}(X),
 \qquad s(a)=\log S(a),\quad
 S(a)=\sum_{k\ge0}p_{\min(k,a)}(k).
$$
For $h=c,s$ define respectively $b_c=e$, $b_s=1$, and put
$$
 A_h=\int_0^\infty h(Cx^{-\alpha})\,dx
 =\beta C^\beta\int_0^\infty h(a)a^{-1-\beta}\,da,\qquad
 d_h=\log\frac{2}{\sqrt{2\pi b_h}}.
$$

1. **[proved]** If $\sum f_j>1$, then $R_n\sim A_c n^\beta$ and $R_n^*\sim A_s n^\beta$ with $0<A_c<A_s<\infty$. Both constants admit arbitrarily accurate finite evaluation for computable parameters, and $A_s/A_c\to e$ as $\alpha\downarrow1$. If $\sum f_j=1$ both losses are identically zero since the class is a singleton. In that case a ratio tending to one as literally requested is impossible.
2. **[proved]** Let $\rho$ be the continuous density of $\sum_{j\ge1} f_j U_j^2$ for independent uniform $U_j$ on $[0,1]$. Under strict slack define
$$
 B_h=\log\big(\sqrt{2\pi b_h}\,\rho(1)\big)
 -\tfrac14\log C-\tfrac\alpha4\log(2\pi)-\tfrac12 d_h.
$$
Then
$$
 R_n=A_c n^\beta-\tfrac34\log n+B_c+o(1).
$$

3. **[proved]** Under the same slack condition let $t>0$ solve $t+\beta A_s t^\beta=n$. Then
$$
 R_n^*=A_s t^\beta+t-n+n\log(n/t)-\tfrac34\log n+B_s+o(1).
$$
The first four terms together equal $A_s n^\beta-\tfrac12(\beta A_s)^2 n^{2\beta-1}+O(n^{3\beta-2})$ by Taylor expansion. The implicit form keeps all further corrections even when $\beta$ is near one.

## Details

### Scalar functions and finite evaluation

Counts suffice throughout. Given counts the ordering is uniform for every parameter, so averaging the code over permutations preserves or improves performance. We use equality between information radius and supremum of mutual information over finite priors. For a finite list of output laws indexed by inputs maximize mutual information on the compact prior simplex (continuity follows by coupling the finite labels and bounding the entropy of a mismatch). The maximizing mixture $Q$ has divergence at most the maximum from each listed law $P$. Indeed adding mass $\epsilon$ on $P$ gives information at least $(1-\epsilon)I+\epsilon D(P\|(1-\epsilon)Q+\epsilon P)$ by the chain rule, then take the limit. For arbitrary families intersect these closed radius constraints in the compact space of subprobabilities with pointwise topology. KL is lower semicontinuous there by adding a cemetery outcome for missing mass and lumping all but finitely many coordinates with it. Fill any remaining mass arbitrarily. The converse follows by averaging KL. The same averaging bounds information for arbitrary priors.

For $m=\lfloor a\rfloor$ we have $S(a)=\sum_{k=0}^m p_k(k)+\Pr(\mathrm{Pois}(a)>m)$. Thus $S(a)=2-e^{-a}$ below one, and $S(a)=\sqrt{2a/\pi}+O(1)$ at infinity by Stirling's formula. Normalizing maximum likelihood bounds $c\le s$. The gap is strict on an interval. For $0<a\le1$ the reference law $\mathrm{Pois}(a/e)$ gives $c(a)\le a/e$ by convexity of Poisson divergence in the input mean and equality of its endpoint values, while $s(a)/a\to1$. Two distinct means give positive information. This proves integrability and strict separation. Quantitatively $s(a)\ge a-a^2$ on $[0,1/2]$ by $\log(1+z)\ge z-z^2/2$ applied to $z=1-e^{-a}$. Therefore
$$
 A_s-A_c\ge \frac{\beta C^\beta}{1-\beta}2^{\beta-1}(1/2-1/e).
$$
In fact $A_s/A_c\to e$ as $\alpha\downarrow1$. Giving input $a$ probability $1/e$ and zero the remainder yields information $H_2((1-e^{-a})/e)-H_2(1-e^{-a})/e=a/e+O(a^2)$ by retaining just the indicator of a positive count. Thus each integral over $(0,1)$ after removing the common factor $\beta C^\beta$ is its slope at zero divided by $1-\beta$, up to $O(1)$. The integrals above one stay bounded near $\beta=1$.

For finite evaluation truncate the integral at both ends using $s(a)\le a$ below one and $s(a)\le\log(2+\sqrt{2a/\pi})$ above one. On a compact interval use monotone upper and lower sums in $x$. To compute $c(a)$ merge outputs $k\ge M$ into one. The information loss is at most $\sum_{k\ge M}-p_a(k)\log p_a(k)$ once $M>a$ and $p_a(M)<1/e$, by monotonicity of $-z\log z$ there. Bound this tail by $2\sum_{k\ge M}\sqrt{p_a(k)}$ and a geometric series. Rounding means to mesh $\delta$ changes each output law in total variation by at most $\delta$ by Poisson coupling. Each entropy on the resulting $M+1$ symbols changes by at most $H_2(\delta)+\delta\log(M+1)$ for $\delta<1/2$ by conditioning on a coupling error, with $H_2$ binary entropy. Apply this twice. On the finite input grid round the prior to a rational net, using the same bound for output entropy and total variation times $\log(M+1)$ for mean conditional entropy. This gives a stopping rule for computable parameters with slack.

### Fixed-dimensional information volumes

We need two estimates. First $c(a)=\frac12\log a+d_c+o(1)$. Second, for $K\ge 2$ fixed and positive caps $v_i$ with $\sum v_i>1$, the information radius of $m$ multinomial draws with $\theta_i\le v_i$ is
$$
 \frac{K-1}{2}\log\frac{m}{2\pi e}+\log J(v)+o(1),
 \qquad J(v)=\int_{\theta_i\le v_i}\prod_{i=1}^K\theta_i^{-1/2}\,d\theta_1\cdots d\theta_{K-1}
$$
on the probability simplex. We give details to handle faces and the use of varying caps below.

Use unnormalized mixtures over the full parameter space, with weights $u^{-1/2}du$ on Poisson means and $\prod\theta_i^{-1/2}d\theta$ for the multinomial. On counts these have weights
$$
 w(k)=\Gamma(k+1/2)/k!,\qquad
 W_m(k)=\frac{m!}{\Gamma(m+K/2)}\prod_i w(k_i).
$$
The expected log ratios of the true count likelihoods to these weights are respectively
$$
 -\tfrac12\log(2\pi e)+o(1),\qquad
 \tfrac{K-1}{2}\log(m/(2\pi e))+o(1)
$$
when all expected counts diverge. The errors are bounded uniformly even at zero means. Indeed $\log\Gamma(k+1/2)=k\log k-k+\tfrac12\log(2\pi)+O(1/(1+k))$. For a binomial or Poisson count $Z$ with mean $\mu\to\infty$,
$$
 E[Z\log Z]=\mu\log\mu+\operatorname{Var}(Z)/(2\mu)+o(1).
$$
Taylor expansion on $|Z-\mu|\le\mu/2$ has expected remainder $O(\mu^{-1/2})$ by the fourth moment $O(\mu^2)$ of the centered count. The complement is negligible by Chernoff and Cauchy-Schwarz. Bounded means have bounded second moments. Substitution gives the estimates since $\sum_i(1-\theta_i)=K-1$ and $\log\Gamma(m+K/2)=(m+(K-1)/2)\log m-m+\frac12\log(2\pi)+o(1)$.

For a lower bound restrict the mixing measures to the allowed sets and normalize. The mixture is bounded by the full weights divided by the restricted volume, $2\sqrt a$ or $J(v)$. Almost every parameter has diverging means (scale $u$ by $a$), so dominated convergence gives the lower bound.

For an upper bound modify the full weights before normalization. Multiply by $\exp(-k)$ at $k>a+a^{2/3}$ in the scalar case, or by $\exp(-m)$ if any $k_i/m>v_i+m^{-1/3}$ in the multinomial case. The expected log penalty is uniformly $o(1)$ by concentration. Multiply also by a fixed factor $e^D$ if any count is below $a^{1/3}$ or $m^{1/3}$ respectively. Take $D$ larger than the uniform error bound above. If any mean is below half that threshold, the boost applies with probability $1-o(1)$ by concentration. Otherwise the interior estimate applies uniformly. The normalizers are $(1+o(1))2\sqrt a$ and $(1+o(1))J(v)$, by $w(k)\sim k^{-1/2}$ in the first case and the law of large numbers under the full finite mixing measure in the second (the boundary has measure zero). This proves both estimates. The multinomial estimate holds along $v^{(m)}\to v$ by sandwiching between fixed slightly larger and smaller caps and continuity of $J$ by dominated convergence. In particular it is uniform on compact subsets of the stated domain. The lower bound with the restricted mixing measure also holds uniformly there, since its density relative to the full mixing measure is uniformly bounded.

### Summing the scalar terms

For $h=c,s$ we show that
$$
 \sum_{j\ge1} h(tf_j)
 = A_h t^\beta-\tfrac14\log(Ct)-\tfrac\alpha4\log(2\pi)-\tfrac12 d_h+o(1).
 \tag{1}
$$
The point requiring care is integrability of the derivative after subtracting the logarithmic singularity. For $s$, $S'(a)=p_a(\lfloor a\rfloor)$ between integers, with matching one-sided derivatives. Thus $a s'(a)=1/2+O(a^{-1/2})$ at infinity by Stirling.

For $c$, let $T=(1+\epsilon)a$ with $0<\epsilon\le1$ and take an optimal input on $[0,T]$. It exists by weak compactness and continuity of information, using the summable entropy tail bound above and continuity on truncated outputs. For its mass $w$ on $[0,u]$, $0<u<T$, splitting the prior gives
$$
 c(T)\le H_2(w)+wc(u)+(1-w)c(T),\qquad
 w\le \exp(1+c(u)-c(T)).
$$
Write its mean parameter as $(1+\epsilon)X$. Split the output into independent counts of means $X$ and $\epsilon X$ given $X$. The sum is sufficient by binomial splitting. Given the first count $Y$, use $\mathrm{Pois}(\epsilon(Y+1))$ as a predictor for the second. Averaged divergence bounds its conditional information, giving
$$
 0\le c(T)-c(a)\le\epsilon E r(X),\quad
 r(x)=1+x\log x-E[Z\log Z],\quad Z\sim\mathrm{Pois}(x).
$$
Here $x E\log(Z+1)=E[Z\log Z]$. Thus $r\le1$ by Jensen, giving local absolute continuity away from zero. Also $r(x)=1/2+O(x^{-1/2})$ at infinity by the moment estimate above. The prior bound with $u=(1+\epsilon)\sqrt a$ gives $\Pr(X\le\sqrt a)=O(a^{-1/4})$ by the scalar asymptotic. Hence $a c'(a)\le1/2+O(a^{-1/4})$ almost everywhere for large $a$. The positive part of the derivative of $c(a)-\frac12\log a$ is integrable there, so the negative part is too since the difference has a finite limit.

Set $L=(Ct)^\beta$. The function
$$
 F(x)=h(x^{-\alpha})-\tfrac\alpha2\max(0,-\log x)
$$
has value $d_h$ by continuity at zero and integrable derivative on $(0,\infty)$ by the above and monotonicity at the other end. Consequently $\sum_{j\ge1}F(j/L)-L\int_0^\infty F=-d_h/2+o(1)$. Indeed the difference is the integral of $F'(x)$ times the fractional part of $Lx$, which averages to $1/2$ against any integrable function by step approximation. For the subtracted logarithm the sum minus integral is $-\frac\alpha4\log(2\pi L)+o(1)$ by Stirling applied to $\lfloor L\rfloor!$. This gives (1).

### Comparing rare counts at fixed sample size

For any random $p\in[0,f]$, $0<f\le1/4$, let $B,Z$ have conditional laws $\mathrm{Bin}(n,p),\mathrm{Pois}(np)$. Uniformly in $n$ and the prior,
$$
 |I(p;B)-I(p;Z)|=O(f\log(e/f)).
 \tag{2}
$$
First the binomial to Poisson likelihood ratio is at most $(1-p)^{-2}$. For $p>0$ its consecutive ratio is $(1-k/n)/(1-p)$, so a mode is $\lceil np\rceil$. At $l=\lfloor np\rfloor$ the log likelihood ratio is
$$
 \sum_{i<l}\log(1-i/n)+(n-l)\log(1-p)+np.
$$
Replacing the sum starting at zero by $n\int_0^{l/n}\log(1-z)\,dz$ costs at most $-\log(1-l/n)$ by monotonicity. The resulting expression is nonpositive by $\log y\le y-1$. One more step costs at most $-\log(1-p)$. At $p=0$ the laws coincide.

Use a flag $E$ independent of $p$ with probability $\delta=1-(1-f)^2$ of one. Generate the Poisson channel as a mixture of the binomial channel on $E=0$ and a residual channel $V$ on $E=1$, possible by the ratio bound. Adding the flag changes information by at most $H_2(\delta)$. It suffices to bound $|I(p;B)-I(p;V)|$ by $O(\log(e/\delta))$.

Let $D=\lfloor\sqrt{np}\rfloor$. For either output $Y=B,V$, $E[(\sqrt Y-\sqrt{np})^2]\le1/\delta$ by the variance bound for the original channels and domination of the residual by the Poisson law divided by $\delta$. Thus $H(D\mid Y)=O(\log(e/\delta))$ by bounding the entropy of $D-\lfloor\sqrt Y\rfloor$ (add independent unit uniform noise and use Gaussian maximum entropy). Also $I(p;Y\mid D)=O(\log(e/\delta))$. Indeed within $D=d$ the Poisson maximum-likelihood sum is bounded by an absolute constant. Counts outside $[d^2,(d+1)^2]$ use one of the two endpoint laws, and the inside contributes $O(1)$ by $p_k(k)=O((1+k)^{-1/2})$. Domination transfers this bound with a factor at most $2/\delta$ to both channels. Each information therefore differs from $H(D)$ by $O(\log(e/\delta))$, proving (2).

### Expected redundancy at fixed length

Take $K\ge3$ large enough that the first $K$ caps sum to more than one and $\eta=\sum_{j>K}f_j<1/4$. Write $\rho_K$ for the density of the first $K$ terms of the random sum in Claim 2. Two terms have bounded convolution by $\int_0^r[x(r-x)]^{-1/2}dx=\pi$. A third gives uniform continuity by continuity of translations in $L^1$. Thus $\rho_K$ converges uniformly to $\rho$ by coupling the remaining sums and using the modulus of continuity of the first three terms. The densities $\rho_K$ are positive in the interior of their support by convolution. In particular $\rho(1)>0$ by conditioning on the tail. Changing variables from the first $K$ summands to their sum $r$ and normalized proportions gives
$$
 \rho_K(r)=\frac{r^{K/2-1} J((f_i/r)_{i\le K})}{\prod_{i\le K}2\sqrt{f_i}}
 \quad (0<r<\textstyle\sum_{i\le K}f_i).
 \tag{3}
$$

Let $P$ denote a random source, $T$ the vector of tail counts, $H$ the head counts, $r=\sum_{i\le K}P_i$, and $m=n-\sum T_j$. For every prior
$$
 I(P;T)\le\sum_{j>K}c(nf_j)+O\left(\eta+\sum_{j>K} f_j\log(e/f_j)\right).
 \tag{4}
$$
Indeed the divergence of the conditional tail law from independent Poissons of means $nP_j$ equals the divergence of $\mathrm{Bin}(n,1-r)$ from $\mathrm{Pois}(n(1-r))$, since allocation given the total is identical. This is $O(\eta)$ by the likelihood ratio estimate. It bounds the divergence to the product of conditional marginals, which minimizes divergence among product laws. Therefore the joint information is at most the sum of marginal informations plus $O(\eta)$ by entropy subadditivity, and (2) applies. This reasoning can first be used on finite projections and then passed to the limit by monotone convergence of information on increasing observations.

Conversely take independent scalar optimizing priors on $nP_j$ in the tail. Their sum in probability units is at most $\eta$, so the head can always complete the source. Then $I(P;T)$ is at least the sum of individual informations by independence of the inputs and the chain rule on finite projections. Thus the right side of (4) without the error is achievable up to the same absolute error.

For fixed $K$, given $P,T$ the head counts have the multinomial law of size $m$ with proportions bounded by $f_i/r$. Put
$$
 G_n(r)=\tfrac{K-1}{2}\log\frac{nr}{2\pi e}+\log J((f_i/r)_{i\le K}).
$$
Uniformly over priors,
$$
 I(P;H\mid T)\le E G_n(r)+o(1).
$$
To see this, reveal also whether $|m/n-r|\le n^{-1/3}$. The flag costs $o(1)$ by binomial concentration and the exceptional event contributes $o(1)$ even using $K\log(n+1)$ for the head entropy. On the good event, at each observed $T$ use the fixed-dimensional upper estimate with caps $f_i/(m/n-n^{-1/3})$. The flag depends only on $P,T$, so conditional on them the count law is unchanged. Compactness and continuity give the asserted uniform error.

For the lower bound use the independent tail prior just described, and conditionally on the tail probabilities draw the head proportions from the restricted mixing measure for caps $f_i/r$. Conditioning additionally on the tail probabilities in the sense of the chain rule gives
$$
 I(P;H\mid T)\ge I(P;H\mid T,(P_j)_{j>K})\ge E G_n(r)+o(1).
$$
Indeed the head proportions retain their prescribed prior given the tail parameters and counts. Use the uniform lower estimate on the same good event and nonnegativity elsewhere.

By (3) and the scalar expansion, uniformly for $1-\eta\le r\le1$,
$$
 G_n(r)-\sum_{i\le K}c(nf_i)
 =\tfrac12\log(2\pi e/n)+\log(\sqrt r\,\rho_K(r))+o(1).
$$
Take $n\to\infty$ first in the upper and lower comparisons, then $K\to\infty$. The error in (4) vanishes since $\alpha>1$, and the log density term converges uniformly on the shrinking interval to $\log\rho(1)$. This proves
$$
 R_n=\sum_j c(nf_j)+\tfrac12\log(2\pi e/n)+\log\rho(1)+o(1).
$$
Now (1) gives Claim 2.

### Regret at fixed length

Take $t$ as in Claim 3 (unique by strict increase, with $t\sim n$), $a_j=tf_j$, and independent counts
$$
 \Pr(Y_j=k)=p_{\min(k,a_j)}(k)/S(a_j).
$$
The sum $N=\sum_j Y_j$ is finite almost surely since $\Pr(Y_j>0)\le a_j$ for $a_j<1$. Let $D_j=(Y_j-a_j)_+$ and $D=\sum D_j$. We need both a local limit and control of the excess under that local event.

First,
$$
 E D_j=b(a_j),\qquad b(a)=a s'(a),\qquad
 E D_j^2\le a_j/S(a_j).
$$
The first identity follows by summing $(k-a)p_a(k)$ above $a$ using the Poisson recursion, and the second bound uses the Poisson variance. Thus $\operatorname{Var} D=o(t)$ by independence and dominated convergence against the summable $f_j$. Moreover
$$
 E D=\beta A_s t^\beta+O(\log t)=n-t+O(\log t).
 \tag{5}
$$
Indeed $b$ is bounded, $b(a)=O(a)$ at zero, and between integers $a b'(a)=b(a)(1+\lfloor a\rfloor-a-b(a))$. Thus its variation up to $Ct$ is $O(1+\log t)$ by continuity at integers. Comparing the sum of $b(Ct x^{-\alpha})$ at positive integers to its integral costs that variation on $x\ge1$ plus a bounded term on $(0,1)$. The integral is $\beta A_s t^\beta$ by substitution and integration by parts. The same concentration around $n-t$ at scale $o(\sqrt t)$ in probability holds for $D'=\sum_{j>3}D_j$, since the omitted means are bounded.

For each fixed $j$, $Y_j/t$ tends in law to $f_j U_j^2$. Indeed the scaled masses $t\Pr(Y_j=k)$ converge uniformly on compact subintervals of $0<k/t<f_j$ to $1/(2\sqrt{f_j k/t})$ by Stirling, and this density integrates to one. The corresponding sums from $j>3$ converge in law to their continuous-model sums by truncation, since $E Y_j\le a_j+b(a_j)\le 2a_j$ (use $S\ge1$).

The sum of any two of the first three counts has maximum atom $O(1/t)$. Each atom at $k$ is at most a constant times $1/\sqrt{t(k+1)}$ since $p_k(k)$ maximizes the likelihood. Convolution gives the bound by splitting at the midpoint. Consequently
$$
 \sup_{l\in\mathbb Z_{\ge0}}\left|t\Pr(Y_1+Y_2+Y_3=l)-\rho_3(l/t)\right|\longrightarrow0.
$$
For detail, multiply each of the three mass functions by a continuous cutoff on the scaled coordinate supported inside $(0,f_j)$ and equal to one on $[\epsilon,f_j-\epsilon]$. With cutoffs the result for the corresponding truncated convolution is uniform Riemann summation of continuous compactly supported functions (the translates are uniformly equicontinuous). Removing each cutoff costs at most a constant times its discarded marginal probability after scaling, by the two-count bound. The density version has the same bound by the two-density convolution estimate. Let $\epsilon\downarrow0$ after taking the limit. By independence, bounded continuity of $\rho_3$ extended by zero, and $n/t\to1$, we obtain
$$
 t\Pr(N=n)\to\rho(1).
 \tag{6}
$$
The two-count bound also shows that conditional on $N=n$, the probability that $Y_1/t$ is outside $[\epsilon,f_1-\epsilon]$ has limsup tending to zero with $\epsilon$. The same holds for the other two letters. Any event depending only on counts after the first three has conditional probability bounded by a constant times its unconditional probability by (6) and the three-count bound. In particular $(D'-(n-t))/\sqrt t$ converges to zero in conditional probability. On the three interior events $D=D'$.

For a count vector $k$ summing to $n$, let $M(k)$ be the supremum over admissible $P$ of $\prod_j p_{tP_j}(k_j)$ divided by $\prod_j p_{\min(k_j,a_j)}(k_j)$. This ratio is at most one. Conditionally on $N=n$, it converges to one in probability. Indeed the unconstrained maximizing means $\min(Y_j,a_j)$ sum to $n-D$. Change just the first mean by $\Delta=t-n+D$ to make the sum $t$. On the interior events and with $|\Delta|=o(\sqrt t)$ this stays within the cap and above zero. The log likelihood change is
$$
 Y_1\log(1+\Delta/Y_1)-\Delta=O_\epsilon(\Delta^2/t).
$$
For each fixed interior margin this tends to zero in probability on those events, then the discarded probability can be made arbitrarily small. Thus $E[M(Y)\mid N=n]\to1$.

The independent Poisson likelihood at means $tP_j$ equals $p_t(n)$ times the multinomial likelihood on this slice. Summing over counts gives the exact identity
$$
 \exp R_n^*=\frac{\prod_j S(a_j)}{p_t(n)}
 \Pr(N=n)\,E[M(Y)\mid N=n].
$$
All products converge by the small-mean bounds. By (6) and Stirling,
$$
 R_n^*=\sum_j s(tf_j)+t-n+n\log(n/t)
 +\tfrac12\log(2\pi n)-\log t+\log\rho(1)+o(1).
$$
Applying (1) and $\log t=\log n+o(1)$ proves Claim 3. Dividing the two expansions by $n^\beta$ proves the remaining part of Claim 1.

## Verification

As an algebraic check on the signs and normalizations, consider a fixed finite list of $K\ge3$ positive caps with slack. The head calculation alone at $r=1$ gives $(K-1)\log(n/(2\pi e))/2+\log J(f)+o(1)$. In the regret calculation take $t=n$ since the expected excess is bounded. Formula (6) with $\rho_K$ and the same likelihood adjustment give $(K-1)\log(n/(2\pi))/2+\log J(f)+o(1)$ by (3). Thus the fixed-alphabet gap is $(K-1)/2+o(1)$ nats, correcting the $o(1)$-gap comment under “Pitfalls” in the problem.

I ran this Python 3 floating-point check of the domination in (2) and the count-slice likelihood identity on a capped binary simplex. All assertions passed. The two sums compare direct maximization with the independent Poisson maxima times their likelihood correction, after cancelling scalar normalizers. These examples check finite identities only. The asymptotic claims rest on the arguments above and have no independent review or Lean certification.

```python
from math import comb, exp, factorial, isclose

def poi(x, k):
    return exp(-x)*x**k/factorial(k)

for n in range(1, 41):
    for j in range(1, 17):
        p = j/64
        for k in range(n+1):
            assert comb(n,k)*p**k*(1-p)**(n-k) <= poi(n*p,k)/(1-p)**2
    for t in (n/2, n, n+1):
        # Binary simplex with caps 3/4 and 1/2. The first probability
        # maximizing the likelihood is the projection onto [1/2,3/4].
        direct = sliced = 0.
        for k in range(n+1):
            p = min(.75, max(.5, k/n))
            direct += comb(n,k)*p**k*(1-p)**(n-k)
            mu = (min(k,.75*t), min(n-k,.5*t))
            free = poi(mu[0], k)*poi(mu[1], n-k)
            ratio = exp(sum(mu)-t)
            for u,v,l in zip((p*t,(1-p)*t), mu, (k,n-k)):
                if l:
                    ratio *= (u/v)**l
            assert ratio <= 1+1e-12
            sliced += free*ratio/poi(t,n)
        assert isclose(direct, sliced, rel_tol=1e-12)
```

## Dead ends

Taking time $n$ in the independent count model gives the right leading term. It fails as a general constant-precision argument for regret. The free maximizing means then miss total mass $n$ on the count slice by order $n^\beta$ by (5) and the conditional concentration argument with $t=n$ (center at $\beta A_s n^\beta$). When $\beta>1/2$ this exceeds the square-root scale. Shifting time removes that bias. For expected loss, bounding information differences by total variation times the log of the output range would introduce a spurious $\log n$ in the rare-letter error. Conditioning on the integer part of the square root of the mean removes it.

## References

I searched for “exact asymptotics minimax redundancy regret envelope classes regularly varying Poisson capacity”, “power law envelope redundancy exact constant poissonization” and “envelope classes sharp redundancy Poisson channel expected redundancy”, including recent work. I checked the following primary texts in the linked versions.

- S. Boucheron, A. Garivier and E. Gassiat, [Coding on countably infinite alphabets](https://arxiv.org/pdf/0801.2456), Theorem 6 and Remark 8, give power-law bounds with a logarithmic gap under their hypotheses.
- J. Acharya, A. Jafarpour, A. Orlitsky and A. T. Suresh, [Universal Compression of Envelope Classes: Tight Characterization via Poisson Sampling](https://arxiv.org/pdf/1405.7460), Theorems 14, 18, 19 and Remark 20. Their scalar comparison has logarithmic uncertainty at Poisson length, and their displayed power-law regret bounds are within a factor of four. They explicitly anticipate arbitrarily close factors.
- A. Ben-Hamou, S. Boucheron and E. Gassiat, [Pattern Coding Meets Censoring](https://arxiv.org/pdf/1608.08367), v2, Theorem 5, Proposition 9 and Lemma 10. For regular variation index $\beta\in(0,1)$ Theorem 5 gives order bounds. The expected-loss comparisons use shifted sample sizes and a bounded number of additional scalar terms.

The first-order formulas are close consequences of this prior work. I did not find the uniform information comparison (2) used to recover the simplex density, or the fixed-length regret correction and the two expansions to $o(1)$, in those sources. These refinements are the proposed contribution. This search does not establish priority.
