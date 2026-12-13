---
problem: covert-communication-second-order
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For binary inputs I obtain the logarithmic term with unrestricted keys for all three metrics. With **no key** and equal active divergences, positive variances produce a different law. Under total variation (TV) there is a positive detection floor. Below it the message count stays bounded, at the floor the log count grows like $\sqrt{n/\log n}$, and above it the first correction to the square-root law is **positive** and of order $n^{1/4}\log n$. I also obtain the floor and the expansion above it for fixed false alarm.

## Approach

At equal divergences the warden can recognize a nonvanishing fraction of outputs from the transmitted word's own likelihood, on a set of small null mass. On the remaining outputs the warden can still test the aggregate shift. The proof matches this combined test by bounding the expected shortfall of a random code’s density below a threshold. Estimating the density in total variation before applying the threshold loses too much. Bob's logarithmic coding gain changes the recognizable fraction enough to determine the next term in the covert rate.

## Claims

Use nats and the binary model of `2026-12-02-codex-open-quantum.md`. The Bob and warden rows $P_i,Q_i$ are on finite alphabets with $P_1\ll P_0$, $Q_1\ll Q_0$, $Q_1\ne Q_0$. Restrict to the supports of the innocent rows. Use uniform independent message and key, deterministic encoding and decoding, maximal error $\varepsilon\in(0,1)$ for each pair. Write $D,E$ for the active divergences from the innocent rows at Bob and the warden respectively, $V,W$ for the corresponding active log likelihood variances, and $\chi=\chi^2(Q_1\|Q_0)$. Assume $D>0$ since otherwise $M(1-\varepsilon)\le1$. Write $\Phi,\phi$ for the standard normal CDF and density, $\bar\Phi=1-\Phi$ and
$$
 b=\sqrt V\,\Phi^{-1}(\varepsilon),\qquad
 j=\tfrac12{\bf1}_{V>0},\qquad
 f(x)=Dx+b\sqrt x+j\log x\quad(x\ge1).
$$
Write $M^*$ for the largest feasible message count in the specified key model. Let $R$ be the warden mixture and $N=Q_0^n$. In each case the budget on the metric is $\delta$. For missed detection (MD) the metric is maximum power at size $\alpha$ minus $\alpha$, as in the question. Converses use deterministic tests and constructions withstand randomized tests.

| Metric | Budget | Unrestricted shift $s_0$ |
|---|---|---|
| $D(R\|N)$ | $\delta>0$ | $\sqrt{2\delta}$ |
| $\mathrm{TV}(R,N)$ | $0<\delta<1$ | $2\Phi^{-1}((1+\delta)/2)$ |
| MD | $0<\alpha<1$, $0<\delta<1-\alpha$ | $\Phi^{-1}(1-\alpha)-\Phi^{-1}(1-\alpha-\delta)$ |

1. **[proved]** With unrestricted key, for each metric,
   $$
   \log M^*=f(s_0\sqrt{n/\chi})+O(1).
   $$
   Thus the coefficient of $\log n$ is $1/4$ for $V>0$ and zero otherwise. The same holds keylessly if $D>E$, or if $D=E$, $W=0$ and $b>0$.

For the next two claims take **one key value**, $D=E$ and $V,W>0$. Define
$$
 a=\Phi(b/\sqrt W),\qquad c=\phi(b/\sqrt W)/(2\sqrt W),\qquad h=-\log a.
$$
For $0<r<1$, $s>0$ put
$$
 H(s,r)=1-r\Phi(t-s)-q,\qquad
 (t,q)=
 \begin{cases}
 (s/2-(\log r)/s,\ \bar\Phi(t)) & \text{TV},\\
 (\Phi^{-1}(1-\alpha),\ \alpha)& \text{MD}.
 \end{cases}
$$
Here the TV threshold is computed before $q$. Extend continuously to $s=0$. The floors $H(0,a)$ are $1-a$ and $(1-\alpha)(1-a)$ respectively. For identical channels $a=\varepsilon$.

2. **[proved]** Below the corresponding floor, $M^*$ is uniformly bounded. Above it let $H(s_*,a)=\delta$, $A=s_*/\sqrt\chi$ and let $t_*$ be the threshold at $(s_*,a)$. Then
   $$
   \log M^*= DA\sqrt n+
    \frac{D c\,\Phi(t_*-s_*)}{2\sqrt{A\chi}\,a\phi(t_*-s_*)}
        n^{1/4}\log n+O(n^{1/4}).
   $$
   This first-order coefficient is strictly below the unrestricted one.
3. **[proved]** At the TV floor $\delta=1-a$,
   $$
   \log M^*\sim \frac{\sqrt2 D h}{\sqrt\chi}\sqrt{\frac n{\log n}}.
   $$
   More precisely, with $y=(\log M^*)/D$,
   $$
   \frac{h^2 n}{\chi y^2}=\log y-5\log\log y+
        2\log\frac{h\sqrt a}{c\sqrt{2\pi}}+o(1).
   $$
   At the MD floor I obtain only $\log M^*=O(n^{1/3}(\log n)^{2/3})$.

## Details

### 1. Reliability to bounded additive error

**Converse.** For any message at any key with weight $w$, its decoding cell has $P_0^n$ mass at least $C^{-1}\exp(-f(w\vee1))$. Indeed its true log likelihood against $P_0^n$ is a sum of $w$ independent active terms. For $V>0$ the probability of being at most $Dw+b\sqrt w+C_0$ exceeds $\varepsilon$ by at least $c_0/\sqrt w$ for large $w$, by Berry–Esseen with sufficiently large fixed $C_0$. Intersect with correct decoding and change measure. For $V=0$ take the constant log likelihood and mass $1-\varepsilon$. Bounded weights are covered by enlarging $C$.

Write $m=\log M=f(x)$ using the increasing large-$x$ branch when $M\to\infty$. For a uniform pair let $w$ now denote its random weight. Disjointness at each key implies
$$
 \mathbb E\exp(\kappa(x-w)_+)\le C,\qquad
 \mathbb E(x-w)_+=O(1) . \tag{1}
$$
Indeed $\mathbb E\exp(m-f(w\vee1))\le C$ and $f'\ge D/2$ eventually, so any $0<\kappa<D/2$ works. This avoids a logarithmic loss from discarding small weight classes.

**Construction.** Take any integer $w\to\infty$ with $w\le C_1\sqrt n$. Draw $M_0=\lfloor c_1\exp(f(w))\rfloor$ independent uniform weight-$w$ words, with sufficiently small fixed $c_1>0$. Decode by maximum likelihood with fixed tie breaking. For $V>0$ count as errors all true log likelihoods below $\gamma=Dw+b\sqrt w-C_2$. By Berry–Esseen this costs at most $\varepsilon-c_2/\sqrt w$ for suitable constants. For two supports overlapping in $k$ positions, the probability under the true word of a rival tying or winning while the true likelihood clears $\gamma$ is at most
$$
 C B^k e^{-\gamma}/w \tag{2}
$$
for fixed $B>1$. To see this when $k\le w/2$, condition on the common log likelihood $L$ on the overlap. The two private sums are independent, one drawn from the active law and one from the null. An active sum of length $w-k$ has mass $O(1/\sqrt w)$ in every unit interval by Berry–Esseen. A null sum exceeds or equals $u$ with probability at most $Ce^{-u}/\sqrt w$ by changing to the active law and summing unit intervals starting at $u$. Apply these bounds to the true private sum in intervals starting at $\gamma-L+i$, $i=0,1,\ldots$, and to the rival above each left endpoint. Summation gives $Ce^{L-\gamma}/w$. The shared $L$ is bounded above by a constant times $k$. For $k>w/2$ increase $B$ so (2) exceeds one. If $V=0$, a rival can tie only if all its private positions land in the active support, with probability $e^{-D(w-k)}$ since $P_1/P_0=e^D$ there. No true-word cutoff is needed.

Given the transmitted support, the overlaps with all rivals are independent. For $t\ge1$,
$$
 \mathbb E t^k=\sum_{\ell=0}^w (t-1)^\ell {w\choose\ell}
             \frac{(w)_\ell}{(n)_\ell}
 \le \exp((t-1)w^2/n)
$$
by counting marked subsets, with falling factorials. Thus the sum of $B^k$ over rivals is at most $C_3 M_0$ except with probability $O(1/M_0)$ by Chebyshev, taking $B\ge e^D$. When the sum is at most $C_3 M_0$, the union bound gives error at most $\varepsilon$ by choosing $c_1$ small. Indeed for $V>0$ the rival contribution in (2) sums to at most $C C_3 c_1 e^{C_2}/\sqrt w$, and for $V=0$ the sum is at most $C_3 c_1$. The expected fraction of bad messages is $O(1/M_0)$. With probability $1-O(M_0^{-1/2})$ we can delete at most a fraction $M_0^{-1/2}$ and obtain maximal error at most $\varepsilon$ with $\log M=f(w)+O(1)$. Reassigning decoded deleted labels cannot hurt. This exponentially small change to the mixture will allow us to bound any bounded testing loss in expectation first and select a reliable code afterwards.

### 2. Unrestricted keys and strict advantage

Use the score $S=\sum_i u(Z_i)/\sqrt{n\chi}$ with $u=Q_1/Q_0-1$. Its law at weight $w$ is stochastically increasing in $w$, since tilting a null coordinate by $1+u$ increases expectations of increasing functions of $u$ by nonnegative covariance. For $w=O(\sqrt n)$ its CDF at $t$ is
$$
 \Phi(t-w\sqrt{\chi/n})+O(n^{-1/2}) \tag{3}
$$
uniformly by Berry–Esseen, since variance is $1+O(w/n)$ and the summands before scaling are bounded. First $x=O(\sqrt n)$ for TV and MD. Otherwise on a subsequence with $x/\sqrt n\to\infty$, (1) and bounded conditional score variance give power tending to one at any fixed threshold, violating the budget with a sufficiently high threshold. Now replace $w$ by $\min(w,\lfloor x\rfloor)$ for a power lower bound and use (1), (3). At $t=s_0/2$ for TV or $t=\Phi^{-1}(1-\alpha)+C/\sqrt n$ for MD the test $S>t$ gives power at least $\Phi(x\sqrt{\chi/n}-t)-O(n^{-1/2})$. Its null size is $\bar\Phi(t)+O(n^{-1/2})$, at most $\alpha$ for MD with large enough $C$. The positive derivative of the Gaussian power at $s_0$ implies $x\le s_0\sqrt{n/\chi}+O(1)$. For KL use $D(R\|N)\ge nD(Q_0(1+u\mathbb E w/n)\|Q_0)$ by the chain rule and convexity. Pinsker gives $\mathbb E w=O(\sqrt n)$, then Taylor expansion gives $\mathbb E w\le s_0\sqrt{n/\chi}+O(1)$, sufficient by (1).

For achievability set $w=\lfloor s_0\sqrt{n/\chi}-C\rfloor$. Apply a shared uniform coordinate permutation after removing the bad messages as in §1, preserving every error. The output is the uniform weight mixture $F$ with density $l$ against $N$. Write $G=(Q_0(1+wu/n))^{\otimes n}$ with density $g$. By `2026-12-02-codex-open-quantum.md` Claim 1 and its proof, $\|l-g\|_{L^2(N)}=O(n^{-1/2})$. Also
$$
 l\le C_4(1+n^{-1}\textstyle\sum_i u(Z_i))^w
 \le C_4\exp((w/n)\textstyle\sum_i u(Z_i))\le C_5 g. \tag{4}
$$
The first bound samples positions with replacement and conditions on distinctness, of probability bounded below. The last uses Taylor expansion and $w^2/n=O(1)$. Hence $D(F\|G)\le\int (l-g)^2/g\,dN=O(n^{-1/2})$ by boundedness of $|l/g-1|$. The marginals match, so $D(F\|N)=D(G\|N)+D(F\|G)=\chi w^2/(2n)+O(n^{-1/2})$. For TV and MD, replacing $F$ by $G$ costs $O(n^{-1/2})$. As in the same prior proof, under $N,G$ the log density $\log g$ has Gaussian CDF approximations with means $\mp s^2/2$, variance $s^2$ and error $O(n^{-1/2})$ for $s=w\sqrt{\chi/n}$ near $s_0$. The likelihood tests therefore give metrics $2\Phi(s/2)-1$ and $\Phi(s-\Phi^{-1}(1-\alpha))-\alpha$ to this accuracy, allowing randomized ties. Each derivative at $s_0$ is positive, so a large fixed $C$ suffices.

Under either keyless condition in Claim 1 we can omit the permutation. Before deletion truncate each sampled warden likelihood at log level $(\log M_0+wE)/2$ by setting higher values to zero. The removed mass is exponentially small in $w$ by Hoeffding when $D>E$, and zero when $W=0$ and the cutoff exceeds $wE$. The expected squared $L^2(N)$ error of the truncated sample mean from its expectation is at most $\exp((wE-\log M_0)/2)$ by independence and the cutoff. This is at most $\exp(-\Omega(\sqrt w))$. Markov and §1 give a reliable code within $\exp(-\Omega(\sqrt w))$ in TV of $F$ even after deletion. KL changes by $o(n^{-1/2})$ as well by the finite-alphabet entropy continuity bound and $\|\log N\|_\infty=O(n)$, since here $w\asymp\sqrt n$. This proves Claim 1.

### 3. Keyless converse at equal divergence

Assume the hypotheses of Claim 2. Put $s_x=x\sqrt{\chi/n}$ and
$$
 r_x=a+c\frac{\log x}{\sqrt x}.
$$
For either testing metric, any sequence with $m=f(x)\to\infty$ has
$$
 \text{metric}\ \ge H(s_x,r_x)-O(x^{-1/2}). \tag{5}
$$
Indeed $x=O(\sqrt n)$ by §2. Form the union $U$ of events $\{\ell_i>m\}$ over messages of weight $w_i\ge x/2$, where $\ell_i$ is their warden log likelihood against $N$. Each such event has null probability at most $Ce^{-m}/\sqrt{x}$ by the unit-interval change of measure in §1, now with $W>0$. Thus $N(U)=O(x^{-1/2})$.

Reject on $U$ or $S>t$. For $x/2\le w_i\le 2x$ the acceptance probability under message $i$ is at most
$$
 \Pr_i(\ell_i\le m)\,\Phi(t-w_i\sqrt{\chi/n})+O(x^{-1/2}).
$$
Condition on all active outputs and use Berry–Esseen on the innocent sum. Replacing its variance by one costs $O(w_i/n)$ and replacing the active contribution by its mean costs $O(\sqrt{w_i/n})$ in expected absolute CDF error. Both are $O(x^{-1/2})$ uniformly in $t$. By Berry–Esseen the first factor is at most
$$
 \Phi\left(\frac{m-Dw_i}{\sqrt{W w_i}}\right)+O(x^{-1/2})
 \le r_x+O((1+(x-w_i)_+)/\sqrt x).
$$
The argument decreases in $w_i$ and has derivative $O(1/\sqrt x)$ on this range. At $x$ Taylor expansion gives $r_x+O((\log x)^2/x)$ because $j=1/2$. The second factor is at most $\Phi(t-s_x)+O((x-w_i)_+/\sqrt n)$. For larger weights acceptance is exponentially small by Hoeffding on $\ell_i$, and the total fraction of smaller weights is exponentially small by (1). Averaging gives acceptance at most $r_x\Phi(t-s_x)+O(x^{-1/2})$. Use the TV threshold for $(s_x,r_x)$ and subtract the null size, or use the MD threshold increased by $C/\sqrt x$ to pay for $U$ and the null approximation. This proves (5), even for deterministic tests.

### 4. Matching the warden's test without a key

Take the random code of §1 at weight $w$ and set $s=w\sqrt{\chi/n}$, $r=r_w$, $m_0=\log M_0$. We show existence after deletion with
$$
 \text{metric}\ \le H(s,r)+O(w^{-1/2}). \tag{6}
$$
We need (6) for $s$ in a compact subinterval of $(0,\infty)$ and, for TV only, for $s\asymp1/\sqrt{\log n}$.

Let $L_X$ denote the warden density for a random weight-$w$ support $X$, and $Y$ the average of $M_0$ independent such densities. For $\lambda=1$ in TV or $\lambda=r\exp(st-s^2/2)$ in MD with $t=\Phi^{-1}(1-\alpha)$, it suffices to show
$$
 \mathbb E\int(\lambda-Y)_+\,dN
 \le \int(\lambda-rg)_+\,dN+O(w^{-1/2}). \tag{7}
$$
Indeed TV is the left loss at $\lambda=1$. Power at size $\alpha$ is at most $1-\lambda(1-\alpha)+\int(\lambda-Y)_+\,dN$ by integrating on the acceptance region, also for randomized tests. The right loss is $\lambda N(g<\lambda/r)-rG(g<\lambda/r)$. Here $t$ in the TV case is the threshold at $(s,r)$. The two probabilities equal $\Phi(t)$ and $\Phi(t-s)$ to $O(n^{-1/2})$ with the corresponding TV or MD threshold. For clarity, even for shrinking $s>0$, the log means under $N,G$ are $\mp s^2/2+O(s^3/\sqrt n)$, variances $s^2(1+O(s/\sqrt n))$ and sums of third absolute centered moments $O(s^3/\sqrt n)$ by Taylor expansion. Standardizing and using boundedness of $|z|\phi(z)$ gives uniform CDF error $O(n^{-1/2})$, including left limits. These substitutions give (6) in expectation before deletion. The loss is bounded by $\lambda=O(1)$, so conditioning on the high probability event from §1 increases its expected upper bound by exponentially little. Select a code with loss at most the conditional mean and delete the bad messages, which changes the loss by exponentially little.

**Mean with a fixed cutoff.** Put $l_0=\mathbb E_X L_X{\bf1}_{\log L_X\le m_0}$ with zero densities contributing zero. Then
$$
 \int|l_0-rg|\,dN=O(w^{-1/2}). \tag{8}
$$
Its mass is $r+O(w^{-1/2})$ by the Taylor calculation of §3 with $m_0=f(w)+O(1)$. To compare $l_0$ with its mass times $l$, both laws are exchangeable, so it suffices to compare their output histograms. The histogram is the sum of an independent innocent histogram of size $n-w$ and an active one of size $w$. The cutoff depends only on the latter. Translating the innocent histogram by one transfer of a count between letters changes its law by $O(1/\sqrt{n-w})$ in TV. Indeed, adding one count at letter $z$ gives density $k_z/((n-w+1)Q_0(z))$ against the size-$(n-w+1)$ multinomial law at histogram $k$, with mean absolute deviation from one $O(1/\sqrt{n-w})$. Compare two possible added letters and translate back on the integer lattice. Two independent active histograms differ in expected $\ell^1$ distance by $O(\sqrt w)$ by their variances. Keep the cutoff indicator from the first histogram and replace the added histogram by the independent copy. The integrated absolute error is $O(\sqrt{w/n})$ by telescoping transfers, and the resulting density is exactly the mass times $l$. Now use §2’s $L^2$ estimate and $w=O(\sqrt n)$.

**A cutoff depending on the observed output.** At each output put
$$
 d=\min(1,\max(w^{-1/2},|rg-\lambda|)),\qquad
 T=m_0+\log d.
$$
Let $Y_T$ use the same samples but zero out likelihoods above $e^T$. Write $\mu_T=\mathbb E Y_T$. For outputs with all empirical frequencies within a sufficiently small fixed tolerance of $Q_0$ we have
$$
 0\le l_0-\mu_T\le Cg(1+|\log d|)/\sqrt w,\qquad
 \operatorname{Var}(Y_T)\le Cg d/\sqrt w. \tag{9}
$$
To prove this, for any unit interval $I$ bound
$\mathbb E_X L_X{\bf1}_{\log L_X\in I}\le Cg/\sqrt w$.
As in (4), first take independent indices with replacement and drop the distinctness indicator at bounded cost. Weighting by $L_X$ multiplies by $(1+\sum_i u(Z_i)/n)^w\le Cg$ and changes the index probabilities to ones proportional to $1+u(Z_i)$. Under these probabilities the log factors are bounded on their support and have variance bounded away from zero by continuity at the null frequencies and $W>0$. The unit interval bound follows by Berry–Esseen. Sum it over the cutoff difference for the first inequality of (9). For the second use $\operatorname{Var}(Y_T)\le M_0^{-1}\mathbb E_X L_X^2{\bf1}_{\log L_X\le T}$ and sum intervals downwards from $T$, bounding the extra likelihood factor by $e^{T-i}$ on the $i$th interval.

In both regimes needed here $\int g|\log d|\,dN=O(1)$. For $s$ bounded away from zero, under $G$ the probability $|rg-\lambda|\le u'$ for sufficiently small $u'>0$ is $O(u'+n^{-1/2})$ by the log CDF estimate, since $r,\lambda$ are bounded away from zero. Integrate with $u'=e^{-v}$ up to $v=\tfrac12\log w$. In the shrinking TV regime, $\lambda=1$ and $r\to a<1$, so a fixed small neighborhood requires $\log g$ above a fixed positive number. Its probability is $O(s^2)$ by Chebyshev, enough since $s^2\log w=O(1)$. Atypical frequencies have exponentially small probability under both $N$ and $G$ by Hoeffding. Thus (4), (8), (9) give $\int|\mu_T-rg|\,dN=O(w^{-1/2})$.

Finally $Y\ge Y_T$. In the loss for $Y_T$ replace its mean by $rg$ at the just bounded cost, leaving centered noise $\xi=Y_T-\mu_T$. If $|rg-\lambda|\ge w^{-1/2}$, the expected increase over $(\lambda-rg)_+$ is at most $\mathbb E\xi^2/|rg-\lambda|$. This follows by subtracting the linear part on the side containing $rg$ and bounding the remainder by $|\xi|{\bf1}_{|\xi|\ge |rg-\lambda|}$. Otherwise the increase is at most $\sqrt{\mathbb E\xi^2}$. On typical frequencies (9) bounds these by $Cg/\sqrt w$ and $C\sqrt g/\sqrt w$ respectively. On atypical frequencies simply use the original bounded loss. Integration proves (7).

### 5. Inversion

For $s>0$, $H_s=r\phi(t-s)>0$ and $H_r=-\Phi(t-s)$, since the threshold terms cancel for TV by $r\phi(t-s)=\phi(t)$. The limiting values as $s\to\infty$ are $1$ and $1-\alpha$. Thus (5) rules out unbounded counts below the floor and gives $x=o(\sqrt n)$ at equality. Above the floor the root exists and is unique. Also $H(s,a)>H(s,1)$ there, so $s_*<s_0$.

Above the floor (5) and (6) first imply $x/\sqrt n\to A$ for the optimum, taking any fixed smaller positive shift for achievability. Near $A\sqrt n$ the function $y\mapsto H(y\sqrt{\chi/n},r_y)$ has derivative asymptotic to $a\phi(t_*-s_*)\sqrt{\chi/n}$ for $y/\sqrt n\to A$, since $r'_y=O((\log y)y^{-3/2})$. At $y=A\sqrt n$ its value is
$$
 \delta-\Phi(t_*-s_*)\,\frac{c\log n}{2\sqrt A\,n^{1/4}}+O(n^{-1/4}).
$$
On offsets $O(n^{1/4}\log n)$ the quadratic Taylor error in $(s,r)$ is $O(n^{-1/2}\log^2 n)=o(n^{-1/4})$, and varying $r_y$ over such offsets contributes the same order. Hence the root in $y$ has the offset in Claim 2 divided by $D$, up to $O(n^{1/4})$. The errors in (5), (6) move it by at most $O(n^{1/4})$ by the derivative bound, rounding down for the construction. Applying $f$ proves Claim 2.

At the MD floor, (5) and the positive right derivative in $s$ imply $x\sqrt{\chi/n}=O((\log x)/\sqrt x)$, giving Claim 3's upper bound. At the TV floor write
$$
 H(s,r)=1-r+J(s,r),\qquad
 J(s,r)=r\int_0^s \phi(-(\log r)/v-v/2)\,dv.
$$
For $r\to a$ and $s\downarrow0$, $\log J(s,r)=-(h^2+o(1))/(2s^2)$ by bounding the integral above by the endpoint times $s$ and below using $[s-s^3,s]$. For $y=B\sqrt{n/\log n}$ with $B>0$ fixed,
$$
 J(y\sqrt{\chi/n},r_y)=n^{-h^2/(2B^2\chi)+o(1)},\qquad
 r_y-a=c(\log y)/\sqrt y=n^{-1/4+o(1)}.
$$
Below $B=\sqrt2 h/\sqrt\chi$ the gain $r_y-a$ dominates both $J$ and the error in (6), so the rounded weight works. Above it, $J$ dominates the gain and the error in (5), excluding $x=y$ and all larger $x$ since $H(s_x,r_x)$ is eventually increasing.

For the refinement put $h_r=-\log r$. Substituting $u=h_r/v$ in the integral for $J$ gives
$$
 J=\frac{\sqrt r\,h_r}{\sqrt{2\pi}}
   \int_{h_r/s}^\infty u^{-2}\exp(-u^2/2-h_r^2/(8u^2))\,du
 \sim\frac{\sqrt r\,s^3}{h_r^2\sqrt{2\pi}} e^{-h_r^2/(2s^2)}.
$$
The extra exponential tends to one uniformly on the integration range. Integration by parts gives $\int_z^\infty u^{-2}e^{-u^2/2}\,du\sim z^{-3}e^{-z^2/2}$ since the remainder is at most $3/z^2$ times the integral.

For fixed $K$, choose $u_n$ solving
$h^2 n/(\chi u_n^2)-\log u_n+5\log\log u_n=K$
near the leading equivalent for $x$. Existence and uniqueness there follow by strict decrease and bracketing by any fixed relative perturbations of that equivalent. At $x=u_n$ we have $(h_{r_x}^2-h^2)/s_x^2=o(1)$, hence
$$
 \frac{J(s_x,r_x)}{r_x-a}\longrightarrow
 \frac{\sqrt a\, h}{c\sqrt{2\pi}}e^{-K/2}.
$$
Thus all $K$ above the displayed constant in Claim 3 give achievable rounded weights and all $K$ below it exclude $x\ge u_n$, as the testing errors are $o(r_x-a)$. Rounding, the bounded additive coding loss and replacing $x$ by $f(x)/D=x+O(\sqrt x)$ change the defining left side by $o(1)$ since its derivative is $O((\log x)/x)$ there. Squeezing proves Claim 3.

## Verification

Run `python3 attempts/covert-communication-second-order/code/check_keyless_testing.py` with Python 3.10 or newer. For $Q_0=(1/2,1/4,1/4)$, $Q_1=(0,1/4,3/4)$, $2\le n\le7$, $1\le w\le\min(n,3)$, $M_0=4$, the checker handles 1,026 histogram and threshold cases exactly in rationals. It compares convolution and support enumeration for the fixed cutoff, checks the overlap moment identity at $2,5,25$, and enumerates the law of the empirical likelihood and its truncation at $\lambda=1,2/3,5/4$. It tests the variance and positive-part inequalities using a rational floor $1/4$ in the adaptive cutoff. The preceding binary check `code/check_weight_mixture.py` also passed all 44 instances.

The separate floating-point diagnostics compare derivatives at 18 Gaussian test settings against finite differences (absolute errors below $10^{-8}$) and evaluate $-2\log J(s,a)/(h/s)^2$ by midpoint quadrature with 20,000 panels. For $a=1/2$ and $h/s=8,16,24$ the values are $1.24737,1.07782,1.03879$. These are sanity checks only. The asymptotics rely on the arguments above.

For the frozen `CovertCommunicationSecondOrder.Statement`, take MD in Claim 1. Its $s_0$ is $\Lambda+\Upsilon$ and $b=-\sqrt V\,Q^{-1}(\varepsilon)$. Dividing the log count and the divergence and standard deviation coefficients by $\log 2$ yields the bit convention, with the logarithmic term absorbed by any fixed $\eta n^{1/4}$. The $D=0$ lower bound uses one innocent word. The encoder and decoder with the permutation key are deterministic at each key. This sharpens the previous analytic proof. There is no Lean certification or independent review of the new arguments.

## Dead ends

- Bounding the mean absolute fluctuation after truncation at $M_0$ by the square root of the integrated variance gives only $O(w^{-1/4})$, larger than the effect of Bob's logarithmic gain. The adaptive cutoff controls fluctuations according to distance from the testing threshold.
- At the MD floor the ratio $\lambda/r$ approaches one as $s$ vanishes. The log-gap integral in the proof of (9)'s application can grow like $\log(1/s)$ because typical $g$ is then within order $s$ of the threshold. The resulting error can match the entire gain $r_w-a$. I do not get a matching construction there.
- The proof of (9) uses positive warden variance, while the logarithmic coding gain uses positive Bob variance. Claims 2–3 leave degenerate variances and general nonbinary keyless channels unresolved. For equal divergence and positive warden variance the bounded-key KL impossibility is already in `2026-12-03-codex-attack-covert.md`.

## References and novelty check

I searched for “third-order covert communication DMC finite blocklength”, “covert communication equal divergence keyless second order resolvability”, “keyless covert communication identical channel total variation error probability” and “second order covert communication DMC missed detection”. I checked the following primary texts.

- [Tahmasbi and Bloch, IEEE Trans. Inf. Theory 65, 2190–2212 (2019), author manuscript](https://arxiv.org/pdf/1703.01362), Theorems 1–3, (194)–(197), and the fixed-significance analysis. The KL expansion and TV/MD upper bounds leave $O(\log n)$ undetermined. The displayed key expressions (27), (31) warrant care at equality. In particular a zero leading coefficient does not justify setting $K=1$. In (196) the factor $1+\rho$ multiplies the warden divergence **before** comparing with the message rate, which leaves a positive gap at equality for fixed $\rho>0$.
- [Zhang, Zhou and Li, arXiv:2609.24675v2](https://arxiv.org/html/2609.24675v2), Theorem 2, Remark 2 and the message/key choices in the proof. They match the TV expansion up to $O(\log n)$, allow $o(\sqrt n)$ key length at equality and specify keyless operation under strict advantage. Their construction has $\log(MK)\ge wE+n^{3/8}$ with $w$ the pulse count.
- [Bloch, IEEE Trans. Inf. Theory 62, 2334–2354 (2016), author manuscript](https://arxiv.org/pdf/1503.08778), Corollary 2 and Theorem 3 use vanishing error and divergence. Their first-order normalization does not determine the fixed-error testing floors.

I found no counterpart in these sources to the logarithmic coefficient, the keyless testing expansion or the critical TV law. Priority remains subject to a wider literature search.

Earlier attempts read in full were `2026-12-02-codex-open-quantum.md` and `2026-12-06-claude-opus-5-5-audit-missed-detection.md` (the fixed-weight comparison and permutation argument), `2026-12-03-codex-scheduled.md` (finite-input dispersion), `2026-12-03-codex-attack-covert.md` (union of likelihood events and score test for key-length converses), and `2026-12-06-claude-opus-5-5-average-error-first-order.md` (average error, a different reliability criterion). The new step beyond the key-length converse is to retain both parts of the warden test with their exact joint leading cost and match it without a key.
