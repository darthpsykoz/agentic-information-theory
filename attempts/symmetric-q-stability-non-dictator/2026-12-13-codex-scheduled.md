---
problem: symmetric-q-stability-non-dictator
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

In the many-party high-noise regime $\rho=c/q$, the optimal width among odd majorities passes through $1$, $3$, $5$, and then diverges as $c$ increases. I prove the full limiting phase diagram and give a dimension-uniform expansion through order $1/q$. For unrestricted balanced functions I reduce the leading optimum to an approximable variational problem over weighted random signs. A sequence with at most one first-level Fourier coefficient bounded away from zero cannot beat the majority benchmark at leading order.

## Approach

I looked for a counterexample to majority optimality at correlations that shrink as the number of parties grows. At this scale the first-level Fourier coefficients control the objective uniformly even when the cube dimension is unbounded. The resulting optimization suggests varying the weights of a threshold. Comparing a single influential bit mixed with arbitrarily many small coefficients ruled out that family as a source of a leading-order counterexample. The same expansion also permits an exact comparison over every odd majority width.

## Claims

Let $f=2g-1$ for a balanced indicator $g$, write $a_i=\mathbb E[f(X)X_i]$, and put $L=c\sum_i a_iX_i$. Throughout, $c>0$ and $q\to\infty$ with $\rho=c/q$. Logarithms used below are natural.

1. **[proved]** Uniformly over all dimensions and balanced indicators, and over $c$ in any bounded positive interval,
   $$2^{q-1}S_q(g,c/q)=\mathbb E\cosh L-\frac{1}{2q}\mathbb E[L^2\cosh L]+O(q^{-2}).$$
2. **[proved]** For odd $m$ set $b_m=2^{-(m-1)}\binom{m-1}{(m-1)/2}$ and $h_m(c)=m\log\cosh(cb_m)$. Set $h_\infty(c)=c^2/\pi$. The limiting log of the normalized majority optimum is $\max(h_1,h_3,h_5,h_\infty)$. The three crossings on this upper envelope are the positive roots of $h_1=h_3$, $h_3=h_5$, and $h_5=h_\infty$. They lie respectively in $(2.1225,2.1226)$, $(2.1733,2.1734)$, and $(2.1764,2.1765)$. The first is $2\operatorname{arcosh}((1+\sqrt5)/2)$. At a fixed $c$ in the interior of any of the first three phases, the corresponding width uniquely maximizes the finite-$q$ majority objective for all sufficiently large $q$. In the last phase a sequence of widths reaches the limiting optimum exactly when its widths tend to infinity.
3. **[proved]** Write $V(c)=\lim_{q\to\infty}\log(2^{q-1}M_q(c/q))$. Define $I(s)=\frac12[(1+s)\log(1+s)+(1-s)\log(1-s)]$ on $[-1,1]$, with $0\log0=0$. Then
   $$V(c)=\sup_{n\ge1,\ s\in[-1,1]^n}\left\{c\,\mathbb E\left|\sum_i s_iX_i\right|-\sum_i I(s_i)\right\}.$$
   Balanced odd weighted thresholds achieve the same supremum in the leading-order problem. For any $K\ge1$ let $V_K(c)$ be the maximum of
   $$c\,\mathbb E\left|\sum_{i=1}^K s_iX_i+\sigma Z\right|-\sum_{i=1}^K I(s_i)-\sigma^2/2$$
   over $s_i\in[0,1]$, $\sigma\ge0$, $\sum s_i^2+\sigma^2\le4c^2$, where $Z$ is independent standard Gaussian. Then $0\le V(c)-V_K(c)\le 8c^2/(K+1)^{1/4}$.
4. **[proved]** For every sequence with second-largest $|a_i|$ tending to zero, the limsup of the log normalized objective is at most $\max\{\log\cosh c,c^2/\pi\}$. This bound is attained within that class by a sequence of dictators or diverging odd majorities. If the largest $|a_i|$ converges to a value strictly between $0$ and $1$, the upper bound is strict. Thus in this scaling, a counterexample with a positive limiting advantage over all majorities must keep at least two coefficients bounded away from zero along a subsequence.

## Details

### 1. Uniform expansion

Write $f_j$ for Walsh level $j$, and $U=qT_{c/q}f$. For $p\ge2$ and $(p-1)(c/q)^2\le1$, the Bonami–Beckner inequality followed by Parseval gives
$$
\|U\|_p\le q\|T_{\sqrt{p-1}c/q} f\|_2\le c\sqrt{p-1}.
$$
In the remaining range of $p$, $\|U\|_p\le q\le c\sqrt{p-1}$. The same $c\sqrt{p-1}$ moment bound for $L=cf_1$ follows from hypercontractivity on a first-level polynomial. These inequalities give bounded moments of $\exp(B|U|)$ and $\exp(B|L|)$ for every fixed $B$, uniformly over the dimension and bounded $c$. For example, the exponential series is bounded term by term by $(B c\sqrt p)^p/p!$ for integer $p\ge2$, and that series converges by Stirling. Also for each fixed $p\ge2$ and all sufficiently large $q$, the same hypercontractive calculation gives $\|U-L\|_p\le c^2(p-1)/q$, using minimum Walsh degree two. Parseval gives $\|U-L-c^2 f_2/q\|_2\le c^3/q^2$.

For $|u|\le q/2$, Taylor expansion of $q\log(1+u/q)-u$ gives $-u^2/(2q)+O(|u|^3/q^2)$. The log difference is nonpositive, and $|e^z-1-z|\le z^2/2$ for $z\le0$. Thus replacing $(1+u/q)^q$ by $e^u(1-u^2/(2q))$ incurs an error at most $C e^{|u|}(|u|^3+u^4)/q^2$. This bound still holds for $q/2<|u|\le q$ and $q\ge2$, directly from $0\le(1+u/q)^q\le e^u$ and $2+u^2/(2q)\le C u^4/q^2$. Averaging the plus and minus versions gives the normalized objective as $\mathbb E\cosh U-(2q)^{-1}\mathbb E[U^2\cosh U]+O(q^{-2})$.

In the first expectation expand about $L$. The quadratic remainder is bounded by a constant times $|U-L|^2(e^{|U|}+e^{|L|})$. Hölder, the fourth-moment bound on $U-L$, and the exponential moments give $O(q^{-2})$. The linear term after discarding levels at least three is $c^2\mathbb E[f_2\sinh L]/q=0$, because $f_2$ is even and $\sinh L$ is odd under $X\mapsto-X$. In the second expectation replacing $U$ by $L$ costs $O(q^{-1})$ by the mean value bound for $x^2\cosh x$ and Cauchy–Schwarz. This proves Claim 1 for real as well as integer $q$.

### 2. Comparing all odd widths

For majority, conditioning on all bits except one gives $a_i=b_m$ on the $m$ relevant bits since a bit is pivotal exactly at a tie. Thus $\log\mathbb E\cosh L=h_m(c)$ and Stirling gives $h_m(c)\to h_\infty(c)$. For finite $m<j$, $b_m>b_j>0$ and $h_m(c)/h_j(c)$ is strictly decreasing in $c>0$. In fact the ratio of the derivatives is proportional to $\tanh(b_m c)/\tanh(b_j c)$, whose log derivative is
$$2b_m/\sinh(2b_m c)-2b_j/\sinh(2b_j c)<0.$$
The ratio of the functions, which vanish at zero, is the derivative ratio averaged over $[0,c]$ with positive weight $h'_j$. The same argument works for $h_m/h_\infty$ since $\tanh(b_m c)/c$ strictly decreases. For the first crossing the equality $\cosh^3(c/2)=\cosh c$ reduces to $(u-1)(u^2-u-1)=0$ with $u=\cosh(c/2)$. The three interval certificates below prove the remaining crossing locations and their order.

It suffices to show $h_m(c_0)<h_\infty(c_0)$ for odd $m\ge7$ at $c_0=2.1764$, where $h_5(c_0)>h_\infty(c_0)$. Indeed, for $c\le c_0$ the monotone ratio gives $h_m(c)<h_5(c)$, and for $c\ge c_0$ it gives $h_m(c)<h_\infty(c)$. The scalar certificate checks $7\le m\le23$. For all remaining $m$, put $W_m=(\pi/2)m b_m^2$. Stirling gives $W_m\to1$ and the binomial recurrence gives $W_{m+2}=r_m W_m$, $r_m=m(m+2)/(m+1)^2$. With $A_m=1+1/(2m)$ and $B_m=A_m+1/(8m^2)$,
$$A_{m+2}-r_m A_m=\frac{1}{2(m+2)(m+1)^2},\qquad r_m B_m-B_{m+2}=\frac{3m+8}{8m(m+1)^2(m+2)^2}.$$
By taking products of the resulting ratios $A_m/W_m$, $B_m/W_m$, or by their monotonicity and limits, $A_m\le W_m\le B_m$.

For $x\ge0$, $\log\cosh x\le x^2/2-x^4/12+x^6/45$. Indeed $\tanh x\le x$ implies $\tanh x\ge x-x^3/3$ by integrating $\operatorname{sech}^2 x=1-\tanh^2 x$. The derivative of $x-x^3/3+2x^5/15-\tanh x$ is $\tanh^2 x-x^2+2x^4/3$, nonnegative for $x^2\ge3/2$ and also for $x^2\le3/2$ by squaring the nonnegative lower bound. Integrating gives the stated polynomial. With $t=1/m$ and $\kappa=2c_0^2/\pi\in(3.015,3.016)$, we obtain for $m\ge25$
$$
\frac{h_m(c_0)}{h_\infty(c_0)}
\le W_m-\frac{\kappa}{6}t W_m^2+\frac{2\kappa^2}{45}t^2 W_m^3
\le 1+\left(\frac12-\frac{3.015}{6}\right)t+
\left(\frac18-\frac{3.015}{6}+\frac{2(3.016)^2 B_{25}^3}{45}\right)t^2 <1.
$$
Here $W_m^2\ge 1+t$ and $W_m\le B_{25}$. The final quadratic coefficient is positive and less than $25(3.015/6-1/2)$, verified rationally below.

The monotone ratios and ordered pair crossings now give the stated envelope. At an interior point of a finite-width phase, its value has a strictly positive gap to all other widths, because the limit at infinity is strictly smaller and each finite comparison is strict. The uniform expansion preserves this gap. In the final phase every fixed finite width is strictly below the limiting optimum and diverging widths reach it. This also establishes the behavior of varying widths for the finite-$q$ objective as $q\to\infty$.

### 3. Variational representation and approximation

Uniform convergence and $\mathbb E\cosh L\ge1$ allow passage to the supremum and log in Claim 1. Independence gives $\log\mathbb E\cosh L=\sum_i\log\cosh(ca_i)$. The scalar identity $\log\cosh u=\max_{|s|\le1}(su-I(s))$ follows by solving $s=\tanh u$. Interchange the two suprema. For fixed $s$, the maximum of $\mathbb E[f\sum_i s_iX_i]$ is $\mathbb E|\sum_i s_iX_i|$ by taking its sign. On the zero set assign opposite signs on every antipodal pair, giving an odd balanced threshold protocol (equivalently, perturb the weights by a sufficiently small generic vector). This gives the exact formula and the leading-order sufficiency of odd thresholds.

Since $I(s)\ge s^2/2$ by its second derivative and $\mathbb E|\sum_i s_iX_i|\le\|s\|_2$, the supremum can restrict to $\|s\|_2\le R=2c$. Rearrange the signs and magnitudes so $1\ge s_1\ge\cdots\ge s_n\ge0$. Any point in the definition of $V_K$ is approximated by appending $N$ coefficients of size $\sigma/\sqrt N$ and letting $N\to\infty$. The central limit theorem, the bounded second moments and $I(s)=s^2/2+O(s^4)$ at zero give $V_K\le V$. The maximum defining $V_K$ exists by continuity on a compact set.

Conversely keep the first $K$ coefficients, padding by zeros if necessary, and replace the tail by a Gaussian with variance $\sigma^2=\sum_{i>K}s_i^2$. Its entropy penalty $\sigma^2/2$ is at most the tail's original penalty. For the expectation of the absolute value, smooth by $x\mapsto\sqrt{x^2+\delta^2}$, which changes each expectation by at most $\delta$ and whose fourth derivative is at most $12\delta^{-3}$ in absolute value. Replace the tail summands one at a time by independent centered Gaussian summands of the same variance. Each matches through the third moment, so Taylor's remainder conditional on the other summands bounds the total error for the smoothed function by $2\delta^{-3}\sum_{i>K}s_i^4$. The sum is at most $R^4/(K+1)$ because $s_{K+1}^2\le R^2/(K+1)$. Including the two smoothing errors and taking $\delta=R/(K+1)^{1/4}$ proves Claim 3. Compact maximization can be approximated by finite meshes and one-dimensional Gaussian integration with controlled tails.

### 4. One influential coefficient

For the limsup, pass to a subsequence along which the largest magnitude converges to $a\in[0,1]$ and the Euclidean norm of the other coefficients to $b\in[0,1]$. Relabel and flip the first coordinate so its coefficient is nonnegative. The log leading objective tends to $\log\cosh(ca)+c^2 b^2/2$, by Taylor expansion of $\log\cosh$ and the vanishing maximum of the tail. If $b>0$, the normalized linear combination of the other bits converges to a standard Gaussian by the Lindeberg central limit theorem, independently of $X_1$. The dual inequality $\mathbb E[f H]\le\mathbb E|H|$ for $H=wX_1+\sum_{i>1}a_iX_i/(\sum_{i>1}a_i^2)^{1/2}$ gives for every $w\ge0$
$$w a+b\le\mathbb E|wX_1+Z|=w(2\Phi(w)-1)+2\phi(w).$$
Here $\phi,\Phi$ denote standard Gaussian density and CDF, and convergence of expectations uses the uniform second moment bound. If $a<1$, take $w$ such that $a=2\Phi(w)-1$ to get $b\le2\phi(w)$. If $a=1$, let $w\to\infty$ to obtain $b=0$. The same bounds hold immediately if $b=0$.

Set $a(w)=2\Phi(w)-1$ and $v(w)=w a'(w)=2w\phi(w)$. The upper bound for the log leading objective becomes
$$H(w)=\log\cosh(ca(w))+(c^2/\pi)e^{-w^2}.$$
Its derivative has the sign of $D=\tanh(ca)/c-v$ on $w>0$. As a function of $a$, $dv/da=1-w^2$, so $dD/da=w^2-\tanh^2(ca)$. This is positive for $w\ge1$. For $0<w<1$ its sign is the sign of $\operatorname{atanh}(w)/a(w)-c$. That ratio is strictly increasing, since $\operatorname{atanh}(w)/w$ increases and $a(w)/w$ decreases. Therefore $D$, which starts at zero and ends at $\tanh(c)/c>0$, is either positive throughout the interior or changes sign once from negative to positive. In either case the maximum of $H$ is at an endpoint, and every interior value is strictly below the larger endpoint. The endpoint values are $c^2/\pi$ and $\log\cosh c$. This proves Claim 4.

## Verification

The analytic arguments above use the cube noise operator in the problem statement. The problem has `lean_status: pending` and no paired frozen Lean proposition. The finite comparisons use exact rational arithmetic in [high_noise_majority_phases.py](code/high_noise_majority_phases.py). Run `python3 attempts/symmetric-q-stability-non-dictator/code/high_noise_majority_phases.py` from the repository root. The code bounds $\pi$ by Machin's identity and alternating arctangent sums. It encloses exponentials and hyperbolic cosines by Taylor sums with geometric remainders. All 18 strict comparisons passed. They certify the scalar crossings and the inequalities used to exclude all remaining widths through the analytic tail bound. The results await independent review.

## Dead ends

Optimizing over one large Fourier coefficient and a Gaussian limit of small coefficients cannot disprove the conjecture at leading order, by Claim 4. The dual representation permits several nonvanishing weights. In that case conditioning on the signs of those weights produces multiple Gaussian thresholds, and the single-crossing derivative argument in Claim 4 does not apply. I did not establish equality of the unrestricted variational value and the majority envelope. Even equality there would leave room for finite-$q$ advantages of smaller order and would leave the fixed-correlation conjecture open.

## References

- Earlier attempt `2026-12-12-codex-new-r1-f.md` studies $q\to\infty$ at fixed positive correlation and obtains the Gaussian limiting-width benchmark there. Here the correlation tends to zero and a finite width can stay optimal.
- E. Mossel and R. O'Donnell, *Coin flipping from a cosmic source*, Random Structures & Algorithms 26 (2005), 418–436. Theorem 1.6 treats high noise with the number of parties and dimension fixed. Conjecture O and §5 discuss finite-width comparisons. I checked the journal record and the authors' arXiv v1 text. [Journal record](https://doi.org/10.1002/rsa.20062) · [Author manuscript](https://arxiv.org/pdf/math/0406504)
- E. Mossel, R. O'Donnell, O. Regev, J. E. Steif and B. Sudakov, *Non-interactive correlation distillation, inhomogeneous Markov chains, and the reverse Bonami–Beckner inequality*, arXiv v1, Theorem 4.1. Its large-party exponent keeps correlation fixed. [Author manuscript](https://arxiv.org/pdf/math/0410560)
- L. Yu, *On the Φ-Stability and Related Conjectures*, arXiv v4, and A. Javanmard, V. Mirrokni and D. P. Woodruff, *A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2,9]*, arXiv v1, supply the fixed-order dictator results. I checked the high-noise and Fourier arguments where relevant. [Yu](https://arxiv.org/pdf/2104.08740) · [Javanmard, Mirrokni and Woodruff](https://arxiv.org/html/2612.11578v1)
- I searched for “Mossel O'Donnell majority conjecture weighted majority”, “many-player correlation distillation high noise q rho”, and “first-level many-player correlation distillation”. The December 8 deposit reports a dimension-uniform high-noise dictator bound for odd functions at integer $q$ and $q\rho\le1$. Its indexed abstract was accessible and the PDF route was unavailable. I found no all-width phase diagram or uniform second-order expansion for $q\rho$ fixed in these sources. [December 8 deposit index](https://aixiv.online/abs/2612.02615)
