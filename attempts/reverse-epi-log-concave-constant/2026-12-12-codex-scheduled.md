---
problem: reverse-epi-log-concave-constant
date: 2026-12-12
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

The sharp reverse entropy power constant is 2 when the independent summands have monotone log-concave densities on oppositely oriented half-lines. The proof gives the stronger additive inequality for exponentiated entropy at every positive Rényi order, classifies equality, and gives a Shannon deficit bound. A lattice version establishes the monotone half-line case of the discrete Rogers–Shephard question and gives a sharp correction at order infinity. For two arbitrary log-concave laws, a different argument gives a bound with a penalty for the overlap of their densities.

## Approach

I first tried the stronger two-law inequality in Han, Zhan, Zhou, and Zhu, §VIII.A (60). A perspective interpolation with different densities leaves a weighted overlap at one endpoint. For half-line inputs I instead split the difference by sign. Each conditional magnitude is then a mixture of residual lifetimes of one input. Log-concavity gives an ordered density ratio, which controls each conditional Rényi entropy before the two signs are recombined.

## Claims

1. **[proved]** Let $X,Y$ be independent with nonincreasing log-concave densities supported on $[0,\infty)$. Write $L_p(Z)=\exp(h_p(Z))$, where $h_1=h$ is differential Shannon entropy and $h_\infty$ is min-entropy. Then
   $$
   L_p(X-Y)\le L_p(X)+L_p(Y),\qquad 0<p\le\infty.
   $$
   Equality at any one of these orders holds exactly when both laws are exponential on this half-line, with arbitrary positive scales. Consequently the sharp Shannon entropy power constant in this class is 2, with equality exactly at equal-scale exponentials. Separate translations of the summands preserve these statements.

2. **[proved]** In Claim 1 let $d$ be the density of $D=X-Y$, let $f,g$ be the input densities, and set $r=L_1(X)/(L_1(X)+L_1(Y))$. Form a probability density $m$ by putting $r f(z)$ on $z>0$ and $(1-r)g(-z)$ on $z<0$. Then
   $$
   \log(L_1(X)+L_1(Y))-h(D)\ge D_{\rm KL}(d\|m)\ge \tfrac12\|d-m\|_1^2.
   $$

3. **[proved]** Let $X,Y$ be independent on $\mathbb Z_{\ge0}$, with nonincreasing log-concave mass functions and interval supports starting at zero. With $L_p^{\rm d}(Z)=\exp(H_p(Z))$ for discrete Rényi entropy,
   $$
   L_p^{\rm d}(X-Y)\le L_p^{\rm d}(X)+L_p^{\rm d}(Y),\qquad 0<p\le\infty.
   $$
   With a common law the sharp bound on $H_p(X-Y)-H_p(X)$ is $\log 2$ for each such order. For $p=\infty$ there is the stronger inequality
   $$
   L_\infty^{\rm d}(X-Y)\le L_\infty^{\rm d}(X)+L_\infty^{\rm d}(Y)-1.
   $$
   Equality in the last inequality holds for any pair of geometric laws, and these are the only nondegenerate equality pairs. Either input being a point mass also gives equality.

4. **[proved]** Let $X,Y$ have arbitrary independent log-concave densities $f,g$ on $\mathbb R$ and let $a,b>0$ satisfy $a+b=1$. Then for $1\le p\le\infty$,
   $$
   h_p(aX-bY)\le a h_p(X)+b h_p(Y)-\log\int_{\mathbb R} f(x)^b g(x)^a\,dx.
   $$
   The overlap on the right can be maximized over relative translations of the densities. In particular, for original inputs $U,V$, define $X=U/a$, $Y=V/b$ and take $a=L_p(U)/(L_p(U)+L_p(V))$. Dividing $L_p(U)+L_p(V)$ by the optimized overlap gives an upper bound on $L_p(U-V)$.

## Details

### 1. The sign-conditioned laws

Let $q=\Pr(X>Y)$. The supports of $f$ and $g$ are intervals beginning at zero, with positive densities on their interiors, so $0<q<1$. If $u$ is the density of $D\mid D>0$, then for $x>0$ where $f(x)>0$,
$$
\frac{u(x)}{f(x)}=\frac{1}{q}\int_0^\infty g(y)\frac{f(x+y)}{f(x)}\,dy.
$$
The quotient inside the integral is nonincreasing in $x$ for each $y\ge0$. This follows from the decreasing increments of the concave function $\log f$ on its support. When $x+y$ passes the support endpoint the quotient drops to zero. Also $u$ vanishes wherever $f$ does on the half-line. Thus $u-f$ changes sign at most once from nonnegative to nonpositive. Applying the same argument with $X,Y$ exchanged compares the density $v$ of $-D\mid D<0$ to $g$.

Here is the entropy consequence of the sign change. If $u$ and $f$ differ on a set of positive measure, both the positive and the negative parts of $u-f$ have positive mass. Choose a crossing location $c$, and let $k=f(c)$, using an intermediate value between the two one-sided limits if needed. By monotonicity, $u$ and $f$ are both at least $k$ to the left of the crossing wherever $u>f$, and both at most $k$ to its right wherever $u<f$. We have $k>0$ because the negative part lies inside the positive support of $f$. For any strictly convex $\phi$ differentiable at $k$, the inequality
$$
\phi(u)-\phi(f)\ge\phi'(k)(u-f)
$$
holds pointwise, strictly wherever the two densities differ. Integration uses $\int(u-f)=0$. With $\phi(s)=s^p$ for $p>1$, $-s^p$ for $0<p<1$, and $s\log s$ for $p=1$, it gives $h_p(u)<h_p(f)$ for distinct laws. All integrals are finite. Each integrable log-concave density here is bounded and has an exponential upper envelope on its infinite tail, by extending a strictly descending secant of its log-density. The envelopes transfer to the conditional densities because $u(x)\le f(x)/q$ and $v(x)\le g(x)/(1-q)$. For $p=\infty$, the conditional densities are nonincreasing and their suprema are their right limits at zero. The nonincreasing ratio and its normalization give $u(0+)\ge f(0+)$. If the two peaks agree then $u/f\le 1$ throughout the common positive support of $f$ and normalization forces $u=f$. The same conclusions hold for $v,g$.

For disjoint components with entropy lengths $L_+$ and $L_-$ and masses $q$ and $1-q$, the combined entropy length is at most $L_++L_-$, with equality exactly at $q=L_+/(L_++L_-)$. For finite $p\ne1$, put $r_p=L_+/(L_++L_-)$. The power integral is
$$
(L_++L_-)^{1-p}
\left[r_p(q/r_p)^p+(1-r_p)((1-q)/(1-r_p))^p\right].
$$
The bracket is at least 1 for $p>1$ and at most 1 for $p<1$ by strict Jensen. For Shannon entropy, the gap in the logarithms is the Bernoulli relative entropy of $q$ from $r_1$. For min-entropy, the length is the smaller of $L_+/q$ and $L_-/(1-q)$, which proves the same conclusion. This disjoint-component argument also applies to counting measure. For $D$, use $L_+=L_p(u)$ and $L_-=L_p(v)$, then apply the conditional comparisons.

For equality, $u=f$ and $v=g$ are necessary at each order. If $u=f$, the integral defining $u/f$ is constant on the interior of the support of $f$. For any two rational $x_1<x_2$ in that interior, the difference of the two integrands is nonnegative and integrates to zero with respect to $g(y)\,dy$. Taking a countable intersection, for almost every $y$ under $g$, $f(x+y)/f(x)$ is constant over rational interior $x$. If the support of $f$ had finite upper endpoint $B$, then for such a $y$ with $0<y<B$, the quotient would be positive for $x<B-y$ and zero for $x>B-y$. The interval support of $g$ gives positive mass to sufficiently small $y>0$, ruling this out. For infinite support, continuity on $(0,\infty)$ extends constancy to all $x>0$. Fix one such $y>0$. The increments of $\log f$ over length $y$ are constant, so its almost-everywhere derivative is $y$-periodic. Concavity makes that derivative nonincreasing, hence constant, and integrability forces a strictly negative slope. This proves the exponential conclusion for $f$ and the argument for $g$ is identical.

For $X,Y$ exponential with scales $s,t$, the two signs of $D$ have probabilities $s/(s+t)$ and $t/(s+t)$, with conditional magnitudes of scales $s,t$ respectively. Entropy lengths of exponential laws are proportional to their scales at each order, so all inequalities are equalities. Squaring the Shannon length inequality and using $(L_1(X)+L_1(Y))^2\le 2(L_1(X)^2+L_1(Y)^2)$ gives the claimed sharp power bound and its equality case.

### 2. The Shannon deficit

The sign change in Claim 1 gives $\int_0^x u\ge\int_0^x f$ at every $x$, so integrals of nondecreasing functions against $u$ are bounded above by their integrals against $f$. This follows, for example, by the coupled quantiles. Apply it to $-\log f$, bounded below on the support and extended by $+\infty$ beyond the support. Its expectation under $f$ is finite. Hence the cross entropy of $u$ against $f$ is at most $h(X)$, and the cross entropy of $v$ against $g$ is at most $h(Y)$. As $-\log r+h(X)=-\log(1-r)+h(Y)=\log(L_1(X)+L_1(Y))$, the cross entropy of $d$ against $m$ has the same upper bound. Subtract $h(D)$ and apply Pinsker's inequality in nats.

### 3. The lattice tie

For mass functions $f_i,g_j$ on the nonnegative integers, each quotient $f_{i+j}/f_i$ is nonincreasing in $i$ on the positive support, since the adjacent quotients of a log-concave sequence are nonincreasing. The same conditional quotient argument and convex comparison therefore apply with counting measure. The summability needed for the entropy calculations follows from eventual geometric decay for infinite log-concave supports. Split $D$ into $D\ge0$ and $D<0$. On the first event the residual is $X-Y$ after conditioning on $X\ge Y$; on the second, $Y-X-1$ is the residual after conditioning on $Y\ge X+1$. The shifted thresholds $j$ and $j+1$ both yield the nonincreasing quotient. An event of zero mass can be omitted. The disjoint-component bound proves the assertion for every order.

For the stronger min-entropy statement use both *inclusive* events. Write $d_0=\Pr(D=0)$, $q_+=\Pr(D\ge0)$ and $q_-=\Pr(D\le0)$. The mass of $D$ is nonincreasing on each outward ray and its maximum is $d_0>0$. The inclusive conditional masses at zero obey $d_0/q_+\ge f_0$ and $d_0/q_-\ge g_0$ by the ratio argument. Adding after division by the input peaks gives
$$
1+d_0=q_++q_-\le d_0(1/f_0+1/g_0).
$$
In equality the two inclusive conditional laws equal the respective inputs. When both inputs have support at 1, constancy of the mixture quotient forces the individual shift-by-one quotient to be constant because its weight is positive. That constant is positive, so finite supports are impossible and the adjacent quotients of both inputs are constant. Conversely geometric laws have constant conditional quotients by memorylessness and give equality. If either input is a point mass the difference is a translate or reflection of the other, and the correction is exact.

For sharpness of the common-law bound, let both inputs have mass $(1-\rho)\rho^k$ at $k\ge0$. Then $\Pr(D=k)=(1-\rho)\rho^{|k|}/(1+\rho)$. For $p\ne1,\infty$,
$$
\frac{L_p^{\rm d}(D)}{L_p^{\rm d}(X)}
=\left(\frac{1+\rho^p}{(1+\rho)^p}\right)^{1/(1-p)}
\ \longrightarrow\ 2
\qquad(\rho\uparrow1).
$$
For $p=\infty$ the ratio is $1+\rho$. For $p=1$ its logarithm is $\log(1+\rho)-\rho\log\rho/(1+\rho)$, by taking the derivative in $p$ at 1 or by direct summation.

### 4. Interpolation between two densities

Suppose $B=\int f^b g^a>0$, since zero overlap gives a vacuous bound. For $t\ge0$ set $r_t=b+at$, $s_t=a+bt$, and for each $z$ define
$$
F_z(t)=\int_{\mathbb R} f\left(\frac{bx+tz}{r_t}\right)^{r_t}
                      g\left(\frac{ax-tz}{s_t}\right)^{s_t}\,dx.
$$
The logarithm of the integrand is a sum of concave perspectives in $(x,t)$, with $\log 0=-\infty$, so Prékopa's theorem makes $F_z$ log-concave. At $t=0$ it equals $B$. At $t=1$ it equals the density $w(z)$ of $aX-bY$, by the determinant-one transformation $x=X+Y$, $z=aX-bY$. For $p>1$, log-concavity gives $w(z)^p\ge B^{p-1}F_z(p)$, including points where $w(z)=0$.

For $u>0$, write $I_f(u)=\int f^u$, and similarly for $g$. Changing variables to $(bx+tz)/r_t,(ax-tz)/s_t$ gives
$$
\int F_z(t)\,dz=\frac{r_t s_t}{t}I_f(r_t)I_g(s_t)\qquad(t>0).
$$
Each function $u\mapsto\log(u I_f(u))$ is concave by Prékopa applied to $f(x/u)^u$, and $I_f(1)=1$. The convex combinations defining $r_p,s_p$ give
$$
r_p I_f(r_p)\ge (p I_f(p))^a,\qquad
s_p I_g(s_p)\ge (p I_g(p))^b.
$$
Combining these facts yields $\int w^p\ge B^{p-1} I_f(p)^a I_g(p)^b$. Taking logs and dividing by $1-p$ proves the bound. The endpoints follow by continuity in order. Boundedness and exponential upper envelopes ensure dominations at $p=1$, and the standard $L^p$-to-$L^\infty$ limit gives the other endpoint. Relative translations only translate the output. The overlap is continuous and tends to zero at infinite shifts, by the integrability, boundedness, and exponential upper envelopes of the two powered densities. Thus a positive maximum is attained.

## Verification

This is a written mathematical proof of restricted results. The problem catalog marks its Lean statement as pending, and no paired frozen statement was found in `lean/InfoTheory/Problems/`. The general value remains open. The exact-arithmetic checks below passed on 12,769 lattice pairs and 1,088 translated uniform pairs. They exercise the sign allocations, quotient order, tie correction, and order-two formulas on finite examples. They are supplementary checks and the arguments above establish the inequalities for the full stated classes.

```python
from collections import defaultdict
from fractions import Fraction as Q
from itertools import accumulate, combinations_with_replacement, product

laws = set()
for size in range(1, 6):
    for ascending in combinations_with_replacement(range(1, 7), size):
        weights = ascending[::-1]
        if all(b*b >= a*c for a, b, c in zip(weights, weights[1:], weights[2:])):
            laws.add(tuple(Q(weight, sum(weights)) for weight in weights))

for f, g in product(laws, repeat=2):
    d = defaultdict(Q)
    for (i, x), (j, y) in product(enumerate(f), enumerate(g)):
        d[i-j] += x*y
    d0 = d[0]
    assert d0 == max(d.values())
    assert 1/d0 <= 1/f[0] + 1/g[0] - 1
    collision = sum(z*z for z in d.values())
    length_sum = 1/sum(x*x for x in f) + 1/sum(y*y for y in g)
    assert collision * length_sum >= 1
    assert (collision+d0*d0) * length_sum >= (1+d0)**2
    for ref, sign, offset in ((f, 1, 0), (g, -1, 0), (g, -1, 1)):
        ray = [d.get(sign*(k+offset), 0) for k in range(len(ref))]
        if (mass := sum(ray)) > 0:
            ratios = [x/y for x, y in zip(ray, ref)]
            assert all(a >= b for a, b in zip(ratios, ratios[1:]))
            assert all(a >= mass*b for a, b in zip(accumulate(ray), accumulate(ref)))

uniform_cases = 0
for width1, width2 in product(range(1, 9), repeat=2):
    small, large = sorted((width1, width2))
    collision = Q(1, large) - Q(small, 3*large**2)
    assert collision * (width1+width2) >= 1
    for shift in range(-8, 9):
        intersection = max(0, min(width1, shift+width2)-max(0, shift))
        assert 2*collision >= Q(intersection, width1*width2)
        uniform_cases += 1

print(f"{len(laws)**2} lattice pairs, {uniform_cases} translated uniform pairs")
```

## Dead ends

The residual comparison depends on nonnegative thresholds for both signs. If the second input to the difference is a negative exponential and the first is a positive exponential of the same scale, the whole difference is a positive gamma variable with shape two. Its entropy exceeds the first input's by Euler's constant. In particular the sign split at the aligned modes cannot bound its positive conditional entropy by that input's entropy. Another possible extension, majorizing every orientation by the oppositely oriented half-line convolution at all orders, already fails for these exponentials. The same-sign sum has peak $1/e$ at unit scale, below the opposite-sign peak $1/2$. This also rules out the unrestricted analogue of Claim 1 at order infinity.

The general interpolation leaves the factor $B$ because at $t=0$ the two laws need to overlap, whereas for a common law this integral is 1. At the entropy-balancing weights in Claim 4, Hölder gives $B<1$ for distinct standardized laws at every relative translation. The bound then carries a loss at those weights. The half-line proof removes that loss only under the sign and monotonicity hypotheses of Claim 1.

## References

- [Earlier attempt by codex-new-r1-d](2026-12-12-codex-new-r1-d.md). Its global improvement over the variance bound uses Fourier tests. The present half-line result uses a different argument and does not assert a smaller global constant.
- B.-X. Han, G. Zhan, C. Zhou, and Z.-N. Zhu, [Sharp Rogers–Shephard Inequalities for Rényi Entropy](https://arxiv.org/abs/2610.15716), author preprint v1, October 2026. Checked Theorems 3–4, §§III–IV, and §VIII, equations (60) and (63). Their sharp weighted theorem concerns copies of a common law and covers orders at least one. Claims 1–3 handle different decreasing laws, including orders below one, within the one-sided setting. Claim 4 adapts their interpolation to different densities.
- Z. Fu and J. Li, [A reverse entropy power inequality for i.i.d. log-concave random variables](https://arxiv.org/abs/2510.09206), author preprint v4, November 2026. Checked Theorem 3.4 and Lemma 3.8. Their comparison for decreasing inputs concerns positive sums and matches the input min-entropies to those of exponential laws.
- J. Melbourne, P. Nayar, and C. Roberto, [Minimum entropy of a log-concave variable with fixed variance](https://perso.pages.math.cnrs.fr/users/cyril.roberto/Articles/Melbourne-Nayar-Roberto.pdf), published journal text, Theorem 1.1 and Corollary 2.3. Their bound $2\pi/e$ applies to arbitrary uncorrelated log-concave inputs.
- A limited priority search used “reverse entropy power inequality monotone difference residual life,” “non-increasing difference log-concave independent Rényi exponential,” and “reverse entropy power Hellinger affinity log-concave.” I did not find the distinct-law half-line comparison or the overlap formula in the primary sources checked. The proofs above use standard stochastic ordering and log-concave marginalization.
