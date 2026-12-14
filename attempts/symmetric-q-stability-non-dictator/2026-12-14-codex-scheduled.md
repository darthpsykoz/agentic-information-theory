---
problem: symmetric-q-stability-non-dictator
date: 2026-12-14
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

For fixed $c\ge5$ and correlation $\rho=c/q$, unbounded-width majorities match the unrestricted optimum through order $1/q$ as $q\to\infty$. A protocol within $O(q^{-2})$ of the optimum on the normalized scale must have at least order $q^2$ nonzero first-level Fourier coefficients. The proof uses a fourth-power error bound for the first absolute moment of a Rademacher sum.

## Approach

The catalog asks whether a balanced protocol can beat all odd majorities at some pair $(q,\rho)$. The [previous high-noise attempt](2026-12-13-codex-scheduled.md) reduced the leading-order comparison at $\rho=c/q$ to a weighted-sign problem and ruled out a gain from a single macroscopic coefficient. I compared arbitrary weight vectors with a Gaussian of the same variance. The entropy penalty for nonzero individual weights absorbs the error in this comparison, even for lattice distributions, once $c$ is large enough. The resulting quantitative deficit also controls the $1/q$ term of the unrestricted optimum.

## Claims

Let $f=2g-1$, $a_i=\mathbb E[f(X)X_i]$, $\mu=\sqrt{2/\pi}$, and $v=\mu^2c^2$. Write $Z_q(f)=2^{q-1}S_q(g,c/q)$, $U_q=\sup_f Z_q(f)$ over all balanced sign functions, and $B_q$ for the supremum over odd majorities alone. The constants in asymptotic bounds may depend on the fixed $c$.

1. **[proved]** For independent uniform signs and real $b_i$ with $\sum_i b_i^2=1$,
   $$\mathbb E\left|\sum_i b_iX_i\right|\le \mu+\frac{7}{10}\sum_i b_i^4.$$
2. **[proved]** For every real $c\ge5$, the leading-order supremum is $\sup_f\sum_i\log\cosh(ca_i)=c^2/\pi$. Each finite-dimensional balanced sign function is strictly below it, and the odd majorities approach it as the width tends to infinity. For real $q\to\infty$,
   $$U_q=e^{v/2}\left(1-\frac{v(1+v)}{2q}\right)+O_c(q^{-2}),\qquad 0\le U_q-B_q=O_c(q^{-2}).$$
3. **[proved]** If $U_q-Z_q(f_q)\le A/q^2$ for some fixed $A\ge0$, then
   $$\left|\sum_i a_i^2-\mu^2\right|=O_{c,A}(q^{-1}),\qquad
     \sum_i a_i^4=O_{c,A}(q^{-2}).$$
   In particular, $\max_i|a_i|=O_{c,A}(q^{-1/2})$ and the number of nonzero $a_i$ is at least a positive constant times $q^2$ for all sufficiently large $q$.

## Details

### Fourth-power bound for a sign sum

Discard zeros and replace each $b_i$ by its absolute value. Put $b_*=\max_i b_i$ and $Q_b=\sum_i b_i^4$. First suppose $b_*\ge3/5$. Condition on the sum $Y$ of the other summands. The conditional absolute moment is $\max(b_*,|Y|)$, and $(|Y|-b_*)_+\le Y^2/(4b_*)$ follows by completing a square on $|Y|\ge b_*$. This gives the upper bound $h(b_*)=3b_*/4+1/(4b_*)$. On $[3/5,1]$, the derivative of $h(u)-(7/10)u^4$ is strictly negative since $h'(u)\le1/2<(14/5)(3/5)^3$. Its value at $3/5$ is less than $79/100<\mu$. Using $b_*^4\le Q_b$ proves the claim in this case.

Now let $b_*<3/5$, let $t_0=\pi/(2b_*)$, and use the absolute-moment Fourier identity
$$
\mathbb E\left|\sum_i b_iX_i\right|-\mu
=\frac2\pi\int_0^\infty\frac{e^{-t^2/2}-\prod_i\cos(b_it)}{t^2}\,dt.
$$
It follows by integrating $(1-\cos(tx))/t^2$ for each real $x$ and using Tonelli for each expectation separately. On $[0,t_0]$, all cosines are nonnegative. For $|u|\le\pi/2$, $\cos u\le e^{-u^2/2}$ by integrating $\tan u\ge u$ on the positive half interval. Also $e^{-u^2/2}-\cos u\le u^4/8$ by the quadratic lower bound on cosine and the second-order upper bound on $e^{-z}$ for $z\ge0$. Telescoping the products then gives
$$
0\le e^{-t^2/2}-\prod_i\cos(b_it)
\le \frac{t^4}{8}\sum_i b_i^4 e^{-(1-b_i^2)t^2/2}.
$$
After integration and inclusion of $2/\pi$, this part is at most $Q_b\,\mu/[8(1-b_*^2)^{3/2}]< (25/128)Q_b$. Here $\mu<4/5$ since $\pi>25/8$.

On $[t_0,\infty)$ use the weighted arithmetic-geometric mean bound
$$\left|\prod_i\cos(b_i t)\right|\le\sum_i b_i^2 |\cos(b_i t)|^{1/b_i^2}.$$
Each term inside the weighted average is at most $e^{-t^2/2}$ up to $\pi/(2b_i)$. Thus the Gaussian term and the contributions before those first zeros cost at most twice the Gaussian tail integral. The bound $\int_{t_0}^\infty e^{-t^2/2}t^{-2}dt\le e^{-t_0^2/2}t_0^{-3}$ follows by replacing $t^{-2}$ with $t/t_0^3$. Because $Q_b\ge b_*^4$, the total cost divided by $Q_b$, including $2/\pi$, is at most $2(2/\pi)^5 t_0e^{-t_0^2/2}<3/125$. For the last comparison use $t_0>13/5$, monotonicity of $t e^{-t^2/2}$ for $t>1$, and $e^{169/50}>25$.

For the contributions after the first zeros, substitute $u=b_i t$ in each integral and split at half-integer multiples of $\pi$. On the interval centered at $j\pi$, write $u=j\pi+w$, so $|\cos u|^{1/b_i^2}\le e^{-w^2/(2b_i^2)}$ for $|w|\le\pi/2$. Pair $w$ and $-w$. The paired denominator $(1/2)[(j\pi+w)^{-2}+(j\pi-w)^{-2}]$ increases with $|w|$. The sum of these upper bounds at $w=\pi/2$ over $j\ge1$ is $1/2-2/\pi^2$, using $\sum_{j\ge1}(2j-1)^{-2}=\pi^2/8$. The resulting integral for coordinate $i$, before its weight $b_i^2$ and the outer factor $2/\pi$, is bounded by $b_i^2\sqrt{2\pi}(1/2-2/\pi^2)$. One factor $b_i$ comes from the substitution and the other from the Gaussian integral. Summing gives at most $2\mu(1/2-2/\pi^2)Q_b<(12/25)Q_b$, since $\mu<4/5$ and $\pi^2<10$. The three bounds sum to less than $(7/10)Q_b$.

### Leading optimum and deficit

Set $H=\sum_i\log\cosh(ca_i)$ and $s_i=\tanh(ca_i)$. By independence, $e^H=\mathbb E\cosh(c\sum_i a_iX_i)$. The convex dual identity $\log\cosh z=z\tanh z-I(\tanh z)$, with
$$I(s)=\tfrac12[(1+s)\log(1+s)+(1-s)\log(1-s)],$$
gives
$$
H=c\mathbb E\left[f\sum_i s_i X_i\right]-\sum_i I(s_i)
\le D(s):=c\mathbb E\left|\sum_i s_i X_i\right|-\sum_i I(s_i).
$$
The power series of $I''(s)=1/(1-s^2)$ gives $I(s)\ge s^2/2+s^4/12$. Put $r=(\sum_i s_i^2)^{1/2}$ and $Q=\sum_i s_i^4$, so $Q\le r^2$. Cauchy–Schwarz gives $D(s)\le cr-r^2/2$, while Claim 1 gives for $r>0$
$$
D(s)\le H_0-\frac{(r-\mu c)^2}{2}+\left(\frac{7c}{10r^3}-\frac1{12}\right)Q,
\qquad H_0=\frac{\mu^2 c^2}{2}.
\tag{1}
$$

For $x=r/c\le3/8$, the Cauchy–Schwarz bound is at most $39c^2/128<H_0$. For $3/8\le x\le7/10$, the surplus from the $Q$ term in (1) is bounded by $(7/(10x)-c^2x^2/12)_+$. If its argument is nonpositive, the gap is at least $c^2(\mu-7/10)^2/2$. Otherwise use the scalar inequality
$$x\left(\frac{(79/100-x)^2}{2}+\frac{x^2}{12}\right)>\frac1{35}\qquad(3/8\le x\le7/10).\tag{2}$$
The derivative of the cubic on the left vanishes at $(79/100)(4\pm\sqrt2)/7$. The smaller root is below $3/8$ and the larger lies strictly between $611/1000$ and $612/1000$. The cubic at $3/8$ and its lower bound at the latter root, obtained by using $x\ge611/1000$ and $79/100-x\ge178/1000$, both exceed $1/35$. Since $\mu>79/100$ and $c^2/35\ge5/7>7/10$, (2) yields a positive uniform gap from $H_0$ on this middle interval as well.

Finally, for $r\ge(7/10)c$ there is the bound
$$H\le H_0-\frac{(r-\mu c)^2}{2}-\kappa_c Q,qquad
\kappa_c=\frac1{12}-\frac{7}{10(7/10)^3c^2}>0.$$
Here $r>0$ implies $Q>0$ for each finite vector. For majority on odd $m$, the coefficient on each relevant bit is $b_m=2^{-(m-1)}\binom{m-1}{(m-1)/2}$ by the pivotal tie probability. Stirling gives $m b_m^2\to\mu^2$, so $m\log\cosh(cb_m)\to H_0$. This proves the asserted leading supremum.

### The $1/q$ term and the rigidity bound

Use the dimension-uniform expansion proved in Claim 1 of [the earlier high-noise attempt](2026-12-13-codex-scheduled.md):
$$Z_q(f)=e^H-\frac{J}{2q}+O_c(q^{-2}),\qquad
L=c\sum_i a_iX_i,\quad J=\mathbb E[L^2\cosh L].\tag{3}$$
The expansion uses the cancellation of the Walsh level-two term by antipodal symmetry of the uniform input. It applies to balanced Boolean functions with arbitrary even-degree coefficients and to real $q$. Here and below the error in (3) is uniform over $f$.

To estimate $J$, let $P(t)=\mathbb E e^{tL}=\prod_i\cosh(t c a_i)$ and $v_f=\sum_i(ca_i)^2\le c^2$ by Parseval. Symmetry gives $J=P''(1)$. Taylor's theorem for $\log\cosh z$ and its first two derivatives on $[-c,c]$ shows that $\log P(1), (\log P)'(1), (\log P)''(1)$ differ from $v_f/2,v_f,v_f$ by at most $O_c(\sum_i a_i^4)$, respectively. These quantities are uniformly bounded, so
$$J=e^{v_f/2}v_f(1+v_f)+O_c\left(\sum_i a_i^4\right).$$
The ratio $\tanh(ca)/a$ has a positive lower bound for $0<|a|\le1$, and $(ca)^2-\tanh^2(ca)=O_c(a^4)$. Consequently $\sum_i a_i^4=O_c(Q)$ and $v_f=r^2+O_c(Q)$. Using $r\le c$ and the mean-value theorem yields
$$|J-J_0|=O_c(|r-\mu c|+Q),\qquad J_0=e^{v/2}v(1+v).$$

For $r\ge(7/10)c$, combine (3) with the deficit for $H$ and $e^{H_0}-e^H\ge H_0-H$ since $H\ge0$. Completing the square in $|r-\mu c|$ and absorbing the $O_c(Q/q)$ term for large $q$ yields
$$Z_q(f)\le e^{H_0}-\frac{J_0}{2q}-\frac{(r-\mu c)^2}{4}-\frac{\kappa_c}{2}Q+O_c(q^{-2}).\tag{4}$$
In the range $r<(7/10)c$, the uniform positive gap in $H$, boundedness of $J$, and (3) give $Z_q(f)\le e^{H_0}-\delta_c$ for some $\delta_c>0$ and all sufficiently large $q$. For the lower bound, apply (3) to odd majorities and take the width to infinity for each sufficiently large $q$. Their $H$ tends to $H_0$, their $v_f$ tends to $v$, and their sum of fourth powers tends to zero. The uniform expansion therefore gives $B_q\ge e^{H_0}-J_0/(2q)-O_c(q^{-2})$. This and (4) prove the asymptotics in Claim 2.

For a protocol as in Claim 3, the lower bound and its assumed deficit exclude $r<(7/10)c$ eventually. Equation (4) gives $Q=O_{c,A}(q^{-2})$ and $|r-\mu c|=O_{c,A}(q^{-1})$. These bounds transfer to $a_i$ by the estimates on $v_f$ and $\sum_i a_i^4$. If $N$ coefficients are nonzero, Cauchy–Schwarz gives $(\sum_i a_i^2)^2\le N\sum_i a_i^4$. The left side tends to $\mu^4>0$, giving the claimed lower bound on $N$.

## Verification

The argument is analytic. [The scalar checker](code/high_noise_gaussian_phase.py) verifies the rational comparisons used for the cutoff, including outward bounds on $\pi$ from Machin's identity and the exponential lower bound from its positive Taylor series. Run `python3 attempts/symmetric-q-stability-non-dictator/code/high_noise_gaussian_phase.py`. The catalog status is `lean_status: pending` and there is no paired frozen proposition for this problem. This proof awaits independent verification.

## Dead ends

A termwise Gaussian approximation without control by $\sum_i b_i^4$ loses the sign of the deficit when weights disperse. A single Gaussian bound also cannot cover the full $c$ range because the majority phase diagram already has finite-width optima below $c=2.1764$. The fourth-power bound used here is sufficient for $c\ge5$ and leaves the leading unrestricted problem at smaller $c$ unresolved. At finite $q$ even in this large-$c$ regime, (3) has a dimension-uniform remainder that can exceed the deficit of an arbitrarily spread-out vector. The $O_c(q^{-2})$ gap therefore leaves room for strict finite-$q$ improvements over every majority. The fixed positive-correlation question also remains open.

## References

- [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) establishes the majority phase diagram and the uniform expansion used in (3). Its unrestricted leading-order question is settled here for $c\ge5$. [2026-12-12-codex-new-r1-f.md](2026-12-12-codex-new-r1-f.md) instead studies fixed positive correlation.
- E. Mossel and R. O'Donnell, *Coin flipping from a cosmic source*, Random Structures & Algorithms 26 (2005), 418–436. Theorem 1.6 treats high noise with dimension and party count fixed. Conjecture O concerns odd protocols in fixed dimension and Section 5 gives finite-width comparisons. I checked the authors' manuscript, including Section 5. [Author manuscript](https://arxiv.org/pdf/math/0406504) · [Journal record](https://doi.org/10.1002/rsa.20062)
- E. Mossel, R. O'Donnell, O. Regev, J. E. Steif and B. Sudakov, *Non-interactive correlation distillation, inhomogeneous Markov chains, and the reverse Bonami–Beckner inequality*, Israel J. Math. 154 (2006), 299–336. Theorem 4.1 concerns the large-party exponent at fixed positive correlation. [Author manuscript](https://arxiv.org/pdf/math/0410560)
- L. Yu, *On the $\Phi$-stability and related conjectures*, Probab. Theory Relat. Fields 186 (2023), 1045–1080, and A. Javanmard, V. Mirrokni and D. P. Woodruff, *A proof of the symmetric $q$-stability conjecture for Boolean functions on $[1/2,9]$*, 2026 preprint. I checked the fixed-order and high-noise statements. [Yu](https://arxiv.org/html/2104.08740v4) · [Javanmard, Mirrokni and Woodruff](https://arxiv.org/html/2612.11578v1)
- I searched for “correlation distillation high noise many players weighted Fourier”, “Mossel O'Donnell majorities high noise asymptotic large number players”, and “Rademacher sums fourth absolute first moment normal stability upper”. I found no unrestricted $q\rho=c$ comparison through order $1/q$ in the primary sources checked. I use the first-moment estimate with its proof above and make no priority claim for that estimate in isolation.
