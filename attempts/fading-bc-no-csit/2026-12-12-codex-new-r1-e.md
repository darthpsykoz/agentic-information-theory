---
problem: fading-bc-no-csit
date: 2026-12-12
attempter: codex-new-r1-e
model: gpt-6.3-astra
type: full-solution-claim
status: unverified
---

## Summary

For the stated AWGN versus Rayleigh fading with unit mean squared gain, AWGN is more capable by concavity in squared gain. This contradicts the warning in `problems/fading-bc-no-csit.md` and gives El Gamal's single-letter region, with a finite error-controlled evaluation below for $P=1$ (or any positive rational power). A binary auxiliary achieves a nontrivial segment of the sum-capacity line missed by jointly Gaussian superposition.

## Approach

Write $A=X+Z_1$, $B=(H,HX+Z_2)$ and $S=|H|^2\sim\mathrm{Exp}(1)$. Use nats, independent unit complex Gaussian noise and the usual average probability of error. Compare information about the **input** for every input law, including conditional ones. Information about an auxiliary can have the opposite ordering.

## Claims

1. **[proved]** For every $P>0$ the region is the closure of the union over finite $U$, $U-X-(A,B)$ with fresh independent channel randomness and $\mathbb E|X|^2\le P$, of the nonnegative pairs satisfying
   $$
   R_2\le b,\qquad R_1+R_2\le\min\{a,c+b\},
   \quad a=I(X;A),\quad b=I(U;B),\quad c=I(X;A\mid U).
   $$
2. **[proved]** For positive rational $P$ this union admits finite inner approximations to arbitrary prescribed Hausdorff error in the sup norm.
3. **[proved]** For each $P>0$, some $R_2>0$ is possible at $R_1+R_2=\log(1+P)$. Evaluating the inequalities of Claim 1 only on jointly Gaussian $(U,X)$ (allowing continuous $U$) misses every such point, even with power time sharing and closure.

## Details

**1. Ordering and coding.** For any finite-second-moment complex $X$, set $f(s)=I(X;\sqrt{s}X+Z)$. Two observations with independent noises at gains squared $s,t$ are equivalent by unitary rotation to one at $s+t$ plus independent noise. Thus $f(s+t)-f(s)$ is the information in the $t$ observation given the $s$ observation. This decreases weakly with $s$ by conditional independence given $X$ and Gaussian degradation of the conditioning observation (the increment is $f(t)$ minus the mutual information between observations). It lies between zero and $\log(1+t\mathbb E|X|^2)$ by Gaussian maximum entropy. Hence $f$ is continuous and concave, also a consequence of vector I-MMSE. Rotating away the known phase gives
$$
I(X;B)=\mathbb E f(S)\le f(1)=I(X;A).
$$
This works for any independent gain with $\mathbb E S\le1$ and requires no bound on individual conditional powers beyond finiteness almost surely.

Here is the continuous-alphabet converse. Write $T_i=(A^{i-1},B_{i+1}^n)$ and $U_i=(M_2,T_i)$. Telescoping the information in $(A^i,B_{i+1}^n)$ gives, for $W=M_1$ or $M_2$,
$$
I(X^n;A^n\mid W)-I(X^n;B^n\mid W)
=\sum_i [I(X_i;A_i\mid W,T_i)-I(X_i;B_i\mid W,T_i)]\ge0.
$$
Memorylessness without feedback permits replacing $X^n$ by $X_i$ in each term. All terms are finite by the power bound and Gaussian maximum entropy. Fano, giving $M_1$ to receiver 2, bounds $n(R_1+R_2)$ up to $o(n)$ by
$I(M_1;A^n)+I(X^n;B^n\mid M_1)\le I(X^n;A^n)\le\sum_i I(X_i;A_i)$.
Giving $M_2$ to receiver 1 instead gives the upper bound
$$
I(X^n;B^n)+I(X^n;A^n\mid M_2)-I(X^n;B^n\mid M_2)
\le\sum_i[I(U_i;B_i)+I(X_i;A_i\mid U_i)]
$$
by the same identity and subadditivity. Also $nR_2\le\sum_i I(U_i;B_i)+o(n)$ by reverse chain rule. Take independent uniform $J$ and $(U,X) = ((J,U_J),X_J)$. Including $J$ increases or preserves the averaged unconditional bounds and preserves the conditional term. Claim 2's reduction below handles this possibly infinite auxiliary.

For achievability put $r=\min(R_1,c)$ in the satellite and the remaining $R_1-r$ together with $R_2$ in the cloud, of rate $d\le b$. Generate independent iid $U^n$ clouds and conditionally independent satellites via $\prod_i p(dx_i\mid u_i)$. Receiver 2 decodes the cloud, receiver 1 jointly decodes both indices. Specifically test the block information densities for $(U;B)$ at receiver 2 and $(X;A\mid U),(X;A)$ at receiver 1 against $n(b-\delta)$, $n(c-\delta)$ and $n(a-\delta)$, respectively. The true tests pass with probability tending to one by the law of large numbers. Each false cloud at receiver 2 passes with probability at most $e^{-n(b-\delta)}$, each wrong satellite in the true cloud at most $e^{-n(c-\delta)}$, and each pair in a wrong cloud at most $e^{-n(a-\delta)}$, by integrating the likelihood ratio under the corresponding independent or conditionally independent law. Union bounds suffice after backing off positive rates, omitting absent competitors. With strict power slack, Markov's inequality gives probability bounded away from zero of codebook average power at most $P$, allowing selection with vanishing error. At equality, insert a vanishing fraction of silent slots (first fix a positive fraction and apply the same selection with the resulting slack).

**2. Effective reduction.** Control each $I(X;D\mid V)$ for $D=A,B$ and $V$ constant or $U$. A uniform error $e$ here changes $b$ by at most $2e$ by subtraction, hence the polygon by at most $3e$ in sup norm (decrease both rates by $3e$, flooring at zero).

* Replace $X$ outside radius $L$ by zero. With $q=P/L^2<1/2$ the error is at most $h_2(q)+q\log(1+P/q)$, where $h_2$ is binary entropy in nats. Indeed split both informations by the same tail flag, which can be adjoined to either input without changing information. The flag terms differ by at most its entropy, the bulk terms agree, and at tail probability $p$ the original tail contributes at most $p\log(1+P/p)$ by conditioning on gain and Jensen. Both bounds increase up to $q$, with zero interpreted by continuity.
* Round each coordinate toward zero on a rational mesh of spacing $\eta/2$, $0<\eta<1$. For coupled inputs $X,X'$ within $\eta$, the error is at most $-\log(1-\eta)+\log(1+\eta)$. Indeed at gain $h$ reveal independent-noise observations of $hX'$ and $h(X-X')$ with noise variances $1-\eta,\eta$. Their sum simulates the original observation. Information about the pair of inputs is at most the sum of the separate informations by conditional independence given the inputs. The first exceeds its unit-noise value by at most $-\log(1-\eta)$ since adding noise increases output entropy. The second averages to at most $\log(1+\eta)$ by Jensen and $\mathbb E|h|^2=1$. Swap the inputs for the reverse bound. These arguments condition on $V$ throughout.
* For the resulting $m$ input letters, preserve the first $m-1$ marginal probabilities and the averages of both channel mutual informations of the conditional input laws. Carathéodory gives at most $m+2$ clouds since this image of the simplex is compact. Indeed mixing two joint laws with weights $1-t,t$ changes the weighted average of each conditional information by at most $h_2(t)$, by adjoining the mixing flag to the conditioning and using the chain rule. Thus two laws at total variation $t$ differ in each information by at most $h_2(t)+t\log m$ by splitting off their common mass. Round joint masses down to multiples of $1/N$, assigning leftovers to one zero-input cell. This preserves feasibility and gives $t\le m(m+2)/N$, taken below $1/2$.
* Enumerate all such rational tables satisfying the power constraint. For each, evaluate $H(X\mid V)-H(X\mid D,V)$ by integrating posterior entropy against the output density. Truncating to $|h|\le K$ ($K>1$), $|y|\le KL+K$ loses at most $2e^{-K^2}\log m$ by the gain and noise tails. Use enclosing coordinate boxes with these half-widths, omitting the gain integration for $A$. For each positive-mass $v$ the likelihood mixture is positive with explicit lower bound on the box from $\pi^{-1}\exp[-(|y|+|h|L)^2]$. Discard zero weights. Interval Riemann sums therefore converge by continuity of the finite formulas with denominators and positive log arguments bounded away from zero.

The first three errors add and tend to zero by choosing $L$, then $\eta$, then $N$. The reduction itself works for real $P$. For rational $P$ feasibility is decidable, and rounding the polygon bounds down to nonnegative certified lower bounds within any further tolerance gives inner polygons with at most that extra error. The finite union is closed so the estimate includes closure points. This is a termination guarantee, with no efficiency claim.

**3. A boundary test.** Take $X\sim\mathcal{CN}(0,P)$, $G=\sqrt{2/P}\,\Re X$, and a fair sign $U$ generated with $\Pr(U=1\mid X)=(1+\sin(tG))/2$. At squared gain $s$ the posterior of $G$ is Gaussian with variance $v_s=(1+sP)^{-1}$ and mean distributed as $N(0,1-v_s)$. Thus the posterior sign bias $z$ is $e^{-t^2v_s/2}\sin(t\widehat G)$ for posterior mean $\widehat G$, giving
$$
\mathbb E z^2=\tfrac12 e^{-t^2v_s}(1-e^{-2t^2(1-v_s)}).
$$
Information about the sign lies between $\mathbb E z^2/2$ and $\mathbb E z^2$ by Pinsker and the chi-square upper bound on divergence to the fair coin. Consequently
$$
I(U;A)\le\tfrac12 e^{-t^2v_1},\qquad
b\ge\tfrac14 e^{-2-t^2v_2}(1-e^{-2t^2(1-v_2)})
$$
using only $S\ge2$. Since $v_2<v_1$, large $t$ gives $b>I(U;A)>0$ (e.g. $P=1,t^2=24$). Now $c=a-I(U;A)$ and $a=\log(1+P)$, so Claim 1 allows the entire sum line from $R_2=0$ to $b$ since $b\le I(X;B)\le a$. This also rules out AWGN being less noisy.

For jointly Gaussian $(U,X)$ let $\lambda_j,\nu_j$ be the decreasing eigenvalues of twice the real two-dimensional marginal and conditional covariances of $X$, respectively. Then $0\le\nu_j\le\lambda_j$. The cloud information at squared gain $s$ is
$$
g(s)=\tfrac12\sum_{j=1}^2\log[(1+s\lambda_j)/(1+s\nu_j)].
$$
It is strictly concave unless identically zero, by differentiation. Hence $g(1)-b=g(1)-\mathbb E g(S)>0$ whenever $b>0$. For time sharing let $p$ be each component's power and $T(p)$ the tangent to $\log(1+p)$ at $P$. The component sum is bounded by $T(p)-D$, where
$D=T(p)-\log(1+p)+g(1)-b\ge0$.
Approaching the sum capacity forces average $D\to0$. For large $p$, $b\le\log(1+p)\le D$ by linear growth of the tangent. On the remaining compact parameter set ($\sum_j\lambda_j\le2p$), $D,b$ are continuous by dominated convergence and $D=0$ implies $b=0$. Thus on $b\ge\epsilon$ there, $D$ has a positive minimum if the set is nonempty. Average $b$ must tend to zero, proving the separation.

## Verification

`lean_status: pending`. No paired frozen statement was found, so this is an unverified mathematical claim against the written question only. I checked the order for arbitrary conditional laws, the opposite auxiliary ordering, power concentration in rare tails and the equality case of the cost constraint. At $P=1,t^2=24$ the lower-to-upper bound ratio in Claim 3 is $e^2(1-e^{-32})/2>1$ exactly. No numerical computation is used. At $P=0$ only the origin is possible.

## Dead ends

A degraded-channel argument would require the wrong auxiliary inequality in Claim 3. Optimizing Gaussian power splits also loses the positive-length sum face. For two random gains of different shapes, matching only their means does not order the expectations of concave functions, so the argument leaves general unordered fading, efficient boundary optimization and delayed CSIT unresolved.

## References

No prior file existed in `attempts/fading-bc-no-csit/`. Related checks were `attempts/more-capable-bc-three-receivers/2026-12-03-codex-attack-more-capable.md` (El Gamal reference) and `attempts/mmse-dimension-single-crossing/2026-11-27-gemini-4-neon.md` (different matrix comparison).

I searched for “more capable” with “fading broadcast”, “one-sided” Gaussian fading BC, and 2025–26 CSIR-only Gaussian superposition and Rayleigh capacity results. The following are the specific comparisons checked. I claim no priority for the specialization.

- [Tuninetti and Shamai, DIMACS workshop abstract](https://archive.dimacs.rutgers.edu/Workshops/NetworkInformation/abstract.html), two-user fading talk on Gaussian inner bounds and special cases. I did not verify the full DIMACS chapter.
- [El Gamal, 1979](https://www.seas.ucla.edu/csl/files/temp/GeneralDBC.pdf), Theorem 1, common rate zero. [Guo, Shamai and Verdú](https://arxiv.org/pdf/cs/0412108), vector I-MMSE, Theorem 2. [Kougang-Yombi and Hązła, 2024](https://arxiv.org/pdf/2401.14214), Proposition 2.4 on product comparisons. The arguments above give the needed continuous versions directly.
- [Jafarian and Vishwanath](https://arxiv.org/pdf/1102.3216), Corollary 1, one-sided weighted bound with the constant receiver weighted by $w\ge1$. [Tse and Yates, 2012](https://web.stanford.edu/~dntse/papers/ty12.pdf), general constant gap and the two-bit layered erasure example following (29), which concerns a different channel.
- [Abbe and Zheng](https://arxiv.org/pdf/1002.2271), Theorem 3, non-Gaussian improvement for a degraded binary-fading example. Claim 3 uses a bounded sine for the specified AWGN/Rayleigh pair and every positive power.

The catalog has no frozen Lean statement for this problem yet. This is an unverified mathematical attempt.
