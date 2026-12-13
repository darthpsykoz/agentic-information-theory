---
problem: hidden-markov-entropy-rate
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

I prove the exact reduced denominator of every coefficient in the high-noise expansion of the symmetric binary hidden Markov entropy rate. The coefficients of the highest-order poles at $x=1$ form the asymptotic expansion of an explicit Bessel-function ratio. This ratio gives an $O((1-x)^2)$ approximation error when the transition and observation parameters approach their respective boundaries together. Its divergent boundary series also rules out algebraic relations with coefficients analytic at that corner.

## Approach

I first tried to use the earlier pole obstruction to exclude a fixed-parameter formula, or to find a soluble filter at a nontrivial pair. The fixed-parameter obstruction is described below. I then used the full pattern of pole multiplicities, observed in the two prior referee attempts, to identify the real boundary scaling. The highest pole terms come from paths with the most visits to singular moment indices. At $x=1$ the same paths arise from a second-order equation for the limiting filter, which can be solved explicitly.

## Claims

Use $a=1-2\alpha$, $b=1-2p$, $x=a^2$, $t=b^2$, and write the entropy deficit in nats as $F(x,t)=(\ln2)(1-\bar H(\alpha,p))=\sum_{k\ge2}c_k(x)t^k$ near $t=0$. Let $w_n=1/[2n(2n-1)]$ and $\kappa_{2n}=(2n)![z^{2n}]\log\cosh z$.

1. **[proved]** The monic reduced denominator of $c_k(x)$ is
   $$\prod_{n=1}^{\lfloor k/2\rfloor}\Phi_n(x)^{k-2n+1}.$$
   For $n\ge2$, $k\ge2n$ and any primitive $n$-th root $\zeta$,
   $$\lim_{x\to\zeta}(1-x^n)^{k-2n+1}c_k(x)
      =w_n\kappa_{2n}^2[-2n(2n-1)]^{k-2n}.$$
   At $x=1$ define $L_k=\lim_{x\to1}(1-x)^{k-1}c_k(x)$. Then $L_k=\tfrac12(A^{k-2})_{11}$, where the matrix on positive integers has $A_{i,i}=-2(2i-1)$, $A_{i,j}=2i-1$ for $|i-j|=1$, and zero elsewhere.
2. **[proved]** With $s=1-x\downarrow0$ and $t=\lambda s$, uniformly for $\lambda$ in each compact subinterval of $(0,\infty)$,
   $$F(1-s,\lambda s)=sG(\lambda)+O(s^2),\qquad
   G(\lambda)=\frac{\lambda}{2}\frac{K_1(1/(4\lambda))-K_0(1/(4\lambda))}{K_1(1/(4\lambda))+K_0(1/(4\lambda))},$$
   where $K_\nu$ is the modified Bessel function of the second kind.
3. **[proved]** As $\lambda\downarrow0$, $G(\lambda)\sim\sum_{k\ge2}L_k\lambda^k$ in the Poincaré sense, with
   $$L_k\sim\frac{(-1)^{k-2}}{\pi}\,2^{k-2}(k-2)!\qquad(k\to\infty).$$
   In particular the formal scaling series has zero radius of convergence. The first terms are $\lambda^2/2-\lambda^3+7\lambda^4/2-19\lambda^5$.

4. **[proved]** There is no nonzero polynomial relation for $\bar H$ with coefficients analytic at $(\alpha,p)=(0,1/2)$ that holds for all sufficiently small positive $\alpha$ and $1/2-p$. In particular $\bar H$ has no meromorphic germ at that corner.

## Details

**1. Poles.** In signs, let $U$ be the stationary predictor of the current hidden sign given the strict observation past. The next predictor is $a(U+eb)/(1+ebU)$, where the observed sign $e$ has conditional probability $(1+ebU)/2$. Put $m_i=\mathbb E U^{2i}$ and $m_0=1$. The binary entropy series gives $F=\sum_{i\ge1}w_it^im_i$. With $d_i=x^i/(1-x^i)$, the moment recursion is
$$m_i=d_i\sum_{j\ge0}(T_{ij}-\delta_{ij})m_j,
\qquad T_{ij}=[u^{2j}]\frac12\sum_{e=\pm1}(u+eb)^{2i}(1+ebu)^{1-2i}.$$
The analyticity and finite truncation justifying the Taylor computation are proved in `2026-12-12-codex-new-r1-b.md` and its two referee files. Briefly, joint analyticity at $b=0$ follows from Han–Marcus applied to the positive pair chain of hidden and noise signs. For fixed $a\in(0,1)$, the filter update bounds $\|U\|_\infty=O(b)$ as $b\to0$. The even power series in $u$ thus permits truncation to $j\le k$ through degree $k$ in $t$, and each retained multiplier has positive $t$-order, so only finitely many substitutions contribute.

The coefficient for an edge $j\to i$ at order $l$ in $t$ is $d_i$ times
$\binom{2i}{l-j+i}\binom{1-2i}{l+j-i}$, with binomial coefficients zero outside their ranges and with the order-zero identity removed. This follows by selecting the powers of $eb$ in the two factors. An edge costs at least $|j-i|$, and a loop costs at least one with first coefficient $-2i(2i-1)d_i$. Each path starts at zero, visits positive indices, and exits to zero from an index $i$ at cost $i$ with coefficient $w_i$.

Fix a primitive $n$-th root $\zeta$. Each visit to an index divisible by $n$ contributes one simple pole at $\zeta$ since the corresponding $d_i$ has one. With $q\ge1$ such visits, the cost through the first visit and after the last visit is at least $n$ on each side. Consecutive visits cost at least one each, so $k\ge2n+q-1$. To attain $q=k-2n+1$, both flanks must be strictly monotone to and from $n$, each at minimum cost, and consecutive singular visits must use a single cost-one edge. For $n\ge2$ such an edge between multiples of $n$ is a loop at $n$.

The flank factor is the same as at $k=2n$. For clarity, if $B_n$ is the leading ascent weight to $n$ with the final factor $d_n$ omitted, reversing the binomial weights with $w_i\binom{2j-2}{2i-2}=w_j\binom{2j}{2i}$ for $1\le i<j$ makes the leading descent weight $w_n B_n$. The sum $d_n B_n$ is the $2n$-th moment of $\sum_{r\ge1}a^r\epsilon_r$ with independent fair signs $\epsilon_r$, by its one-step moment recursion. Its $2n$-th cumulant is $d_n\kappa_{2n}$ by independence. Lower cumulants are regular at $\zeta$, so $B_n(\zeta)=\kappa_{2n}$. This number is nonzero by the positive odd Taylor coefficients of $\tan z$ and the relation between $\tan z$ and $(\log\cosh z)'$. Since $(1-x^n)d_n\to1$, the extra loops give exactly the stated factor $[-2n(2n-1)]^{k-2n}$.

At $n=1$, every positive index is singular. The maximum $k-1$ visits require entering and exiting at index one, with all intermediate edges of cost one. After multiplying by $(1-x)^{k-1}$, the factor from each $d_i$ is $1/i$. Entry from zero has coefficient one, exit has coefficient $w_1=1/2$, and the intermediate edges have the coefficients of $A$. In a return path, upward and downward steps occur equally often. Consequently every path with $k-2$ steps has the same sign $(-1)^{k-2}$, and the path consisting only of loops is nonzero. The pole bound is attained at every root in the claim. No other poles occur because the only denominators introduced by the recursion are $1-x^i$.

**2. Scaling.** For $t=\lambda s$ write the one-step predictor increment at $U=u$ as
$$\Delta=(a-1)u+a\eta,\qquad \eta=\frac{eb(1-u^2)}{1+ebu}.$$
Conditionally on $u$, the mean of $\eta$ is zero, its variance is $b^2(1-u^2)^2/(1-b^2u^2)$, and its signed third moment is $-2b^4u(1-u^2)^3/(1-b^2u^2)^2$. Its fourth absolute moment is $O(s^2)$ uniformly on $[-1,1]$ and on the indicated $\lambda$ sets. Since $a=\sqrt{1-s}$, Taylor expansion for $f\in C^4([-1,1])$ yields
$$\mathbb E[f(u+\Delta)-f(u)\mid u]=s\mathcal L_\lambda f(u)+O(s^2)\|f\|_{C^4},\qquad
\mathcal L_\lambda f=-\frac{u}{2}f'+\frac{D(u)}2 f'',\quad D(u)=\lambda(1-u^2)^2.$$
Here the signed third moment is used before bounding the fourth-order remainder. Thus stationarity gives $|\mathbb E\mathcal L_\lambda f(U)|=O(s)\|f\|_{C^4}$.

Set $c=1/(2\lambda)$ and $\rho(u)=(1-u^2)^{-2}\exp[-c/(1-u^2)]$ on $(-1,1)$. It obeys $(D\rho)'=-u\rho$. Let $M_i=\int_{-1}^1 u^{2i}\rho(u)\,du/\int_{-1}^1\rho(u)\,du$. To bound the difference between $\mathbb E U^2$ and $M_1$, solve $\mathcal L_\lambda f=u^2-M_1$ using
$$f'(u)=\frac{2}{D(u)\rho(u)}\int_{-1}^{u}(v^2-M_1)\rho(v)\,dv.$$
The solution has a bounded $C^4$ norm uniformly for $\lambda$ in the indicated compact sets. Indeed for $u\ge1/2$, use the negative of the complementary integral and substitute $y=1/(1-v^2)$. With $q=1-u^2$ its expression becomes
$$f'(u)=-\frac1\lambda\int_0^\infty
    \frac{1-q/(1+qr)-M_1}{\sqrt{1-q/(1+qr)}}e^{-cr}\,dr.$$
For $0\le q\le3/4$, the denominator is at least $1/2$. Its integrand and three $q$-derivatives are bounded by a polynomial in $r$ times $e^{-cr}$ with uniform coefficients, since $|M_1|\le1$ and $1+qr\ge1$. This extends $f'$ through $u=1$ with the required derivatives. Oddness of $f'$ handles $u=-1$. On the remaining closed central interval the original formula is smooth with uniform bounds by positivity of $D\rho$ there and integrability of $\rho$, uniformly on compact $\lambda$ sets. Take $f(0)=0$. By continuity the equation holds at the endpoints too. Stationarity now gives $\mathbb E U^2=M_1+O(s)$. The entropy series and $|U|\le1$ give $F=(t/2)\mathbb E U^2+O(t^2)$.

To evaluate $M_1$, put $u=\tanh v$ in the integrals. Their weights are respectively $\sinh^2 v\exp[-c\cosh^2 v]$ and $\cosh^2 v\exp[-c\cosh^2 v]$. With $r=2v$, the integral representation of $K_\nu$ in DLMF 10.32.9 gives the ratio in Claim 2. In particular no convergence theorem for stationary distributions of discretized diffusions is required. The differential operator itself is the classical two-state Wonham operator in predictor-mean coordinates.

**3. Scaling series and coefficient growth.** Integrating the operator against $\rho$ annihilates each polynomial because $(D\rho)'=-u\rho$ and $D\rho$ tends to zero at both endpoints. Applying this to $u^{2i}$ gives $M_0=1$ and
$$M_i=\lambda(2i-1)(M_{i-1}-2M_i+M_{i+1}).$$
In particular $M_1\le\lambda$, since the right-hand integrand for $i=1$ is $\lambda(1-u^2)^2$. Hence all positive moments are $O(\lambda)$ uniformly in the index. Iterating the recursion finitely many times gives the asymptotic expansion $M_1\sim\sum_{j\ge0}(A^j)_{11}\lambda^{j+1}$: after the term of degree $j+1$, the remainder is $\lambda^{j+1}(A^{j+1}M)_1=O(\lambda^{j+2})$, a finite linear combination of positive moments. Multiplying by $\lambda/2$ gives precisely the claimed pole coefficients.

For their growth, apply DLMF 10.40.2 to $K_0$ and $K_1$ at $z=1/(4\lambda)$ and remove the common factor $\sqrt{\pi/(2z)}e^{-z}$. Write $N(\lambda)$ and $B(\lambda)$ for the formal half-difference and half-sum of the resulting series, so that $N_0=0$, $B_0=1$ and $[\lambda^j](N/B)=2L_{j+1}$. With $j\ge1$ set $C_j=2^j((1/2)_j)^2/j!$. The $K_0$ coefficient at order $j$ is $(-1)^j C_j$. The $K_1$ coefficient divided by the $K_0$ coefficient is $-(2j+1)/(2j-1)$, by telescoping the standard Bessel coefficient products. Therefore
$$N_j=(-1)^{j-1}\frac{2j}{2j-1}C_j,\qquad B_j=(-1)^{j-1}\frac{1}{2j-1}C_j.$$
With $T_j=2^{j-1}(j-1)!$, Stirling's formula gives $C_j/T_j=2j[\binom{2j}{j}/4^j]^2\to2/\pi$. Thus $N_j$ has magnitude asymptotic to $(2/\pi)T_j$, and $B_j=O(T_j)$ suffices for the quotient estimate. Indeed if $R=N/B$, then $R_j=N_j-\sum_{i=1}^{j-1}B_iR_{j-i}$ and
$$\sum_{i=1}^{j-1}\frac{T_i T_{j-i}}{T_j}
=\frac{1}{2(j-1)}\sum_{r=0}^{j-2}\binom{j-2}{r}^{-1}\le\frac{3}{2(j-1)}.$$
The last bound follows by using the two endpoint terms and $\binom{j-2}{r}\ge j-2$ on the interior, with $j=2,3$ immediate. The recurrence therefore gives bounded $|R_j|/T_j$ by induction: start beyond an index where the convolution factor times $\sup_i|B_i|/T_i$ is at most $1/2$ and take the bound to cover the finite prefix and twice $\sup_i|N_i|/T_i$. It then gives $R_j=N_j+O(T_j/j)$, which proves the asserted signed growth.

**4. Algebraic obstruction at the corner.** A polynomial relation for $\bar H$ would give one for $F$ after an invertible affine change of the dependent variable. The parameter change from $(\alpha,p)$ to $(s,b)$ is analytic and invertible at the corner since $s=4\alpha(1-\alpha)$ and $b=1-2p$. Write the putative relation as $\sum_{j=0}^J p_j(s,b)F^j=0$ with analytic coefficients. For each nonzero $p_j$, let $d_j$ be the least $2m+n$ with nonzero coefficient of $s^m b^n$. Then
$$p_j(r^2,qr)=r^{d_j}P_j(q)+O(r^{d_j+1}),$$
where $P_j$ is a nonzero polynomial since the exponents $n$ in the terms with $2m+n=d_j$ are distinct. Claim 2 gives $F=r^2G(q^2)+O(r^4)$ for each $q>0$ fixed. Divide the relation by the least power $r^{d_j+2j}$ and take $r\downarrow0$. This yields a nonzero polynomial in $(q,G(q^2))$ that vanishes for all $q>0$. Consequently $G$ would be algebraic over $\mathbb C(\lambda)$ since $q=\sqrt\lambda$ is algebraic over this field. Newton–Puiseux gives a convergent fractional-power expansion at zero for the branch along the positive real axis. Its nonzero exponents must be nonnegative integers with coefficients from Claim 3 by uniqueness of power asymptotics. The factorial growth contradicts convergence. A meromorphic germ would itself give a polynomial relation of degree one.

## Verification

Run `python3 attempts/hidden-markov-entropy-rate/code/verify_pole_multiplicities.py`. The checker uses exact rational and cyclotomic arithmetic to compare 15 full denominators and 64 local leading coefficients with the finite predictor recursion through $k=16$. It independently reproduces 256 tridiagonal path coefficients by exact division of the Bessel asymptotic series. These finite checks support the derivations above. The infinite-order and joint-scaling conclusions use the proofs in this file. The catalog has `lean_status: pending` for this question and no frozen theorem. This attempt has had no independent review.

## Dead ends

For an interior fixed choice such as $\alpha=p=0.1$, the fixed-parameter high-noise coefficients become numbers. Alternatively, summing the coefficient poles at a fixed nonzero $b$ would require a complex convergence or continuation result near roots of unity. The factorial growth proved here also prevents treating the real scaling series as a convergent resummation. I tried a finite-state filter at an interior pair. This cannot give an exact reduction by finiteness of predictor support: both strictly increasing update maps preserve the support, since each sign has strictly positive probability. On a finite support they would be increasing permutations, hence fix every point. Their only possible common fixed point would satisfy $a(u+b)/(1+bu)=a(u-b)/(1-bu)$, which forces $|u|=1$, outside the predictor range $[-a,a]$. An interior closed-form evaluation and the arithmetic nature of individual values remain open.

## References

- `2026-12-12-codex-new-r1-b.md` proves the first simple pole at each primitive root and the no-algebraic-PDE result. The exponent pattern in Claim 1 appears as finite evidence in `2026-12-12-claude-opus-5-5-check-differential-obstruction.md` and `2026-12-12-claude-opus-5-5-referee-transcendence.md`, which also supply independent checks of the earlier proofs.
- G. Han and B. Marcus, [Analyticity of Entropy Rate of Hidden Markov Chains](https://hub.hku.hk/bitstream/10722/156183/1/content.pdf), IEEE Trans. Inf. Theory, 2006, Theorem 1.1. O. Zuk et al., [Taylor series expansions for the entropy rate of Hidden Markov Processes](https://arxiv.org/pdf/cs/0510005), author version of ICC 2006, symmetric expansion around the independent-chain point in §III. H. D. Pfister, [The Capacity of Finite-State Channels in the High-Noise Regime](https://arxiv.org/pdf/1001.1214), author version of the [2011 chapter](https://www.cambridge.org/core/books/abs/entropy-of-hidden-markov-processes-and-connections-to-dynamical-systems/capacity-of-finitestate-channels-in-the-highnoise-regime/7D05AE98B5683B0774048ECFA0615F7D), §3. These cover analyticity and expansions along single-parameter directions.
- C. Nair, E. Ordentlich, and T. Weissman, [Asymptotic Filtering and Entropy Rate of a Hidden Markov Process in the Rare Transitions Regime](https://web.stanford.edu/~tsachy/pdf_files/On%20asymptotic%20filtering%20and%20entropy%20rate%20for%20a%20hidden%20Markov.pdf), IEEE Information Theory Workshop, 2005, Theorem 3.2, bounds the rare-transition regime with fixed observation error. Y. Peres and A. Quas, [Entropy Rate for Hidden Markov Chains with Rare Transitions](https://web.uvic.ca/~aquas/papers/paper30.pdf), Theorem 1 in the author copy, also holds for a fixed observation channel. The coupled limit here sends the observation channel to complete noise and gives a second-order error bound there.
- P. Baxendale, P. Chigansky, and R. Liptser, [Asymptotic Stability of the Wonham Filter](https://arxiv.org/pdf/math/0205230), author version of SIAM J. Control Optim., 2004, equation (1.4), gives the continuous-time Wonham equation. See also C. Bernardin et al., [To spike or not to spike](https://arxiv.org/pdf/2211.02032), equation (2.4), for the two-state equation. The drift and variance in Claim 2 match its symmetric two-state case under an affine coordinate change. The new part of the argument is the discrete entropy approximation and its link to the exact highest pole coefficients. [NIST DLMF 10.32.9](https://dlmf.nist.gov/10.32.E9), [10.40.2](https://dlmf.nist.gov/10.40.E2) and [10.17.1](https://dlmf.nist.gov/10.17.E1) give the Bessel integral and asymptotic coefficients.
- P. Flajolet and R. Sedgewick, [Analytic Combinatorics](https://ac.cs.princeton.edu/home/AC.pdf#page=512), Theorem VII.7, for convergence of Newton–Puiseux expansions of algebraic functions.
- Novelty search on 2026-12-13 covered “hidden Markov entropy high-noise cyclotomic pole multiplicity,” “hidden Markov entropy weak observations rare transitions joint limit,” and “Wonham filter two-state invariant measure Bessel.” I did not find the all-order multiplicities, the discrete-to-Wonham entropy estimate with its error term, or the identification of its asymptotic coefficients with the leading poles in the sources checked.
