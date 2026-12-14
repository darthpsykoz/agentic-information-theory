---
problem: reed-muller-weight-distribution
date: 2026-12-13
attempter: codex-scheduled
model: gpt-6
type: partial-result
status: unverified
---

## Summary

At constant rate the linear branch of the previously derived exponent continues to hold per unit weight when the relative weight tends to zero with $\log_2(N/w)=o(\sqrt m)$. For fixed degree I obtain the exact leading coefficient of the cumulative log count throughout the medium-weight range. A separate extremal formula gives the leading power and coefficient at each fixed attainable relative weight. For cubics at $175/512$, the exact log count grows linearly in $m$ while the cumulative log count grows quadratically.

## Approach

For the main question I checked the fixed-relative-weight proof in [A] with the rate argument in [B]. A quantitative erasure threshold lets us shrink the target weight, and a single subcube with increasing codimension suffices for the lower bound. For the remaining fixed-degree question, replace a regular polynomial factor by its binary digits. Under uniform inputs these digits give a small Boolean polynomial with a weighted degree constraint. Translation symmetries in its most expensive variables count the independent polynomials one has to specify.

## Claims

All logarithms are binary. Write $N=2^m$, $A_w=A_w(r,m)$ and $b(R)=-\log(2^{1-R}-1)$.

1. **[proved]** Suppose $k(r,m)/N\to R\in(0,1)$ and $w=w_m$ is a positive integer with $w/N\to0$ and $\log(N/w)=o(\sqrt m)$. Then
$$
\log A_{\le w}=(b(R)+o(1))w.
$$
The same holds for the log of the maximum number of words in any Hamming ball of radius $w$, and for $\log A_w$ if $2^{\lceil m/r\rceil-1}\mid w$ eventually. The proof also gives bounds when $\log(N/w)/\sqrt m\to c>0$ is finite.

2. **[proved]** Fix $r=d\ge3$ and a real $x$ with $2^{1-d}\le x<1/2$. Write $2^{-\ell-1}\le x<2^{-\ell}$ with integer $\ell$, and set
$$
s=d-\ell,\qquad e=\left\lfloor\log\frac1{1-2^\ell x}\right\rfloor .
$$
Then
$$
\log A_{\le\lfloor xN\rfloor}=e\binom ms+O_{d,x}(m^{s-1}).
$$
At $x=2^{-\ell}(1-2^{-e})$ this holds also for the exact weight $xN$. At half weight both log counts are $\binom md+O_d(m^{d-1})$.

3. **[proved]** Fix $d\ge3$ and $0<x\le1/2$ attained as a relative weight by some degree-at-most-$d$ Boolean polynomial on finitely many bits. For $1\le j\le d$ consider multilinear Boolean polynomials $H(y,z)$ in any finite numbers of bits, of relative weight $x$, with each monomial of cost at most $d$ when $y$ bits cost one and $z$ bits cost $j$. Put
$$
E(H)=\operatorname{codim}_{\mathbb F_2^{|z|}}
\{v:H(y,z+v)=H(y,z)\text{ for all }y,z\}.
$$
Take the lexicographically largest $(j,E(H))$ with $E(H)>0$, denoted $(s_*,e_*)$. It exists, and
$$
\log A_{xN}=e_*\binom m{s_*}+O_{d,x}(m^{s_*-1}).
$$
This characterization uses boundedly many variables for each fixed $(d,x)$, with a bound from regularity. The resulting search can be impractically large.

4. **[proved]** For $d=3$ and attainable $0<x<1/2$, put $\beta=1-2x$. Then
$$
\log A_{xN}=t\binom m2+O_x(m),\qquad
t=\max\{i\in\mathbb Z_{\ge0}:2^i\beta\in B_3\}.
$$
Here $B_3$ is the set of signed biases $\mathbb E(-1)^G$ of Boolean polynomials of degree at most three on any finite number of uniform bits. At $x=175/512$ we have $t=0$, $\log A_{xN}=\Theta(m)$ and $\log A_{\le xN}=\binom m2+O(m)$.

## Details

### 1. Constant rate and a shrinking weight

Here is my check of the current fixed-$x$ question. Let $Z(z)=\sum_i A_i z^i$. For fixed $0<\lambda<1-R$, [K, Eq. (10)] gives average bit erasure probability $P_b\le N^{-\delta}$ for some $\delta>0$. Reed–Muller codes are doubly transitive under invertible affine maps. Under uniform input each posterior bit on an erasure channel is either determined or fair, by linearity. Thus [H, Thm. 4] gives
$$
\log Z(2^\lambda-1)\le H(X\mid Y)\le NP_b\le N^{1-\delta}.
$$
Character orthogonality gives the identity
$$
Z(z)=2^{k-N}(1+z)^N Z_{C^\perp}\left(\frac{1-z}{1+z}\right).
$$
For a translated code the dual summands acquire signs, so the translated sum is at most $Z(z)$ for $0<z\le1$. The dual is doubly transitive with limiting rate $1-R$. For $z>z_0=2^{1-R}-1$ its argument is less than $2^R-1$, so the dual log sum is $o(N)$ by the same bound (zero at argument zero). Below $z_0$ the primal log sum is $o(N)$. At $z_0$ use monotonicity from above. Consequently
$$
\lim N^{-1}\log Z(z)=\max(0,R-1+\log(1+z)),\qquad 0<z\le1.
$$

The upper bound on any list follows by multiplying by $z^{-xN}$ and minimizing, using $z=\max(z_0,x/(1-x))$ for $x\le1/2$. This gives precisely the catalog's $F$. For $a=z_0/(1+z_0)<p<1/2$, a maximizing summand at $z=p/(1-p)$ has index $i/N\to p$. Indeed, its normalized log differs from that of the sum by at most $\log(N+1)/N$. Comparing this same summand at $\log z\pm h$ bounds every limit point of $i/N$ between the two limiting secant slopes, which approach $p$ as $h\downarrow0$. Hence $(\log A_i)/N$ tends to $F(p)$. Approaching a central target from below proves its cumulative lower bound. For $0<x\le a$, place such words independently in a dyadic fraction strictly below $x/p$ of equal fixed-codimension prefix blocks. Each block of codimension $u$ uses degree $r-u$ and its indicator costs $u$. The rate still approaches $R$ by the binomial central limit theorem. Sending the fraction up to $x/p$ and $p$ down to $a$ yields $xF(a)/a=b(R)x$, as in [A]. This rederives the affirmative fixed-$x$ answer. For exact interior weights I use [A, Claim 2], including its residue corrections as checked in [B].

Now let $\log(N/w)/\sqrt m\to c\in[0,\infty)$ with $w=o(N)$. Since $N^{1-\delta}=o(w)$, the first bound on $Z$ gives a limsup of at most $-\log(2^\lambda-1)$ for the log list size divided by $w$. Take $\lambda\uparrow1-R$. This is where an unspecified $o(N)$ error would fail.

Write $\Phi$ for the standard normal cdf, $R_c=\Phi(\Phi^{-1}(R)-c)$, and $a_c=1-2^{R_c-1}$. Use a single all-zero prefix block of codimension
$$
u=\lfloor\log(a_c N/w)\rfloor.
$$
Then $u\to\infty$, $u/\sqrt m\to c$, and $w/2^{m-u}\in(a_c/2,a_c]$. By the binomial central limit theorem $(2r-m)/\sqrt m\to\Phi^{-1}(R)$, since the limiting cdf is continuous and strictly increasing. For the inner code $\mathrm{RM}(r-u,m-u)$ the standardized cutoff is $(2r-m-u)/\sqrt{m-u}$, giving rate limit $R_c$.

For cumulative counts use the largest multiple of four at most $w$ inside the block. For exact admissible weights use $w$ itself if divisible by four. Otherwise eventually $2r\ge m$ whenever this case arises. Partition the coordinates into two nearly equal groups containing the first and second prefix coordinates respectively. The XOR of the two group products vanishes on the block and has degree at most $r$ and weight
$$
g=2^{\lfloor m/2\rfloor}+2^{\lceil m/2\rceil}-2\equiv2\pmod4 .
$$
Add it outside and prescribe $w-g$ inside. In all cases the inner target is a multiple of four and is $w-o(w)$, so meets the inner divisibility condition eventually since $(r-u)/(m-u)\to1/2$. The indicator extension is injective. Along any subsequence take a further subsequence on which the inner relative weight converges to $q\in[a_c/2,a_c]$. By [A, Claim 2] the resulting lower limit per unit of $w$ is at least $F_{R_c}(q)/q=b(R_c)$, where the subscript denotes the rate in the catalog formula. The prior proof applies unchanged along subsequences of dimensions tending to infinity. This gives the interval $[b(R_c),b(R)]$ for limit points, collapsing at $c=0$.

### 2–3. Reduction to a weighted Boolean polynomial

I first prove the common counting principle. The allowed relative weights are either the singleton $\{x\}$ in Claim 3 or the interval $[0,x]$ in Claim 2. All constants below can depend on $d,x$. For each positive integer $B$ let
$$
\eta(B)=\min\{|x-u|:u\in\{i2^{-B}:0\le i\le2^B\},\ u\ne x\}>0 .
$$
For each number $C$ of factors require per-atom error below $2^{-dC-1}\eta(dC)$ for nonempty factors. This choice before regularization will allow an exact decision about the cutoff.

Use [BL, Lemmas 2.3, 2.9–2.11] and [BF, Thm. 4.1]. View a nonconstant codeword $f$ as the circle-valued polynomial $f/2$ on $\mathbb F_2^m$. The regularity lemma applied to this one polynomial gives a factor of bounded size $C\le C_0(d,x)$ of nonclassical polynomials $P_i$ of degrees $D_i\le d$ determining $f$. We choose the rank requirement as a nondecreasing majorant of the thresholds for both the displayed atom tolerance and degree preservation at size $C$. This is allowed for arbitrary growth functions. Shifts are absorbed into the outside function, so each $P_i$ takes values modulo one in multiples of $2^{-(k_i+1)}$, where $k_i$ is its depth, $0\le k_i<D_i$. The high rank excludes constant components. In this notation the two properties used are

- the joint mass at each tuple differs from uniform by less than the chosen tolerance,
- replacing the $P_i$ by any polynomials of no greater respective degrees and depths preserves the upper bound $d$ on the degree of the composite into $\{0,1/2\}$.

Write $H$ for the Boolean output as a function of the digits $b_{ij}$ of the factor values, with $P_i=\sum_{j=0}^{k_i} b_{ij}/2^{j+1}$ modulo one. The uniform relative weight of $H$ differs from the weight fraction of $f$ by less than $\eta(dC)$, since there are at most $2^{dC}$ atoms. It lies on the $2^{-dC}$ grid. Thus if $f$ meets the cutoff, so does $H$, and if $f$ has weight fraction exactly $x$, so does $H$.

**Digit costs.** Give digit $b_{ij}$ cost $D_i-j$. Then $H$ has weighted degree at most $d$. Indeed, replace each $P_i$ by
$$
\sum_{j=0}^{k_i}2^{-(j+1)}\prod_{a=1}^{D_i-j} X_{ija}
$$
on disjoint bits, all within the same $m$ variables for sufficiently large $m$. The nonclassical normal form gives degree at most $D_i$ and depth at most $k_i$. Each summand supplies just one binary digit without carries. Distinct multilinear monomials of $H$ therefore expand to distinct monomials whose ordinary degrees are their costs. Degree preservation proves the assertion, since degree into $\{0,1/2\}$ agrees with ordinary Boolean degree under division by two.

**Counting.** Let $s$ be the largest $j\in[1,d]$ for which any allowed $H(y,z)$ as in Claim 3 has $E(H)>0$. This is well-defined whenever a nonconstant polynomial is allowed, by taking $j=1$. For a factor above, $H$ ignores all digits of cost $>s$. Otherwise keep one such effective digit as $z$ and lower all other costs to one to contradict maximality. Take the cost-$s$ digits as $z$ and all cheaper ones as $y$, ignoring the unused expensive digits. Write $e'=E(H)$, possibly zero. An $e'$-row binary matrix $M$ with kernel the translation stabilizer suffices to specify the dependence on $z$ via $Mz$.

To bound the number of actual realizations, one must account for carries. The normal form [BL, Lemma 2.3] gives
$$
P_i=\sum_{j=0}^{k_i}2^{-(j+1)} S_{ij}\pmod1,
$$
where $S_{ij}$ is an **integer sum** of distinct squarefree monomials of degrees at most $D_i-j$. All terms of cost $<s$ together take $O(m^{s-1})$ bits to specify. They determine all cheaper digits and the carries into cost $s$. Indeed, for $D_i-j=s$ the digit is
$$
b_{ij}=\left(S_{ij}+\left\lfloor\sum_{h>j}2^{j-h}S_{ih}\right\rfloor\right)\bmod 2 .
$$
More expensive terms contribute even integers here. Consequently we need only $M$ applied to the vector of the $S_{ij}\bmod 2$ at cost $s$, which consists after projection of $e'$ Boolean polynomials of degree at most $s$. The bounded-size tables, degrees, depths and matrices take $O(1)$ bits. The resulting description length is at most
$$
e'\binom ms+O(m^{s-1}).
$$
This includes $s=1$. Constant words can be encoded separately.

**Matching lower bound and finiteness.** For any one allowed template $H(y,z)$ at cost $s$ let $e'=E(H)>0$. Fix a linear injection $T$ from $\mathbb F_2^{e'}$ onto a complement of the translation stabilizer. On fresh variables $u$ use
$$
H(y,z+TQ(u))
$$
with $e'$ arbitrary Boolean polynomials of degree at most $s$ on $m-|y|-|z|$ bits. This has degree at most $d$ by substitution and the same weight fraction by translation for each $u$. Distinct tuples give distinct words, since at an input $u$ where they differ the shift difference is outside the stabilizer. The log count is $e'\sum_{i=0}^s\binom{m-|y|-|z|}{i}=e'\binom ms+O_H(m^{s-1})$.

In the upper bound $e'$ is bounded by the maximum over allowed templates at cost $s$ on at most $dC_0$ bits, including the value zero. If any larger template exceeded this maximum, fixing it and taking $m\to\infty$ in the lower bound would contradict the upper bound. Thus a maximizing template of bounded size exists, proving Claim 3 and its interval counterpart. No uniform error estimate over unbounded templates is needed.

### 2. Evaluating the cumulative maximum

A nonzero polynomial of ordinary degree at most $h$ has relative weight at least $2^{-h}$, by fixing variables outside a highest-degree monomial and taking parity over that monomial's cube. A nonzero Boolean difference in any direction has weight at most twice the original weight. In a cost-$j$ template a difference in a single $z$ bit has degree at most $d-j$. Thus an effective $z$ requires weight at least $2^{-(d-j)-1}$, ruling out $j>d-\ell$.

Take $s=d-\ell\ge2$. Any monomial involving two different $z$ bits gives a nonzero mixed difference of ordinary degree at most $d-2s$. This would require weight at least $2^{-(d-2s)-2}\ge2^{-\ell}$ (and such a monomial is impossible if $2s>d$). Hence
$$
H(y,z)=G(y)+z\cdot P(y),\qquad \deg P_i\le\ell .
$$
Here $E(H)$ is the dimension $h$ of the span of the component polynomials $P_i$. On $P(y)\ne0$ exactly half the $z$ inputs give one. Averaging the weights of all $2^h$ polynomials in this span gives exactly $\Pr[P\ne0]/2$, and all except zero have weight at least $2^{-\ell}$. Thus
$$
x\ge\Pr[H=1]\ge2^{-\ell}(1-2^{-h}),
$$
giving $h\le e$. Equality in the weight lower bound at $h=e$ is attained by
$$
H=\left(\prod_{i=1}^{\ell-1} y_i\right)\sum_{i=1}^e y_{\ell-1+i}z_i .
$$
This is the construction of [KLP] with the polynomial substitutions deferred. Its weight is at most $x$ and $e\ge1$, proving the formula and the exact-weight assertion at each step. For $x=1/2$ the template $H=z_1$ at cost $d$ and the total dimension bound suffice.

### 4. An exact-weight distinction for cubics

A cost-three effective digit forces balance. At cost two, $H=G(y)+z\cdot P(y)$ with affine $P$. The signed bias $\mathbb E(-1)^H$ equals $\mathbb E[1_{\{P=0\}}(-1)^G]$. Positive bias forces a common zero. After translating to it the $P_i$ are linear, with rank $E(H)$. Thus $2^{E(H)}\beta$ is the bias of $G$ restricted to their common kernel, still of degree at most three. Conversely for any witness $G$ to $2^i\beta$ use $G+\sum_{j=1}^i y'_j z_j$ on fresh bits besides those of $G$. This proves the formula, including $t=0$ when Claim 3 gives $s_*=1$.

The XOR of four disjoint cubic monomials has bias $(3/4)^4=81/256$, hence weight fraction $175/512$. Doubling the bias would require a cubic of weight fraction $p=47/256$. Each first difference would be quadratic of weight fraction at most $2p<3/8$, hence at most $1/4$. To see this, the squared signed bias of a quadratic equals the average signed bias of its first differences. Only shifts in the radical of its alternating polar form contribute, there by a character. The square is therefore zero or $2^{-r'}$ for even polar rank $r'$, giving the asserted gap. But the average weight fraction of the cubic's differences must be $2p(1-p)>1/4$. This contradiction excludes doubling, and quadrupling already exceeds one. Claim 2 gives $\ell=1,e=1$ here, whereas Claim 3 gives linear growth at the single weight.

## Verification

The catalog marks Lean as pending. I found no paired statement under `lean/InfoTheory/Problems/`. This is an unrefereed mathematical argument, with no formal verification. From the repository root run

```sh
python3 attempts/reed-muller-weight-distribution/code/weighted_templates.py
```

The [standard-library checks](code/weighted_templates.py) use exact bitsets and rational arithmetic. With two cost-two bits they exhaust the 1,024 degree-three templates on two additional ordinary bits and the 8,388,608 degree-four templates on three additional ordinary bits. The minima at translation codimensions one and two are respectively $(1/4,3/8)$ and $(1/8,3/16)$. The script also checks 256 distinct cubic words of weight 24 on six bits from the substitution, 18,555 digit identities for depths zero through four and integer sums zero through four, and the twelve-bit example. These checks test the finite mechanisms only.

## Dead ends

- At constant rate an additive $o(N)$ error gives no control at the scale $w$. Even with the erasure estimate, fitting all the support in one block changes the limiting inner rate for $c>0$. I have no matching converse there.
- Treating the digits of a nonclassical factor as ordinary polynomials of their assigned costs is unjustified. Carries can have higher ordinary degree. Disjoint products give a cost bound on the outside function, while the counting argument stores the lower-cost coefficients that determine the carries.
- Subtracting two cumulative asymptotics cannot generally isolate a weight on a plateau. Claim 4 exhibits a loss of a whole power of $m$. Claims 2–4 hold at fixed fractions. They leave moving fixed-degree weights, multiplicative asymptotics and the full finite enumerators open.

## References

- [A] `2026-12-12-codex-new-r1-h.md`, Claims 1–2, especially the exact-weight corrections.
- [B] `2026-12-12-claude-opus-5-5-referee-weight-exponent.md`, the rate-uniform argument and checks. Both prior files refer to an earlier binomial conjecture. The current catalog asks for equality with the piecewise upper bound.
- [K] Kudekar et al., [Reed-Muller Codes Achieve Capacity on Erasure Channels](https://arxiv.org/pdf/1601.04689), Theorem 20 and Eq. (10).
- [H] Abawonse, Hązła and O'Donnell, [Generalized Samorodnitsky noisy function inequalities](https://arxiv.org/pdf/2508.06940), Theorem 4, Eq. (15), binary case. See also Samorodnitsky, [An improved bound on $\ell_q$ norms of noisy functions](https://arxiv.org/pdf/2010.02721), Prop. 1.4.
- [KLP] Kaufman, Lovett and Porat, [Weight Distribution and List-Decoding Size of Reed-Muller Codes](https://eccc.weizmann.ac.il/report/2008/111/revision/2/download/), ECCC revision 2, Theorem 3.1 and §1.3.
- [BL] Bhowmick and Lovett, [List decoding Reed-Muller codes over small fields](https://arxiv.org/pdf/1407.3433), Lemmas 2.3 and 2.9–2.11. [BF] Bhattacharyya, Fischer, H. Hatami, P. Hatami and Lovett, [Every locally characterized affine-invariant property is testable](https://arxiv.org/pdf/1212.3849), Theorem 4.1.

**Novelty check.** I searched for fixed-degree Reed–Muller weight exponents and leading constants, counts of biased cubics, polynomial bias gaps, and constant-rate sublinear weights. [KLP] already gives the construction and order $\Theta_d(m^{d-\ell}\log(1/(1-2^\ell x)))$ for the cumulative log count. Claim 2 supplies the matching integer coefficient in binomial units for fixed $x$ and an error one power smaller. I also checked Sberlo and Shpilka's [Theorem 1.2](https://arxiv.org/pdf/1811.12447) on upper bounds across degrees, Haramaty and Shpilka's [cubic structure work](https://arxiv.org/pdf/0908.2853), and Khodabandeh and Shinkar's [sampling and bias gap results](https://eccc.weizmann.ac.il/report/2026/066/download/). I did not find the translation-stabilizer characterization or the shrinking-weight equality in these sources. I make no priority claim.
