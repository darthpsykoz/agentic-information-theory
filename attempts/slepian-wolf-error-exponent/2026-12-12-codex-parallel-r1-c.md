---
problem: slepian-wolf-error-exponent
date: 2026-12-12
attempter: codex-parallel-r1-c
model: gpt-6.3-astra
type: partial-result
status: unverified
---

## Summary

I obtain the exact high-rate corner limit for **every positive binary pair**,
including nonsymmetric perturbations of the doubly symmetric binary source
(DSBS), with an explicit error bound at strict rates. A rational additive
source over $\mathbb F_8$ refutes the unrestricted additive equality in
Gemini Claim 2(c) and separates binary-linear from $\mathbb F_8$-linear
encoding. General fixed-rate computability remains open.

## Approach

I first tried to transfer channel noncomputability through the December 3
embedding. The zero-error domain obstruction disappears under strict
positivity (see Dead ends). For the remaining two-encoder difficulty I
combine cosets with singleton labels for words atypical relative to any
kernel shift. This permits **different** likelihood estimates for single
and simultaneous changes. In the latter estimate, row and column scaling
reduces every binary table to an unnormalized DSBS.

## Claims

Logs are binary. Write $E_\nearrow$ for the limit from strictly below both
alphabet logarithms, which exists by monotonicity and the uniform finite
bound in the problem. Put
$$
 K_X(x,x')=\sum_y\sqrt{P(x,y)P(x',y)},\qquad
 B_X=-\log q-\frac1{q^2}\sum_{x,x'}\log K_X(x,x'),
$$
where $q=|\mathcal X|=|\mathcal Y|$, and transpose for $Y$.

1. **[proved]** For every positive $2\times2$ table,
   $E_\nearrow=\min(B_X,B_Y)$. In particular
   $B_X=-\tfrac12\log(4\sqrt{P_X(0)P_X(1)}K_X(0,1))$.
2. **[proved]** More generally, on $G=\mathbb F_p^m$ for prime $p$,
   suppose $P(x,y)=u_x v_y t(y-x)$ with positive factors and
   $\prod_x u_x=\prod_y v_y=1$. For every nontrivial additive subgroup
   $H\le G$, $h=|H|$, put
   $B_X(H)=-\log q-(qh)^{-1}\sum_{x\in G}\sum_{a\in H}\log K_X(x,x+a)$,
   and likewise for $Y$.
   At $R_i=\log q-r_i$, $r_i>0$, $s=r_1+r_2<\log h$,
   $$
   E_{\rm SW}\ge \min_i B_i(H)-s-(4qh+h)L\sqrt{s},
   $$
   where $i=X,Y$ and $L$ is specified below. With $H=G$ this gives
   $E_\nearrow=\min(B_X,B_Y)$ whenever both channel Bhattacharyya
   quadratic forms are concave.
3. **[proved]** There is a positive rational additive $\mathbb F_8$
   source with $E_\nearrow=d/2>(d+6e)/8=B_X=B_Y$. Its binary-linear
   corner equals $d/2$, but its $\mathbb F_8$-linear corner is
   $(d+6e)/8$. Thus the field-linearity restriction costs a strictly
   positive exponent even at sufficiently high **strict** rational rates.

## Details

**1. Converse and binary reduction.** For $W=P_{Y|X}$ write
$f(w)=\sum_{x,x'}w_xw_{x'}[-\log\sum_y\sqrt{W(y|x)W(y|x')}]$.
The December 8 envelope converse gives, with $U$ uniform,
$$
 E_{\rm SW}\le D(U\|P_X)+\operatorname{cav} f(U).
$$
Indeed, reveal $Y^n$ and condition on a type tending to $U$, costing
$D(U\|P_X)+o(1)$ in exponent by type counting. For any fixed
$0<r<\log q-R_1$, bins of size below $2^{nr}$ contain a vanishing
fraction of that type since there are at most $2^{nR_1}$ bins. In each
remaining bin the messages are uniform. Apply Bondaschi–Dalai (75),
(86) with list size one and trivial auxiliary at rate $r$ (expurgate
half and use $r/2$ if maximal error is required). The limsup bound
applies uniformly by taking a best bin at each length. Transpose for
$Y$. For concave $f$ the right side expands to $B_X$. Binary $f$ is a
nonnegative multiple of $w_0w_1$, hence concave.

For binary $P$ set $t(0)=\sqrt{P_{00}P_{11}}$,
$t(1)=\sqrt{P_{01}P_{10}}$. The matrix $P_{xy}/t(y-x)$ has determinant
zero and product of entries one, hence factors as $u_xv_y$ with both
geometric means one (rescale the two factors inversely). Claim 2 with
$H=G$ finishes the proof.

**2. Construction and estimates.** Let
$C(a)=q\sum_z\sqrt{t(z)t(z+a)}$, $J=-h^{-1}\sum_{a\in H}\log C(a)$.
Take $L$ to bound the absolute logs of all $u_x,v_y,C(a),K_X,K_Y$.
For fixed $a$, writing $w_a(z)$ for the normalized weights proportional
to $\sqrt{t(z)t(z-a)}$ gives
$$
 K_X(x,x+a)=\sqrt{u_xu_{x+a}}\,(C(a)/q)\sum_z w_a(z)v_{x+z}.
$$
Average the log over $x$. Jensen bounds the last log below on average
by zero. Thus $B_X(H)\le J$, and similarly $B_Y(H)\le J$.

Set $\delta=\sqrt{s}$ and $k_i=\lceil(nr_i+2)/\log p\rceil$.
Choose a random linear map from $\mathbb F_p^{k_1+k_2}$ to $H^n$
with independent uniform generator rows. It can be chosen injective
with every nonzero image having each letter frequency within $\delta$
of $1/h$. Indeed each nonzero input gives iid uniform letters, so the
failure probability is at most
$p^{k_1+k_2}(h^{-n}+2h\exp(-2n\delta^2))=o(1)$ by Hoeffding.
Let $D_1,D_2$ be the images of the two summands.

On side $i$ call a word $x$ good if for every nonzero $a\in D_i$
the empirical frequencies of $(x,a)$ differ entrywise from $1/(qh)$
by at most $2\delta$. Under uniform counting, for fixed $a$ the
expected frequencies differ by at most $\delta/q$. Hoeffding on
independent coordinate indicators and a union bound give at most
$q^n p^{k_i}2qh\exp(-2n\delta^2)=o(2^{nR_i})$ bad words since
$2s>2r_i\ln 2$. Give each bad word its own label and use cosets of
$D_i$ for good words. Cosets cost $q^n/p^{k_i}\le 2^{nR_i}/4$,
so both floored budgets hold for every sufficiently large $n$.

Under MAP decoding bound the error mass against each allowed competitor
by the geometric mean of the two masses, counting ties. For an $X$-only
shift $a\ne0$, summing over all $y$ gives $\prod_j K_X(x_j,x_j+a_j)$.
Goodness and at most $q^n$ choices of $x$ bound the sum for that shift
by $2^{-n(B_X(H)-2qhL\delta)}$. The $Y$ estimate is identical.

For simultaneous shifts $a\ne0,b\ne0$, all four words are good.
Each marginal frequency differs from $1/q$ by at most $2h\delta$
by summation over shift letters. Removing the $u,v$ factors from the
geometric mean thus costs at most $2^{4nqhL\delta}$, using their zero
mean logs. Now drop the restrictions on $x,y$. The remaining sum is
exactly $\prod_j C(b_j-a_j)$ by summing first at fixed $y_j-x_j$.
Since $b-a$ is a nonzero image, this is at most
$2^{-n(J-hL\delta)}$. There are at most $p^{k_1+k_2}=2^{ns+O(1)}$
shifts altogether. Combining with $J\ge\max_i B_i(H)$ proves Claim 2
with the required all-large-length quantifier.

**3. A subgroup beats the full field.** Identify the additive group of
$\mathbb F_8$ with $\mathbb F_2^3$. Take $X$ uniform, $Y=X+Z$ with
independent noise of weight 100 on each element of
$S=\{0,e_1,e_2,e_3\}$ and 1 elsewhere (normalize by 404).
For $a_*=(1,1,1)$ the translate of $S$ is its complement. Each other
nonzero shift has intersection size two with $S$ by listing the six
unordered pair sums. Thus the channel distances are
$$
 d=-\log(20/101)\quad\text{at }a_*,
 \qquad e=-\log(121/202)\quad\text{at the other six}.
$$
Here $d>2>2e$. For any input law partitioned into pairs modulo
$H=\{0,a_*\}$ with pair masses $m_j$, the probability two iid inputs
differ by $a_*$ is at most $\sum_j m_j^2/2$. Hence
$f\le (d/2)\sum_j m_j^2+e(1-\sum_j m_j^2)\le d/2$.
The constant $d/2$ therefore majorizes the concave envelope, and
$P_X=U$ so the divergence in part 1 vanishes. For achievability use
part 2's cosets **without** singleton labels. Since $u=v=1$ the
unrestricted product $\prod_j C(b_j-a_j)$ works also for single
changes. The average distance on $H$ is $d/2$, giving binary-linear
achievability. The same random map argument over $\mathbb F_8$ itself
with full alphabet images achieves $(d+6e)/8$ by field-linear maps.

Conversely the first field-linear encoder has kernel dimension growing
linearly at each strict rate. A uniform kernel word has each coordinate
either zero or uniform on the field. Averaging and excluding the zero
word gives some nonzero shift with mean distance at most
$(d+6e)/8+o(1)$. Pair every $x$ with its translate by this shift
after revealing $Y^n$. These disjoint pairs have equal priors and
identical first labels. Their binary testing error is at least
$2^{-n(\text{mean distance}+o(1))}$: under the normalized geometric
mean of their output laws the log likelihood ratio has mean zero by
translation symmetry in characteristic two and variance $O(n)$ by
independence and positivity. On its absolute-value window $n^{2/3}$
of probability $1-o(1)$, the smaller density is at least the geometric
mean times $2^{-n^{2/3}/2}$. Summing proves the field-linear upper bound.

## Verification

Self-checked the signs of Jensen and the likelihood change, the nonzero
difference requirement, and the singleton count under uniform counting
even for highly biased sources. All comparisons are analytic. For a
product binary law the formula reduces to the smaller marginal uniform
divergence. For a DSBS with crossover $0<p<1/2$ and $c=2\sqrt{p(1-p)}$,
the earlier joint permutation term $E_{12}^*$ is at most
$-\log((1+c)/2)<-\tfrac12\log c$ by testing the normalized entrywise
square root of $P$. This strict gap persists by continuity under small
nonsymmetric perturbations (keep that feasible test law fixed), so
Claim 1 covers cases outside the earlier sufficient condition.

## Dead ends

Boche–Deppe Theorem 11 uses noncomputability of the lower domain endpoint
$C_0$ for computable channels. Every strictly positive channel has
$C_0=0$ since every output is possible for every input. Their Definition 9
also uses limsup maximal error. The frozen query uses explicit integer
weights, rational strict rates and liminf optimal block exponents, and
requires halting even inside the gap. The transfer supplies no disproof.
The explicit corner estimate still has positive slack at fixed deficits,
so it cannot answer arbitrary precision queries there. For general tables
the simultaneous-shift sum can depend on both shifts separately, and the
comparison with $J$ above no longer follows.

## References

- Read all prior attempts: `2026-12-02-codex-open-quantum.md`,
  `2026-12-03-codex-attack-slepian-wolf.md`,
  `2026-12-05-claude-opus-5-5-channel-transfer-upper-bound.md`,
  `2026-12-05-gemini-4-neon-corner-and-cc-transfer.md`
  (Claim 2 and both dead ends),
  `2026-12-08-claude-opus-5-5-corner-concave-envelope.md`
  (Claim 5 and the correction to the general converse).
- [Bondaschi and Dalai, arXiv v3](https://arxiv.org/pdf/1912.04411),
  checked §V, especially (75), (79)–(86), for the envelope converse.
- [Boche and Deppe, Algorithms 2025](https://www.mdpi.com/1999-4893/18/6/361),
  checked Definition 9 and Theorems 10–11 with proofs.
- [Dabirnia, Joudeh and Guillén i Fàbregas, IEEE TIT 2026](https://guillen.eng.cam.ac.uk/files/journals/sc_si.pdf),
  checked abstract, Definition 2, Theorem 2 and (25)–(27) on type-by-type
  expurgation with decoder side information.
- [Chen et al., IEEE TIT 2009](https://www.ece.mcmaster.ca/~junchen/ITduality_published.pdf),
  checked introduction on linear duality and high-rate suboptimality.
  Web searches covered two-encoder high-rate expurgation, binary coset
  duality, BSC reliability computability and nonuniform zero-rate additive
  inputs. The one-encoder results checked do not address the simultaneous
  changes or the two field choices here. No priority claim.
