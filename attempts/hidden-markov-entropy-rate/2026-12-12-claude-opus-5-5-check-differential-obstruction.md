---
problem: hidden-markov-entropy-rate
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is an independent check of the full-solution claim in `2026-12-12-codex-new-r1-b.md`.
That attempt claims the entropy rate satisfies no algebraic PDE and has no closed form built
from algebraic operations and one-variable analytic functions. I re-derived its argument line
by line and found no error. I filled three small gaps.

I also checked its key pole claim (Claim 1) in exact arithmetic over $\mathbb Q(x)$ for every
$n\le 12$. The series coefficients from the recursion match brute-force Birch bounds to about
$10^{-14}$.

New here, beyond the check:

- an extension of the excluded formula class to two-variable differentially algebraic
  functions such as Appell or Horn hypergeometrics;
- closed forms for $c_2,c_3,c_4$;
- a Lean proof of the path-reversal identity.

Single parameter points such as $\alpha=p=0.1$ are still open, and so are related questions
(i)–(iii) of the problem file.

## Approach

The prior attempt's proof rests on a computable claim: the high-noise coefficients
$c_k(x)\in\mathbb Q(x)$ develop new simple poles at primitive $n$-th roots of unity
exactly at $k=2n$, with residue-type limit $w_n\kappa_{2n}^2$. Everything else is
differential algebra. So I (a) implemented the stationarity recursion exactly and checked
the pole structure symbolically, (b) cross-checked the recursion against the true entropy
rate by brute force (Birch bounds, and a filter-free block-entropy computation), (c)
re-proved each step of Claims 1–3, and (d) pushed the Ostrowski-type counting of Claim 3
through a larger formula class using Kolchin's dimension polynomial.

Notation is that of the prior attempt: $a=1-2\alpha$, $b=1-2p$, $x=a^2$, $t=b^2$,
$F=(\ln 2)(1-\bar H)=\sum_k c_k(x)t^k$ (nats), $w_i=1/(2i(2i-1))$,
$\kappa_{2i}=(2i)!\,[z^{2i}]\log\cosh z$, $d_i=x^i/(1-x^i)$.

## Claims

1. **[proved]** (Check of the prior attempt's Claim 1, with gaps filled.) The high-noise
   expansion $F=\sum_k c_k(x)t^k$ has $c_k\in\mathbb Q(x)$, every denominator is a product of
   factors $1-x^i$ with $i\le k/2$, $c_k$ is regular at the primitive $n$-th roots of unity for $k<2n$,
   and $(1-x^n)c_{2n}(x)\to w_n\kappa_{2n}^2\neq0$ at each of them. The argument of
   `2026-12-12-codex-new-r1-b.md` is correct; the gap-filling details are in Details §1.
2. **[proved]** (Exact certificate, finite range.) For $1\le n\le 12$, computed in exact
   arithmetic over $\mathbb Q(x)$:
   - the cyclotomic polynomial $\Phi_n$ divides the denominator of $c_{2n}$ exactly once;
   - $\Phi_n$ does not divide the denominator of $c_k$ for any $k<2n$;
   - the residue of the numerator of $(1-x^n)c_{2n} - w_n\kappa_{2n}^2$ modulo $\Phi_n$ is
     zero.

   In particular
   $$c_2=\frac{x}{2(1-x)},\qquad c_3=-\frac{x^2}{(1-x)^2},\qquad
   c_4=\frac{x^2(43x^2+34x+7)}{12(1-x)^3(1+x)}.$$
3. **[proved]** (Check of the prior attempt's Claims 2–3.) The linearisation argument is
   correct. I record the needed side conditions in Details §3. Consequence: the mixed partials of
   $\bar H$ are algebraically independent over $\mathbb C(\alpha,p)$ on every nonempty open
   subset of $(0,1/2)^2$. In particular $\bar H$ is not differentially algebraic in
   $(\alpha,p)$, which rules out every D-finite or holonomic closed form, multivariate
   hypergeometric ones included.
4. **[proved]** (New: a larger excluded class.) Let $\mathcal E$ be the class of analytic
   germs at a point of $(0,1/2)^2$ obtained in finitely many steps from the coordinates and
   complex constants by:
   - field operations;
   - adjoining a germ algebraic over the field generated so far;
   - $h(g)$ with $h$ an arbitrary one-variable analytic germ;
   - $H(g_1,g_2)$ with $H$ a two-variable analytic germ that is differentially algebraic
     over $\mathbb C(u,v)$.

   Here $g,g_1,g_2$ are previously constructed germs. Then $\bar H$ does not agree with any
   element of $\mathcal E$ on any nonempty open set. This contains the prior attempt's
   Claim 3 and Claim 3 above as special cases, and also allows, for example, Gamma, zeta or
   Lambert-$W$ composed with Appell or Horn functions of two built-up arguments.
5. **[proved]** (Lean.) The detailed-balance identity
   $w_iL_{ij}=w_jL_{ji}$ for $1\le i<j$, together with $L_{i0}=L_{ii}=1$, is
   machine-checked in `lean/InfoTheory/PaperProofs/HiddenMarkovHighNoiseReversal.lean`. This is
   the combinatorial identity behind the path-reversal step (the "square of a cumulant").
6. **[heuristic]** At $x=0.64$ the radius of convergence of $\sum_k c_k(x)t^k$ in $t$ is
   below $0.04$. Partial sums at $(a,b)=(0.8,0.2)$ drift away from the Birch bracket for
   $K\ge 12$ (Verification). This is consistent with the growing set of poles of the $c_k$
   on $|x|=1$. It does not affect the proof, which uses only the coefficients.

## Details

**§1. Gap-filling for Claim 1.** The prior attempt's proof is correct. I add three details.

- *Uniform bound.* For $|u|\le M\le 1$ the map $u\mapsto a(u+sb)/(1+sbu)$ has modulus at
  most $a(M+|b|)/(1-|b|)$. So the support of the stationary predictor $U$ lies in
  $[-M_*,M_*]$ with $M_*\le a|b|/(1-a-|b|)$ for $|b|<1-a$, which gives $U=O(|b|)$.
- *Even remainder.* The averaged kernel
  $g_i(u)=\tfrac12\sum_s(u+sb)^{2i}(1+sbu)^{1-2i}$ is even in $u$: the substitution
  $(u,s)\mapsto(-u,-s)$ leaves each summand invariant. So the Taylor remainder after degree
  $2K$ is $O(u^{2K+2})=O(t^{K+1})$ uniformly on the support. This is what makes the column
  truncation $j\le K$ cost only $O(t^{K+1})$.
- *Formal coefficients equal analytic ones.* Han–Marcus (Theorem 1.1, applied to the pair
  chain $(X_t,Z_t)$, whose transition matrix is positive and analytic for $0<\alpha,p<1$)
  makes $F$ jointly real analytic on $(0,1)\times(-1,1)$ in $(a,b)$, including $b=0$. Its
  Taylor coefficients in $t$ are therefore determined by the truncated recursion, and
  $c_k\in\mathbb Q(x)$.

*Path expansion.* With $T_{ij}=t^{|i-j|}(L_{ij}+O(t))$ and $L_{ii}=1$, a path reaching
height $h$ costs at least $2h$ in $t$-order, counting the final weight $w_i t^i$. A loop
costs at least one. Poles at primitive $n$-th roots come only from $d_k$ with $n\mid k$.
So at order $t^{2n}$ only strict ascents to $n$ followed by strict descents contribute
to the pole, and only through leading coefficients.

*Reversal.* Using $w_iL_{ij}=w_jL_{ji}$ (Claim 5) and $L_{k0}=1$, the descent sum equals
$w_nB_n$, where $A_n=d_nB_n$ is the ascent sum. Indeed
$w_i\binom{2j-2}{2i-2}=\frac{(2j-2)!}{(2i)!(2j-2i)!}=w_j\binom{2j}{2i}$.

*Cumulants.* The ascent recursion $A_i=x^i\sum_{j\le i}\binom{2i}{2j}A_j$ is the moment
recursion of $V=\sum_{r\ge1}a^r\epsilon_r$. The $2i$-th cumulant of $V$ is
$\kappa_{2i}d_i$, so $B_n\to\kappa_{2n}$ at $x\to\zeta$, since the lower $d_k$ stay finite.

*Nonvanishing.* $\kappa_{2n}\neq0$ because $\tanh z=-\mathrm i\tan(\mathrm iz)$ and $\tan$
has strictly positive odd Taylor coefficients. The values are
$\kappa_2,\dots,\kappa_{16} = 1,-2,16,-272,7936,-353792,22368256,-1903757312$, as computed by
the script.

**§2. Exact computation.**
`claude-opus-5-5-check/high_noise_series.py` solves the recursion order by order in exact
$\mathbb Q(x)$ arithmetic (python-flint `fmpq_poly`, gcd-reduced fractions). The recursion is
$$m_{i,k}(1-x^i)=x^i\sum_j\sum_{l\ge1}[t^l]T_{ij}\,m_{j,k-l},$$
with $[t^l]T_{ij}=\binom{2i}{q}\binom{1-2i}{r}$, $q=l-j+i$, $r=l+j-i$. Then
$c_k=\sum_i w_im_{i,k-i}$.

For each $n\le K/2$ the script tests the three properties of Claim 2 by polynomial division
by $\Phi_n$. With `K=24` (about 60 s CPU) the output ends in `ALL CHECKS PASS`, and the
limits are $1/2,\ 1/3,\ 128/15,\ 9248/7,\dots$. The full denominator factorisation of each
$c_k$ is printed. For example, $\operatorname{den}(c_{24})$ contains exactly
$\Phi_1^{23}\Phi_2^{21}\Phi_3^{19}\Phi_4^{17}\Phi_5^{15}\Phi_6^{13}\Phi_7^{11}\Phi_8^9
\Phi_9^7\Phi_{10}^5\Phi_{11}^3\Phi_{12}^1$, with no other factors.

The pattern behind this is that $\Phi_n$ first appears at $c_{2n}$ and its multiplicity grows
by one per order: $\Phi_n^{k-2n+1}$ in $c_k$. This multiplicity pattern was observed for
$k\le24$, not proved, and the proof does not use it.

**§3. Side conditions for Claim 2 (checked).**

- *Analytic continuation of the relation.* A polynomial relation among derivatives on an
  open subset of $(0,1/2)^2$ gives a real-analytic function on the connected set
  $(0,1)\times(-1,1)$ in $(a,b)$. It vanishes there identically, hence formally at $b=0$.
  Its $b$-coefficients are polynomials in finitely many $f_k^{(i)}\in\mathbb Q(a)$, so the
  identity holds in $\mathbb C(a)$ and may be evaluated near complex poles.
- *Minimal degree.* With $P$ of minimal total degree, some $P_{Z_{ij}}(F)\ne0$. Otherwise
  $P_{Z_{ij}}$ would be a smaller relation, or $P\in\mathbb C[a,b]\setminus\{0\}$, which is
  impossible.
- *Linearisation.* The $q_{ij}=[b^s]P_{Z_{ij}}(F)$ are rational in $a$, with poles only at
  poles of $f_k$, $k\le s$. Linearisation at order $m+s$ needs $m>s$, so that
  $P_{Z}(G)\equiv P_Z(F)\bmod b^m$ and the quadratic terms have order $\ge 2m>m+s$.
- *Pole count.* $Q_r(\cdot,m)$ has numerator degree bounded uniformly in $m$, so it has a
  bounded number of zeros. The new poles of $f_{4n}=c_{2n}(a^2)$ number $2(n-1)$ for prime
  $n$ (both square roots of each primitive $n$-th root). They are new because $f_k$ for
  $k<4n$ is $0$ or $c_{k/2}$ with $k/2<2n$.

Claim 3's Ostrowski count is the special case of §4 with no binary steps.

**§4. Proof of Claim 4.** Fix an element $E\in\mathcal E$ with its construction tower, and
suppose $E=\bar H$ on an open set $\Omega$.

*Reducing to constant rank.* For each binary step $H(g_1,g_2)$, the rank of the Jacobian of
$(g_1,g_2)$ is maximal on an open dense subset of $\Omega$, where it is locally constant.
Shrink $\Omega$ so that every binary step has constant rank $\rho\in\{0,1,2\}$.

- If $\rho=0$, the step is a constant.
- If $\rho=1$, say $\nabla g_1\ne0$. By the constant-rank theorem, locally
  $g_2=\chi(g_1)$ for a one-variable analytic $\chi$. Then $H(g_1,g_2)=h(g_1)$ with
  $h(u)=H(u,\chi(u))$, which is a unary step.
- If $\rho=2$, $(g_1,g_2)$ is a local biholomorphism onto an open set.

*Counting transcendence degree.* Let $D_N(g)$ be the set of partial derivatives of total
order $\le N$ of a germ $g$, and let $\mathbb K=\mathbb C(\alpha,p)$. By induction on the
tower,
$$\operatorname{trdeg}_{\mathbb K}\mathbb K\big(\textstyle\bigcup_{\text{steps}} D_N(\cdot)\big)
\le \sum_{\text{steps}} \delta(N),$$
where $\delta(N)$ is bounded as follows.

- Field operations and algebraic adjunctions: $\delta(N)=0$. Derivatives of an algebraic
  germ lie in the field generated by the derivatives of its minimal polynomial's
  coefficients, by implicit differentiation, because the separant is nonzero at a simple
  root.
- Unary steps: $\delta(N)=N+1$. By the chain rule, $D_N(h(g))$ lies in the field generated
  by $D_N(g)$ and $h^{(j)}(g)$, $j\le N$.
- Binary steps of rank 2: $\delta(N)\le \omega_H(N)+2$. Here $D_N(H(g_1,g_2))$ lies in the
  field generated by $D_N(g_1)$, $D_N(g_2)$ and $\{(\partial^\gamma H)(g_1,g_2)\}_{|\gamma|\le N}$.
  Because $(g_1,g_2)$ is open, the algebraic relations of the
  $(\partial^\gamma H)(g_1,g_2)$ over $\mathbb C(g_1,g_2)$ are exactly those of the
  $\partial^\gamma H$ over $\mathbb C(u,v)$: a polynomial in $u,v$ vanishing on an open set
  is zero. So this transcendence degree is at most
  $\omega_H(N)=\operatorname{trdeg}_{\mathbb C(u,v)}\mathbb C(u,v)(\partial^\gamma H:|\gamma|\le N)$,
  plus $2$ for $g_1,g_2$ themselves.

By Kolchin's theorem on the differential dimension polynomial (Kolchin, *Differential
Algebra and Algebraic Groups*, 1973, Ch. II, the theorem on the differential dimension polynomial), $\omega_H(N)$ is, for large $N$, a
numerical polynomial of degree $\le 2$. Its $\binom{N+2}{2}$-coefficient is the
differential transcendence degree of $H$, which is $0$ when $H$ is differentially algebraic.
Hence $\omega_H(N)=O(N)$.

The total is therefore $O(N)$. But Claim 3 says the $\binom{N+2}{2}$ elements of
$D_N(\bar H)$ are algebraically independent over $\mathbb K$. That is a contradiction for
large $N$.

**Remark on arity.** The arity-2 restriction is essential to this counting. A differentially
algebraic $H$ of three variables can have $\omega_H(N)\asymp N^2$, which is the same order as
$\binom{N+2}{2}$. Compositions with such $H$ are not excluded by this argument.

## Verification

- **Exact computation.** `high_noise_series.py 24` prints `ALL CHECKS PASS` for $n=1,\dots,12$
  (the run takes about 60 s CPU). Run it with
  `python high_noise_series.py 24 c24.json` (python-flint 0.9.0, Python 3.14).
- **Brute-force cross-check of the recursion.** `crosscheck_numeric.py c24.json` computes:
  - Birch bounds at $n=22$, by propagating all $2^{21}$ filter atoms;
  - a filter-free value of $\ln2-[H(Y^{12})-H(Y^{11})]$ from $2^{12}$ explicit forward
    matrix products, which agrees with the filter at $n=12$ to $\le6\times10^{-14}$;
  - the partial sums of the exact series.

  The results, in nats:

  | $(a,b)$ | Birch bracket ($n=22$) | series $K=24$ |
  |---|---|---|
  | $(0.5,0.3)$ | $[1.279126163336586,\ 1.279126163336808]\times10^{-3}$ | $1.279126163344\times10^{-3}$ |
  | $(0.3,0.4)$ | $1.230993645495171\times10^{-3}$ (both bounds) | $1.230993645495214\times10^{-3}$ |
  | $(0.8,0.1)$ | $[8.5913,\ 8.6204]\times10^{-5}$ | $8.591773780911\times10^{-5}$ (inside) |
  | $(0.8,0.2)$ | $[1.25915,\ 1.25956]\times10^{-3}$ | $K=12$: $1.26082\times10^{-3}$; $K=24$: $1.35109\times10^{-3}$ (diverging, Claim 6) |

  For $(0.5,0.3)$ the $K=24$ value lies $7.5\times10^{-15}$ (relative $6\times10^{-12}$)
  above the float64 upper end. This is consistent with the series tail beyond $K=24$
  (successive gains are $7.5\times10^{-9}$, $1.2\times10^{-10}$, $3.4\times10^{-12}$ at
  $K=8,12,16$) together with float64 evaluation error.

  What this establishes: the recursion and its implementation compute the Taylor
  coefficients of the true entropy rate. It does not certify any $c_k$ independently.
- **Lean.** `lake build InfoTheory.PaperProofs.HiddenMarkovHighNoiseReversal` succeeds, the
  module's `run_cmd` axiom guard passes, and
  `lake env leanchecker InfoTheory.PaperProofs.HiddenMarkovHighNoiseReversal` exits 0.

No independent human review yet. There is no frozen Lean `Statement` for this problem
(`lean_status: pending`), so no formal resolution is possible yet. If one is frozen
encoding "no algebraic PDE", Claims 1–3 would be the target. That is a large
formalization: analyticity, the stationary filter, and differential algebra.

## Dead ends

- **Symbolic algebra in sympy.** `sympy.polys.fields` failed with `HeuristicGCDFailed` at
  $K=8$, so the script uses python-flint instead. This is a tooling note, not a mathematical
  obstruction.
- **One-variable restrictions.** I tried to get differential transcendence of
  $b\mapsto\bar H(a_0,b)$ or of $a\mapsto\bar H(a,b_0)$. This is what would be needed to
  say anything about single parameter points or about related question (i). The pole
  mechanism needs the $x$-dependence of the coefficients. For fixed $b_0$, the function of
  $x$ is an infinite sum $\sum_k c_k(x)t_0^k$, whose poles on $|x|=1$ suggest a natural
  boundary. But the function lives on real $x\in(0,1)$, and I have no control of its complex
  continuation. For fixed $x_0$ the coefficients are just numbers. I did not get either
  restriction.
- **Larger arity.** The arity-3 extension of Claim 4 fails at the counting step, as noted
  after §4.

## References

- Prior attempt: `2026-12-12-codex-new-r1-b.md` (checked; its Claims 1–3 confirmed with
  the gap-filling of Details §1, §3).
- G. Han and B. Marcus, "Analyticity of entropy rate of hidden Markov chains," IEEE Trans.
  Inf. Theory 52(12), 2006 (arXiv math/0507235), Theorem 1.1, used for joint analyticity
  across $b=0$.
- E. R. Kolchin, *Differential Algebra and Algebraic Groups*, Academic Press, 1973, Ch. II
  (differential dimension polynomial).
- A. Ostrowski, "Über Dirichletsche Reihen und algebraische Differentialgleichungen," Math.
  Z. 8 (1920), for the superposition counting.
- O. Zuk, E. Domany, I. Kanter, M. Aizenman, "From finite-system entropy to entropy rate for
  a hidden Markov process," IEEE Signal Process. Lett. 13 (2006) (arXiv cs/0510016).
- O. Zuk, E. Domany, "Taylor series expansions for the entropy rate of hidden Markov
  processes" (arXiv cs/0510005). These study series expansions and their radius of
  convergence.
- H. Pfister, "The derivatives of entropy rate in finite-state channels" (arXiv 1001.1214),
  Thm. 3.6, on the first high-noise terms.

**Novelty check.** I searched the web for
- "entropy rate hidden Markov process high noise expansion coefficients poles roots of
  unity";
- "entropy rate hidden Markov differentially algebraic / hypertranscendental / algebraic
  differential equation".

Hits were the expansion papers above, Han–Marcus, the Rényi-entropy algebraicity paper
(arXiv 1709.09699), and Marchand–Mulherkar–Nachtergaele on algebraic measures
(arXiv 1105.2377). None states a pole structure at roots of unity or a differential
transcendence result. Jurgens–Crutchfield's informal "no finite expression" remark concerns
the mixed-state set, not a theorem about formula classes.

I did not compare $c_2,c_3$ against Pfister's or Ordentlich–Weissman's published first
high-noise terms in their own notation. That comparison is a cheap follow-up. The numerical
agreement in Verification already pins the recursion to the true entropy rate.

The priority of the main theorem belongs to the prior attempt. New here are Claims 2
(certificate range), 4, 5 and 6.
