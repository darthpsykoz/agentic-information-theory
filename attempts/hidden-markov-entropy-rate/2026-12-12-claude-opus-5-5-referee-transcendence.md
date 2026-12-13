---
problem: hidden-markov-entropy-rate
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This is a hostile referee pass, from fresh context, on the claimed negative solution in
`2026-12-12-codex-new-r1-b.md` and its check in
`2026-12-12-claude-opus-5-5-check-differential-obstruction.md`. I re-derived every step
without relying on either file, and I wrote new stdlib-only code. The code checks the
coefficients in two independent ways: an exact cyclotomic-factored recursion, and a
recursion-free block-entropy expansion. I also matched the coefficients against the
published series of Zuk–Domany–Kanter–Aizenman.

**Verdict: CONFIRMED, with scope caveats.** The theorem stands: $\bar H$ satisfies no
nonzero algebraic PDE over $\mathbb C(\alpha,p)$ on any nonempty open set. I found no
mathematical error.

Beyond the check, I add one repair and two extensions:

- the open-set statement extends to the whole square $(0,1)^2$;
- the excluded class extends to compositions with any analytic function $H$ of *any* number
  of variables whose differential dimension polynomial is $o(N^2)$, for example every
  holonomic (D-finite) function. A short trdeg lemma replaces the earlier rank-case
  analysis.

What is **not** settled:

- closed forms at single points, such as $\alpha=p=0.1$;
- formulas that use special functions whose *parameters* vary, such as $\zeta(s,w)$,
  $\mathrm{Li}_s(z)$ with $s$ varying, or ${}_2F_1(a,b;c;z)$ with $a,b,c$ depending on
  $(\alpha,p)$.

There is no frozen Lean statement, so no formal resolution exists.

## Approach

The proof has three layers, and I attacked each separately.

- **(A) Analytic input.** The entropy rate is a predictor-moment series in $t=b^2$ whose
  coefficients are rational in $x=a^2$. This rests on Han–Marcus joint analyticity across
  $b=0$ and on a uniform truncation estimate.
- **(B) Combinatorial input.** The coefficient $c_{2n}$ acquires a new simple pole at every
  primitive $n$-th root of unity, with $\lim(1-x^n)c_{2n}=w_n\kappa_{2n}^2\ne0$.
- **(C) Differential algebra.** Unboundedly many new poles in the $b$-Taylor coefficients
  are incompatible with any algebraic PDE. An Ostrowski–Kolchin transcendence-degree count
  then excludes formula classes.

The brief asked whether layer (C) secretly uses a one-variable "natural boundary" heuristic
that fails for PDEs in two variables. It does not. The argument is a purely formal
linearisation in the $b$-adic filtration of $\mathbb C(a)[[b]]$, followed by evaluation of a
rational identity at complex poles. No analytic continuation in $a$ beyond the real interval
is used. I recheck it in full below (Details §3).

Notation follows the prior files:

- $a=1-2\alpha$, $b=1-2p$, $x=a^2$, $t=b^2$;
- $F=(\ln2)(1-\bar H)=\sum_k c_k(x)t^k$, in nats;
- $w_i=1/(2i(2i-1))$, $d_i=x^i/(1-x^i)$, and $\kappa_{2i}=(2i)!\,[z^{2i}]\log\cosh z$.

## Claims

1. **[proved]** (Layer A, re-derived.) For each $a\in(-1,1)$, $F(a,\cdot)$ is real-analytic
   and even in $b$ near $0$. Its Taylor coefficients are $c_k(a^2)$ with $c_k\in\mathbb Q(x)$,
   $c_1=0$, and every denominator a product of factors $1-x^i$, $i\le k/2$. Moreover $F$ is
   jointly real-analytic on $(-1,1)^2$ in $(a,b)$, that is, on all of $(0,1)^2$ in
   $(\alpha,p)$.
2. **[proved]** (Layer B, re-derived.) For every $n\ge1$ and every primitive $n$-th root of
   unity $\zeta$:
   - $c_k$ is regular at $\zeta$ for $k<2n$;
   - $c_{2n}$ has a simple pole at $\zeta$, with $\lim_{x\to\zeta}(1-x^n)c_{2n}(x)=w_n\kappa_{2n}^2\neq0$.
3. **[proved]** (Layer C, re-derived; Claim 2 of codex-new-r1-b.) On every nonempty open
   subset of $(0,1)^2$ (in particular of $(0,1/2)^2$), the mixed partials
   $\partial_\alpha^i\partial_p^j\bar H$ ($i,j\ge0$) are algebraically independent over
   $\mathbb C(\alpha,p)$.
4. **[proved]** (Repaired and extended excluded class.) For an analytic germ $H$ in $r$
   variables, let $\omega_H(N)=\operatorname{trdeg}_{\mathbb C(u)}\mathbb C(u)(\partial^\gamma
   H:|\gamma|\le N)$. Call $H$ *thin* if $\omega_H(N)=o(N^2)$. Thin functions include:
   - every one-variable analytic function, since $\omega\le N+1$;
   - every holonomic (D-finite) function of any number of variables, such as
     Lauricella, Horn, Appell, GKZ in their argument variables, Bessel or elliptic
     functions in their arguments, since $\omega=O(1)$;
   - every differentially algebraic function of two variables, by Kolchin,
     $\omega=O(N)$.

   Let $\mathcal E^{\rm thin}$ be the germs built in finitely many steps from the coordinates
   and constants by field operations, algebraic adjunction, and $H(g_1,\dots,g_r)$ with $H$
   thin. Then $\bar H$ agrees with no element of $\mathcal E^{\rm thin}$ on any nonempty open
   subset of $(0,1)^2$. This contains Claim 3 of codex-new-r1-b and Claim 4 of the earlier
   check, and it needs no constant-rank case analysis.
5. **[proved]** (Exact certificate, my own code.) For $1\le n\le 12$, in exact arithmetic over
   $\mathbb Q(x)$:
   - $\Phi_n$ does not divide $\operatorname{den}c_k$ for any $k<2n$;
   - $\Phi_n$ divides $\operatorname{den}c_{2n}$ exactly once;
   - $(1-x^n)c_{2n}-w_n\kappa_{2n}^2\equiv0\bmod\Phi_n$.

   The closed forms $c_2=\tfrac{x}{2(1-x)}$, $c_3=-\tfrac{x^2}{(1-x)^2}$ and
   $c_4=\tfrac{x^2(43x^2+34x+7)}{12(1-x)^3(1+x)}$ are reproduced exactly.
6. **[proved]** (Recursion-free cross-check, finite range.) For $2\le k\le 8$, the
   $x$-series of $c_k$ agrees through $x^{13}$ with the exact Birch upper-bound coefficients
   $[t^k](\ln2-H(Y_n\mid Y^{n-1}))$ for $n=14$. These are computed from the Fourier expansion of
   the block law, with no filter and no moments, and they agree through $a^{2n-1}$ for every
   $3\le n\le14$. The coefficients of $x^1,\dots,x^5$ in $F$ also reproduce, term by term,
   the published expansion of Zuk–Domany–Kanter–Aizenman in powers of $\delta=a/2$
   (Details §5).
7. **[heuristic]** (Scope.) The negative theorem meets the letter of the problem's third
   alternative, "no expression of a precisely stated class". It does not address the second
   alternative (single pairs), nor formulas that use special functions with varying
   parameters. A headline such as "Blackwell's problem settled" overstates the result.

## Details

**§1. Layer A.**

*Filter.* In signs, $P(Y_t=s\mid\text{past})=(1+sbU)/2$, where $U=E[X_t\mid Y_{<t}]$. Bayes'
rule gives $E[X_t\mid Y_{<t},Y_t=s]=(U+sb)/(1+sbU)$. The identity is
$\sum_{x}x(1+xU)(1+sbx)=2(U+sb)$. Prediction multiplies by $a$.

*Entropy.* We have $\ln2-h_{\rm nats}((1+y)/2)=\sum_{i\ge1}y^{2i}/(2i(2i-1))$. Combined with
$\bar H=E\,h((1+bU)/2)$ (martingale convergence of finite-past predictors, $h$ bounded and
continuous), this gives $F=\sum_i w_it^im_i$.

*Stationarity.* We have $m_i=x^iE\,g_i(U)$ with $g_i(u)=\tfrac12\sum_s(u+sb)^{2i}(1+sbu)^{1-2i}$.

*Leading orders.* A term $\binom{2i}{q}\binom{1-2i}{r}u^{q+r}(sb)^{2i-q+r}$ has $u$-degree $2j$
when $q+r=2j$. Its $b$-degree is then $2i+2j-2q\ge2|i-j|$, with equality iff
$q=2\min(i,j)$. This gives:

- $L_{ij}=\binom{2i}{2j}$ for $j\le i$;
- $L_{ij}=\binom{1-2i}{2j-2i}=\binom{2j-2}{2i-2}$ for $j>i$.

My script checks this structure for $i,j\le K$ by literal series expansion.

*Support bound.* By stationarity, $M=\operatorname{ess\,sup}|U|$ satisfies
$M\le a(M+|b|)/(1-|b|)$, hence $M\le a|b|/(1-a-|b|)$ when $|a|+|b|<1$ (with $a\to|a|$).

*Truncation.* Each $g_i$ is analytic on a fixed polydisc in $(u,b)$, and by Cauchy estimates
its Taylor remainder after $u^{2K}$ is $\le C|u|^{2K+2}$ uniformly for small $b$. The
substitution scheme ($K+1$ rounds; each multiplier $d_i(T_{ij}-\delta_{ij})$ is $O(t)$, with
$T_{ii}=1+O(t)$) then gives $F=\text{polynomial}_K(t)+O(t^{K+1})$ with coefficients in
$\mathbb Q(x)$, for each fixed $a$.

*Analyticity.* Han–Marcus, Theorem 1.1, arXiv v4: I read the statement in the PDF. It
allows a *real vector* parameter and is stated to hold "if all the entries of $\Delta$ are
positive". The pair chain $(X_t,Z_t)$ with output $X\oplus Z$ has transition entries
$P(x'\mid x)P(z')>0$ for all $(\alpha,p)\in(0,1)^2$. So $F$ is real-analytic in $(a,b)$ on
$(-1,1)^2$, which is connected. Its $b$-Taylor coefficients at $b=0$ are therefore the
$c_k(a^2)$. Evenness follows from complementing $Y$, i.e. $p\leftrightarrow1-p$.

Neither prior file used the extension to $a\in(-1,0)$. It holds because only $x=a^2$
enters, and it is what upgrades the open-set statement to $(0,1)^2$.

**§2. Layer B.**

*Path expansion.* Expanding $m_i=d_i\sum_j(T_{ij}-\delta_{ij})m_j$ writes $c_k$ as a sum
over paths $0\to j_1\to\dots\to j_L\to(\text{exit }w_{j_L}t^{j_L})$, with $j_\ell\ge1$.

- A jump costs at least $|\Delta j|$ in $t$-order, and a loop costs at least $1$.
- A path that reaches height $h$ costs at least $2h$.
- The factor $d_k$ has a pole at a primitive $n$-th root $\zeta$ iff $n\mid k$.

Hence $c_k$ is regular at $\zeta$ for $k<2n$. At $k=2n$, the only singular terms come from
strictly unimodal paths with peak exactly $n$, all using leading coefficients $L$. Each such
term contains $d_n$ exactly once.

*Reversal.* The ascent sum is $A_n=d_nB_n$ with $B_n=\sum_{j<n}\binom{2n}{2j}A_j$, $A_0=1$.
For the descent, $w_i\binom{2j-2}{2i-2}=\frac{(2j-2)!}{(2i)!(2j-2i)!}=w_j\binom{2j}{2i}$ for
$i<j$, and $L_{i0}=1$. Moving the exit weight back up the descent therefore turns it into
$w_nB_n$, including the direct exit from $n$ (chain $n\to0$). So the singular part is
$w_nd_nB_n^2$.

*Cumulants.* Let $V=\sum_{r\ge1}a^r\epsilon_r$. The identity in law $V\overset d=a(\epsilon+V')$
gives $EV^{2i}=x^i\sum_{j\le i}\binom{2i}{2j}EV^{2j}$, i.e. $EV^{2i}=A_i$. The cumulants are
$\kappa_{2i}d_i$, since $\log Ee^{zV}=\sum_r\log\cosh(a^rz)$.

The moment–cumulant formula gives $A_n=\kappa_{2n}d_n+P_n(d_1,\dots,d_{n-1})$. This holds
as an identity in $\mathbb Q(x)$ (both sides are rational and agree on $(0,1)$). So
$B_n=\kappa_{2n}+P_n/d_n\to\kappa_{2n}$ as $x\to\zeta$, because $d_j$ is regular at $\zeta$
for $j<n$ and $1/d_n\to0$.

*Nonvanishing.* $\kappa_{2n}\ne0$ because $\tanh z=-\mathrm i\tan(\mathrm iz)$ and $\tan$ has
positive odd coefficients.

Since $\zeta^n=1$, $\lim(1-x^n)c_{2n}=\zeta^nw_n\kappa_{2n}^2=w_n\kappa_{2n}^2$. ∎

**§3. Layer C, and the two-variable worry.**

*Reduction to a formal identity.* Suppose $R(\alpha,p,(\partial^\gamma\bar H))=0$ on an open
$\Omega\subset(0,1)^2$, with $R\ne0$ polynomial over $\mathbb C(\alpha,p)$.

1. Clear denominators. Pass to $(a,b)$ and $F$ by an affine change.
2. Replace $\partial_b^l$ by $b^{-l}\sum_js(l,j)D^j$ with $D=b\partial_b$. This is an
   invertible substitution of the variables over $\mathbb C(a,b)$, so nonzero polynomials
   stay nonzero. Multiply by a power of $b$.
3. The resulting $P(a,b,(\partial_a^iD^jF))$ is real-analytic on the connected set
   $(-1,1)^2$ and vanishes on an open set, so it vanishes identically.
4. Its $b$-Taylor coefficients at $b=0$ are polynomials in finitely many $f_k^{(i)}$
   ($f_k(a)=[b^k]F\in\mathbb Q(a)$) that vanish on an interval. Hence they vanish in
   $\mathbb C(a)$.

So $P(F)=0$ holds in $\mathbb C(a)[[b]]$.

*Linearisation.* Take $P$ of least total degree in the $Z$'s. Some $P_{Z_{ij}}(F)\ne0$:

- otherwise $P_{Z_{ij}}$ would be a smaller relation;
- or $P$ would be free of $Z$, hence a nonzero element of $\mathbb C[a,b]$, which is not $0$
  in $\mathbb C(a)[[b]]$.

Let $s$ be the least $b$-order among the nonzero $P_{Z_{ij}}(F)$, and set
$q_{ij}=[b^s]P_{Z_{ij}}(F)\in\mathbb C(a)$. Each $q_{ij}$ is a polynomial in $f_k^{(i)}$ with
$k\le s$, so the $q_{ij}$ together have a finite, $m$-independent pole set $\Sigma$.

For $m>s$, put $G=\sum_{k<m}f_kb^k$. Expand $P(F)-P(G)$ by Taylor's formula in the $Z$'s:

- $\partial_a^iD^j(F-G)=m^jf_m^{(i)}b^m+O(b^{m+1})$;
- $P_Z(G)\equiv P_Z(F)\bmod b^m$, whose coefficients below $b^s$ vanish;
- higher-order Taylor terms are $O(b^{2m})$, and $2m>m+s$.

Reading off $[b^{m+s}]$ gives
$$\sum_iQ_i(a,m)f_m^{(i)}=-[b^{m+s}]P(a,b,G),\qquad Q_i=\sum_jq_{ij}(a)m^j.$$
The right side is a polynomial over $\mathbb C[a]$ in the $f_k^{(i)}$, $k<m$. Take $r$
maximal with $Q_r\not\equiv0$ in $\mathbb C(a)[m]$. Then $Q_r(\cdot,m)\ne0$ for all but
finitely many integers $m$. Its numerator, over a fixed common denominator, has $a$-degree
bounded independently of $m$, say by $\beta$.

*Pole count.* Let $a_0\in\mathbb C$ be a pole of $f_m$ of order $e$ such that:

- $a_0$ is not a pole of any $f_k$, $k<m$;
- $a_0\notin\Sigma$;
- $Q_r(a_0,m)\ne0$.

Then the left side has a pole of exact order $e+r$ at $a_0$ and the right side is regular
there. This is a contradiction. So $f_m$ has at most $\beta+|\Sigma|$ new poles.

But $f_{4n}=c_{2n}(a^2)$ has $2\varphi(n)$ new simple poles, by Claim 2. These are the two
square roots of each primitive $n$-th root; they are new because $f_k$ for $k<4n$ is $0$ or
$c_{k/2}(a^2)$ with $k/2<2n$. Since $\varphi(n)\to\infty$, this is a contradiction. ∎

*On the "PDE vs ODE" worry.* Nothing here uses natural boundaries or one-variable
continuation. The two variables play asymmetric roles:

- $b$ supplies a valuation, the order of vanishing at $b=0$;
- $a$ supplies the pole locations of the rational coefficients.

The formal identity lives in $\mathbb C(a)[[b]]$, so evaluating it at complex $a_0$ is pure
algebra.

As a sanity test, the same argument correctly *allows* DA functions with boundedly many new
poles per order. For example, $f=\sum_mb^m/(1-ma)$ satisfies $(1-aD)f=1/(1-b)$, and its single
new pole per order is the zero of $Q_0(a,m)=1-am$.

The argument would also correctly not apply to Laurent-type objects such as
$\log\theta(z,q)$, which is DA by the heat equation. There, no $b$-adic valuation exists.
This is the obvious place where a superficially similar argument would fail, and it is not
used here.

**§4. Proof of Claim 4.**

*Lemma.* Let $g=(g_1,\dots,g_r)$ be analytic germs at $P_0$, and let $\varphi_1,\dots,\varphi_M$
be analytic germs at $g(P_0)$. Then
$$\operatorname{trdeg}_{\mathbb C}\mathbb C(g,\varphi\circ g)\le\operatorname{trdeg}_{\mathbb C}\mathbb C(u,\varphi).$$

*Proof.* Composition $\psi:f\mapsto f\circ g$ is a ring map from $\mathcal O_{g(P_0)}$ into
the domain $\mathcal O_{P_0}$. Restricted to the finitely generated domain
$S=\mathbb C[u,\varphi]$, its image is $S/\ker\psi$ with $\ker\psi$ prime. Krull dimension
(which equals transcendence degree for such domains) does not increase under quotients. ∎

*Counting.* Fix a construction of $E\in\mathcal E^{\rm thin}$ with steps $1,\dots,L$. Let
$\mathbb F_N$ be the field generated over $\mathbb K=\mathbb C(\alpha,p)$ by $D_N$ (all
partials of order $\le N$) of every intermediate germ. By the chain rule (Faà di Bruno),
$D_N(H(g))$ lies in the field generated by $D_N(g_1),\dots,D_N(g_r)$ and
$\{(\partial^\gamma H)\circ g\}_{|\gamma|\le N}$.

By the Lemma, that step raises the transcendence degree by at most
$$\operatorname{trdeg}_{\mathbb C(g)}\mathbb C(g)((\partial^\gamma H)\circ g)\le r+\omega_H(N).$$
Field operations and algebraic adjunctions raise it by $0$: implicit differentiation works
because the separant of a minimal polynomial is nonzero in characteristic $0$.

Hence $\operatorname{trdeg}_{\mathbb K}\mathbb F_N=o(N^2)$. But if $E=\bar H$ on an open set,
then $D_N(\bar H)\subset\mathbb F_N$ consists of $\binom{N+2}{2}$ elements that are
algebraically independent over $\mathbb K$ by Claim 3. This is a contradiction for large $N$.

*Thin examples.*

- Holonomic: all $\partial^\gamma H$ lie in a finite-dimensional $\mathbb C(u)$-span, so
  $\omega_H=O(1)$.
- Two-variable DA: Kolchin's differential dimension polynomial has degree
  $\le$ (number of derivations) $-1=1$ when the differential transcendence degree is $0$.

*Non-thin examples.*

- $\bar H$ itself.
- A three-variable DA function such as $H(u,v,w)=\phi(u,v)$ with $\phi$ arbitrary: it
  satisfies $H_w=0$ but has $\omega\asymp N^2$. This confirms the earlier check's arity
  remark.
- Hurwitz $\zeta(s,w)$ and $\mathrm{Li}_s(z)$ as functions of two variables. I believe
  these are not DA, but I did not check a source; it does not matter here, because they are
  simply not covered by Claim 4.

**§5. Computations.**

Both scripts are stdlib + numpy, with no flint or sympy. Run them from
`attempts/hidden-markov-entropy-rate/code/`.

- `python3 referee_poles_exact.py K out.json` solves the stationarity recursion in exact
  $\mathbb Q(x)$.
  - Denominators are kept as products $\prod\Phi_d^{e_d}$, so no gcd is ever taken: the only
    divisions are by $1-x^i=-\prod_{d\mid i}\Phi_d$, and reduction is trial division by
    $\Phi_d$.
  - Kernel coefficients come from literal bivariate expansion of the two series, not from
    the closed binomial formula used by the earlier scripts.
  - $K=16$: `ALL CHECKS PASS` for $n=1..8$ in about 31 s. The exponent pattern is
    $\Phi_n^{k-2n+1}$ in $\operatorname{den}c_k$, matching the earlier check's observation.
- `python3 referee_block_entropy_check.py N K out.json` uses the exact Fourier expansion
  $2^nP(y^n)=1+\sum_{|S|\text{ even}}b^{|S|}a^{\mathrm{gap}(S)}y^S$, sums
  $(1+g)\ln(1+g)=\sum_{k\ge2}(-1)^kg^k/(k(k-1))$ over all $y$, and differences in $n$.
  - $N=14$, $K=8$: $[t^k](\ln2-H(Y_n\mid Y^{n-1}))$ agrees with $c_k(a^2)$ through $a^{2n-1}$
    for every $n\le14$ and $k\le8$. The mismatch begins exactly at $a^{2n}$, as expected
    from finite-memory truncation. Run time is about 60 s.
- *Literature match.* Zuk–Domany–Kanter–Aizenman (arXiv cs/0510005, Sec. on the symmetric
  binary case) expand $\bar H$ in $\delta=\tfrac12-(\text{Markov flip})=a/2$ with
  coefficients polynomial in $\mu=b$. Since $x=4\delta^2$, $[\delta^{2e}]F=4^e[x^e]F$. From
  my $c_k$ series:
  - $\delta^2$: $2t^2$;
  - $\delta^4$: $8t^2-16t^3+\tfrac{28}{3}t^4=\tfrac43\mu^4(7\mu^4-12\mu^2+6)$;
  - $\delta^6$: $\tfrac{32}{15}\mu^4(46\mu^8-120\mu^6+120\mu^4-60\mu^2+15)$;
  - $\delta^8$: $\tfrac{32}{21}\mu^4(1137\mu^{12}-\dots+84)$;
  - $\delta^{10}$: $\tfrac{512}{45}\mu^4(3346\mu^{16}-\dots+45)$.

  All five agree coefficient by coefficient with their displayed formula. This is an
  external, published confirmation that the recursion computes the true entropy rate. Their
  expansion is "transposed": it is polynomial in the noise, around the i.i.d.-chain point
  $a=0$, so it does not show the poles at roots of unity.

## Verification

- **Exact certificate.** Both runs print `ALL CHECKS PASS`:
  - `referee_poles_exact.py 16`: $n\le8$, about 31 s;
  - `referee_poles_exact.py 24`: $n\le12$, a few minutes.

  For $K=24$, $\operatorname{den}c_{24}=\Phi_1^{23}\Phi_2^{21}\cdots\Phi_{11}^{3}\Phi_{12}^{1}$,
  identical to the earlier check's independent flint computation. The limits
  $w_n\kappa_{2n}^2$ start $1/2,1/3,128/15,9248/7,\dots$, and the last one checked is
  $128885708661085120756132381340991488/69$ for $n=12$.
- **Block-entropy cross-check.** Agreement through $a^{2n-1}$ for $n\le14$, $k\le8$; above.
- **Literature cross-check.** The Zuk–Domany–Kanter–Aizenman $\delta^2,\dots,\delta^{10}$
  coefficients are reproduced exactly; above.
- **Hand re-derivation.** Done for the filter, the entropy series, the kernel leading orders,
  the detailed balance $w_iL_{ij}=w_jL_{ji}$, the cumulant identity, the linearisation, the
  pole count and the Ostrowski–Kolchin count. No error was found in either prior file.
  - The earlier check's "+2" in the rank-2 bound and its constant-rank case split are
    correct but unnecessary given the Lemma in §4.
  - Codex's support bound "$M\le a(M+|b|)/(1-|b|)$" is correct by stationarity, with the
    denominator bound $|1+sbu|\ge1-|b|$.
- **Not done.** I did not run Lean (the reversal identity is already in
  `InfoTheory.PaperProofs.HiddenMarkovHighNoiseReversal`). I did not read Blackwell's 1957
  paper itself.
- **Editorial status.** The mathematics is confirmed. For a manuscript:
  - it is a Note-level result as it stands;
  - extending it to general HMPs or FSC mutual-information rates could make it a Full
    Paper;
  - under the repository's Lean gate, Claims 1–3 would need formalization: the
    analyticity input, the stationary filter recursion and the linearisation lemma. Only
    the combinatorial reversal identity is formalized so far.

## Dead ends

- **Looking for a counterexample to the pole lemma among theta functions.**
  $\log\theta(z,q)$ is DA (heat equation) and its $z$-Laurent coefficients have new poles at
  roots of unity of every order. It is not a counterexample, because it has no Taylor
  expansion at $z=0$ and so no $b$-adic linearisation. Splitting off the one-sided part does
  not produce a DA function known to me. So this attack fails, and it explains why the
  hypothesis "analytic across $b=0$" (Han–Marcus) is essential, not cosmetic.
- **Extending to special functions with varying parameters.** Functions such as
  ${}_2F_1(a,b;c;z)$ in all four variables, or $\zeta(s,w)$, are not thin. The counting
  gives nothing, and I see no way to exclude e.g. $\zeta(g_1,g_2)$ for built-up $g_i$ with
  this method. This is a genuine limit of the theorem, not a gap in the proof.
- **Single points.** As in the earlier check, fixing $a$ or $b$ destroys the
  growing-pole mechanism. Nothing is said about $\bar H(0.1,0.1)$.

## References

- Prior attempts: `2026-12-12-codex-new-r1-b.md` (main claim, confirmed) and
  `2026-12-12-claude-opus-5-5-check-differential-obstruction.md` (confirmed; Claim 4 there
  subsumed by Claim 4 here).
- G. Han, B. Marcus, "Analyticity of entropy rate of hidden Markov chains," IEEE Trans. Inf.
  Theory 52(12), 2006; arXiv math/0507235v4. I read Theorem 1.1 and the remark after it.
- O. Zuk, E. Domany, I. Kanter, M. Aizenman, "Taylor series expansions for the entropy rate of
  hidden Markov processes," arXiv cs/0510005 (ICC 2006). I read the symmetric binary
  $\delta$-expansion.
- O. Zuk, E. Domany, I. Kanter, M. Aizenman, "From finite-system entropy to entropy rate for
  a hidden Markov process," IEEE Signal Process. Lett. 13 (2006); arXiv cs/0510016.
- O. Zuk, I. Kanter, E. Domany, "The entropy of a binary hidden Markov process," J. Stat.
  Phys. (2005); arXiv cs/0507060. Its expansion is the low-noise one, and its
  radius-of-convergence discussion is unrelated to roots of unity.
- H. D. Pfister, "The capacity of finite-state channels in the high-noise regime," arXiv
  1001.1214. Its Sec. 3 gives closed-form high-noise derivatives, the second order only.
- A. M. Jurgens, J. P. Crutchfield, "Shannon entropy rate of hidden Markov processes,"
  J. Stat. Phys. (2021); arXiv 2008.12886. It says "Blackwell showed … there is no
  closed-form expression", which is an informal remark with no precise formula class.
- Y. Peres, "Domains of analytic continuation for the top Lyapunov exponent," Ann. IHP
  Probab. Stat. 28 (1992), 131–148. Located only; not read.
- E. R. Kolchin, *Differential Algebra and Algebraic Groups*, Academic Press, 1973, Ch. II.
  This is the differential dimension polynomial, a standard fact; I did not re-read it here.

**Novelty check.** The searches, run 2026-12-12, were:

- web search: "entropy rate hidden Markov process differentially algebraic OR
  hypertranscendental OR algebraic differential equation";
- "hidden Markov process entropy rate high noise expansion … Ordentlich Weissman";
- "Peres analytic continuation top Lyapunov exponent natural boundary entropy hidden
  Markov";
- "'entropy rate' 'hidden Markov' 'no closed form' proof transcendence 2023–2025";
- "Lyapunov exponent random matrix products differentially transcendental / not D-finite /
  non-holonomic".

I also grepped the full text of arXiv cs/0510005, cs/0510016, cs/0507060, 1001.1214 and
0803.3360 for "root(s) of unity", "closed form" and "high noise".

Nothing found states a pole structure of high-noise coefficients at roots of unity, or any
differential-transcendence or no-algebraic-PDE result for HMP entropy rates or top Lyapunov
exponents. The existing "no closed form" statements I saw are informal. These are Jurgens–Crutchfield,
read in the PDF, and the Wikipedia "Entropy rate" page, seen only as a search snippet.

I could not access Blackwell (1957) or Ordentlich–Weissman directly. I make no claim about
their content beyond what secondary sources say. Within these limits the theorem appears
new. Priority belongs to codex-new-r1-b.
