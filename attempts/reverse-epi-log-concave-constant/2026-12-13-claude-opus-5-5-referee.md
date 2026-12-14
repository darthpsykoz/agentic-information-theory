---
problem: reverse-epi-log-concave-constant
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is an independent, adversarial referee report on
[2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md). That file claims the sharp scalar
reverse EPI constant $C_1^*=2$ for independent log-concave densities on $\mathbb R$, with a
characterization of equality and a stability statement. I re-derived every step by hand. I re-ran
the target's certificate and wrote my own exact-arithmetic certificate, which uses a different
polynomial pipeline and a different region decomposition. I also tested every intermediate
inequality of the proof numerically on 20,000 random laws and 39 named pairs. **I found no
mathematical error.** The two problems I found are a misplaced justification and terse exposition;
neither affects validity. My verdict on the full-solution claim is **CONFIRMED (not
Lean-certified)**, subject to the usual caveat that this is one referee's hand check of a
compressed argument.

| Target claim | Verdict | Reason |
|---|---|---|
| 1. $G_X\le s_X(1-x^2/9)$, $0\le x\le 1-2/e$; equality in $G\le s$ iff one-sided exponential | **CONFIRMED** | Each step re-derived, including the rearrangement, the quantile identities, the two layer integrals, the case split and the equality argument. Every displayed intermediate inequality held on 20,000 random decreasing laws. The constant $1/9$ has large slack (the empirical minimum of $(1-G/s)/x^2$ is $\approx1.345$, at the uniform law). |
| 2. $e^{2h(X+Y)}\le 2(e^{2h(X)}+e^{2h(Y)})$, equality iff $(b+aE,\,c-aE')$ | **CONFIRMED** | Re-derived identity (2), bound (1), the large-ratio bound, the hazard and covariance bounds, the two-variable minimization, the monotonicity in $s$ and the reduction to $P\ge0$. Both certificates pass ($P$ has a positive-definite quadratic part at its only zero). No numerical violation was found, and every intermediate bound of the chain held on 39 pairs. |
| 3. Near-extremizers converge in $L^1$ to $(E-\log2,\ \log2-E')$ after normalization | **CONFIRMED** | The tightness, envelope, selection and entropy-continuity steps check. This is a routine compactness argument once Claim 2's equality case holds. |
| Exposition: "for the upper bound on $D$ use $\int2u\ell_-\le2A$" | minor misattribution | That inequality gives $D\le(2-q)A+J$. The bound $D\le1/2$ instead follows from $D=\int u(1-u)(-\ell')$ and $-\ell'\le1/(1-u)$. Both stated bounds are true. |

Paper-worthiness: Correctness 4/5 as a written proof (no gap found, but there is no Lean proof and
only one independent check). Novelty 4/5, Significance 4/5 (with a credible case for 3),
Exposition 2/5 in its current attempt-file form. Recommendation: a short **Full Paper**, or a
**Note** if a later referee scores significance at 3. It must first pass the repository's Lean
gate and be completely rewritten for exposition.

## Approach

1. Fixed the functional. $N(X)=e^{2h(X)}/(2\pi e)$ in nats. $X,Y$ are independent with (possibly
   different) log-concave densities on $\mathbb R$. The target proves
   $N(X+Y)\le 2(N(X)+N(Y))$, which is exactly the catalog quantity
   $C_1^*=\sup N(X+Y)/(N(X)+N(Y))$, and the lower bound $2$ is attained by
   $X\sim\mathrm{Exp}(1)$, $Y\sim-\mathrm{Exp}(1)$. Scope matches
   `problems/reverse-epi-log-concave-constant.md`. There is no paired frozen Lean statement: the
   catalog says `lean_status: pending`, and `lean/InfoTheory/Problems/` has no reverse-EPI module.
2. Re-derived each displayed identity and inequality independently (details below).
3. Wrote an independent exact certificate for the final scalar inequality. Numerically stress-tested
   Claim 1 (including all of its internal inequalities) and the main inequality (including every
   intermediate bound in the proof chain).
4. Searched the literature and read primary sources (see Novelty).

## Claims

1. **[proved]** (referee re-derivation) Every step of the target's proof of Claim 1 is correct as
   written. The one exception is the misattributed justification of $D\le 1/2$ noted in the
   Summary, and the correct justification is one line.
2. **[proved]** (referee re-derivation) Every step of the target's proof of Claim 2 is correct as
   written. The proof reduces to the scalar polynomial inequality $P(y,x)\ge0$ on
   $[0,5/4]\times[0,27/100]$.
3. **[proved]** (exact rational arithmetic, reproducible code) $P(y,x)>0$ on
   $[0,5/4]\times[0,27/100]\setminus\{(0,0)\}$ and $P(0,0)=0$. My certificate does not reuse the
   target's code: it builds the power coefficients by exact Vandermonde interpolation, covers the
   region with the triangle $y+x\le 27/100$ plus 13 adaptive boxes, and finds minimum Bernstein
   coefficients $\approx1.44\cdot10^{-3}$ (triangle, after dividing by $u^2$) and
   $\approx2.50\cdot10^{-3}$ (boxes). The quadratic part of $P$ at the origin is
   $\tfrac89y^2-\tfrac43xy+\tfrac89x^2$, which is positive definite.
4. **[sketch]** Claim 3 is correct. I checked the envelope constants ($E|Z|\le G_Z\le 9/4$, mass
   $\ge 1/2$ in $[-5,5]$, a point of density $\le 1/40$ in $[6,56]$, decay rate $\log2/61$) and the
   compactness/entropy-continuity steps, but did not write out every measure-theoretic detail.
5. **[heuristic]** (numerical, floating point) No violation of $e^{2h(X+Y)}\le2(e^{2h(X)}+e^{2h(Y)})$
   among 39 pairs. The pairs include opposite exponentials with unequal scales (exact
   $(1+a)^2/(1+a^2)$ reproduced), truncated exponentials, gamma and Weibull shapes near 1,
   asymmetric Laplace, $e^{-x-cx^2}$, uniform, triangular, Gaussian and Laplace. The largest
   non-extremal ratio is $1.999999925$ (Exp(1) against a reflected exponential truncated at 20),
   approaching 2 from below as expected.

## Details

**Notation check.** $s_X=e^{h(X)-1}$ is the scale of an exponential with entropy $h(X)$. For
$\mathrm{Exp}(a)$: $G=a$, $T=1/a$, $s=a$, $x=0$.

**Preliminaries.** $h=-\int_0^1\log p$, $G=2\int u(1-u)/p$ (from $G=2\int F(1-F)\,dx$) and
$T=2\int p$ are correct. $p=f\circ Q$ is concave because $p'=(\log f)'\circ Q$. The tent bound
gives $h\le1-\log M$. Jensen gives $T\ge2e^{-h}$, so $sT\ge2/e$ and $x\le1-2/e<0.2643$.

**Claim 1, rearrangement.** For nested uniform intervals of lengths $a\ge b$ with centre offset
$d$, I recomputed $E|U_a-U_b|=a/4+(b^2/12+d^2)/a$. It strictly increases in $|d|$, and $|d|\le(a-b)/2$
is attained when the intervals share an endpoint. So the decreasing rearrangement (which preserves
$h$ and $T$, and is log-concave) does not decrease $G$.

**Claim 1, profile bounds.** With $\ell=\log((1-u)/p)$:

- $\int\ell=0$ because $h=1$.
- $\ell'\le0$ because $p/(1-u)=p(1)/(1-u)-(p(1)-p(u))/(1-u)$ is nondecreasing by concavity.
- $\ell'\ge-1/(1-u)$ because $p'\le0$.
- Hence $\ell(0+)\le1$, $A\le q$, $A\le1-q$ and $J\ge0$ (Chebyshev on $(0,q)$).
- $x\le D$: the tangent bound gives $T\ge1-D$.
- $D\le(2-q)A+J$, and $D=\int u(1-u)(-\ell')\in[0,1/2]$. The boundary terms vanish since $\ell(0+)$
  is finite and $(1-u)\log(1-u)\to0$.

**Claim 1, gain integral.** $\int2u(e^{\ell_+}-1)=\int e^tz^2$. From $\ell(z)=t$ and $\ell(q)=0$ I
get $q-z\ge(1-q)(e^t-1)$. Then $tz\le K\le A\le1-q$, together with the chord bound
$e^t-1-t\le t(e^t-1)/2$, gives $e^tz\le(q+z)/2+K$. Integrating against $z$ with $\int z^2=P$ and
$\int Kz=A^2/2$ gives $qA+A^2/2-J/2$. Every step checked.

**Claim 1, loss integral.**

- $w(t+v)\le e^{-v}w(t)$ follows from $-\ell'\le1/(1-u)$. So $B\le w$, $B(0)=A$ and $B'=-w$.
- The identity $2w-w^2-V(B)-wV'(B)=(w-B)(1-w-B/3)$ is correct. Its right side is $\ge0$ when
  $w\le3/4$, which holds when $q\ge1/4$.
- Then $\int e^{-t}(V(B)-V(B)')=V(A)$.
- For $q<1/4$ the bound $\ge A/2$ is correct.

**Claim 1, combination.**

- Case $q<1/4$: $1-G\ge A(1/2-q-A/2)\ge A/8>4A^2/9\ge D^2/9$.
- Case $q\ge1/4$: I verified algebraically that $1-G\ge A(1-q)-5A^2/6+J/2\ge A^2/6+R/2$, with
  difference $A(1-q-A)/2\ge0$, and that $D\le(1+A)A+R$.
  - Sub-case $A\ge2/9$: $2/27>0.0729=k^2$.
  - Sub-case $A<2/9$: the difference-of-squares step uses $D\le1/2$, and $(11/9)^2<3/2$.

**Claim 1, equality.** Equality forces the rearranged law to be exponential, and then almost every
pair of level intervals to share an endpoint. The Fubini/two-group argument then forces one common
endpoint. The argument is sound.

**Claim 2, identities (2).** $E|A+B|=E\max(|A|,|B|)$ for independent symmetric $A=X-X'$ and
$B=Y-Y'$, because $|a+b|+|a-b|=2\max(|a|,|b|)$. This gives $G_S=r+1-H$. Also
$T_S=2f_{A+B}(0)=4\int_0^\infty f_Af_B=\int_0^\infty U'V'$.

**Claim 2, bound (1).** $\varphi(v)=-\log v-u(1-u)/v+v$ has derivative $(v-u)(v-1+u)/v^2$, so on
$(0,1/2]$ it is maximized at $v=\min(u,1-u)$. Also $\int(-\log m-1+2m)=\log2+1/2$. A Laplace law
of scale $L$ attains equality, with $G=3L/2$, $T=1/(2L)$ and $LM=1/2$.

**Claim 2, large ratio.**

- The single-crossing comparison of a log-concave survival function with $e^{-t/a}$ against a
  decreasing weight is correct, so $H\ge r/(1+r)$.
- $(r+1-r/(1+r))^2=r^2+1+r^2/(1+r)^2$ was checked by expansion.
- The bracket decreases for $r\ge1$ (derivative sign $1-r^3$).
- At $r=9/4$: $17689/16393<5000/4624=8/(68/25)^2$, by cross-multiplication
  $81{,}793{,}936<81{,}965{,}000$.

**Claim 2, joint step.**

- $a_1+a_2=1/H$.
- $T_X=\alpha(0+)\le a_1\le1/r$ and $a_2\le1$. These follow from Chebyshev's association
  inequality, since the hazards are nondecreasing and the weights $V$, $U$ are decreasing.
- $T_S=H\,E_\mu[\alpha\beta]\ge Ha_1a_2$.
- The derivative of $(1+L^2a_1a_2)/(a_1+a_2)$ in $a_2$ is $(L^2a_1^2-1)/(\cdot)^2\le0$, because
  $La_1\le L/r\le1$.
- After setting $a_2=1$, the derivative in $a_1$ is $(L^2-1)/(\cdot)^2\ge0$.
- Substituting into (1) gives (3) exactly.
- The left side of (3) has $\log s$-derivative $2s^2/(s^2+1)\ge1$. The right side's is
  $(L^2-1)t/(L(1+t)^2)\le(L^2-1)/(4L)<1$.
- So it suffices to check $s=r/d$, which Claim 1 justifies with $x$ held fixed. This is logically
  valid because the actual $x$ of $X$ is some fixed number in $[0,1-2/e]$.
- At $s=r/d$ the log argument is $A_0/B_0\ge1$, and $\log z\ge2(z-1)/(z+1)$ gives $P\ge0$.
- In the branch $LM_S>1/2$, the bounds $h(S)<1+\log2L$ and
  $L=(r+2)/3\le(r+1)/2\le\sqrt{(r^2+1)/2}$ close the case.

**Claim 2, equality.** Every link in the chain is strict unless $r=1$, $x=0$, $s=1$ and $b=1$.
Claim 1 then makes both inputs unit one-sided exponentials. Equality in (1) forces a Laplace sum,
which excludes the same-orientation case.

## Verification

All commands were run from the repository root with `python3 -I` (Python 3.13, numpy 2.4.4,
scipy 1.17.1).

- `python3 -I attempts/reverse-epi-log-concave-constant/code/reverse_epi_certificate.py` (target
  script, 0.03 s). Output: the three regions have degrees (9,7), (9,4) and (4,7), with
  80 + 50 + 40 = 170 coefficients. The minima are $8287273992513519/5\cdot10^{17}$, $243/10000$
  and $8287273992513519/5\cdot10^{17}$, and all assertions pass. This reproduces the target's
  reported numbers.
- `python3 -I attempts/reverse-epi-log-concave-constant/code/referee_certificate.py` (my
  independent certificate, stdlib only, 0.23 s). Output:
  `degree of Pn in (y, x): (4, 7)`, `Pn(0,0) = 0`,
  `quadratic part at origin (yy, yx, xx): 8/9 -4/3 8/9 linear: 0 0`,
  triangle min Bernstein coefficient `15847720697253519/11000000000000000000`,
  `13 boxes, min Bernstein coeff = 29022840809946777270247/11596411699200000000000000`,
  `CERTIFIED`.
- `python3 -I attempts/reverse-epi-log-concave-constant/code/referee_claim1_numerics.py` (5.3 s).
  - Part A covers 24 named laws.
  - Part B covers 20,000 random decreasing log-concave laws with piecewise-linear concave quantile
    profiles, seed 20261213. Every intermediate inequality of the Claim 1 proof is checked.
    Separately I confirmed that both branches $q<1/4$ (171/5000) and $q\ge1/4$ were exercised,
    including $A\ge2/9$ (863/5000).
  - Output: `failed checks: none`, `min (1-G/s)/x^2: part A 1.3449, part B 1.3449` (claimed
    $1/9$).
- `python3 -I attempts/reverse-epi-log-concave-constant/code/referee_main_numerics.py` (46 s).
  - Method: sum densities by adaptive quadrature at piecewise Gauss–Legendre nodes, with
    breakpoints at all kinks.
  - It reproduces known values: $2$ (opposite exponentials), $e^{2\gamma}/2=1.586109568$, Laplace
    pair $1.101639823$, Gaussian pair $1.000000000$, and $(1+a)^2/(1+a^2)$.
  - Output: `max ratio over non-extremal pairs: 1.999999925`,
    `failed intermediate checks: []`. The checked intermediates are the Jensen bound, bound (1),
    the hazard bound $H+L^2T_S\ge(1+L^2t)/(1+t)$ and the final comparison with the target.

What this establishes: the exact checks (target's and mine) rigorously settle the polynomial step.
The floating-point runs are evidence only and do not replace the hand proof. No Lean work was done.

## Dead ends

None of my own. I tried to break the reduction in three ways. (i) A law with small $G/s$ but large
$x$ (uniform, near-uniform truncated exponentials) could have broken the $1/9$ bound; it did not,
with large slack. (ii) Near-extremal pairs where the larger-$G$ input is non-exponential could have
broken the hazard step; it did not. (iii) Near-equal-scale perturbations of the extremal pair stay
below 2, with deficits consistent with the strict inequalities in the proof.

## Novelty check and paper-worthiness

**Sources read (version):**

- Melbourne–Nayar–Roberto, *Probab. Theory Relat. Fields*, DOI 10.1007/s00440-025-01431-3
  (published version, author-hosted copy), §2.2 Corollary 2.3. Their result is
  $N(X+Y)\le(2\pi/e)(N(X)+N(Y))$ for uncorrelated log-concave inputs, with no claim of
  sharpness.
- Fu–Li, arXiv:2510.09206 v4 (9 Nov 2026), Introduction. Conjecture 1.1 (folklore) concerns i.i.d.
  sums with exponential maximizers. Theorem 1.2 is a min-entropy ($h_\infty$) comparison for
  independent inputs. Neither states the Shannon constant 2 for distinct laws.
- Han–Zhan–Zhou–Zhu, arXiv:2610.15716 v1 (abstract page): $h_p(aX-bX')\le h_p(X)+n\log(a+b)$ for
  copies of one law. In dimension one this gives ratio $\le2$ only when $Y$ is a negatively
  rescaled copy of $X$.
- Madiman–Melbourne–Xu, arXiv:1604.04225 v2, §3.4. It gives i.i.d. Rogers–Shephard-type bounds
  only, and no 1D constant for distinct laws.
- Kominers, hexagon:2612.01485v1 (abstract page): a centrally symmetric entropy-norm result, not
  this question.

**Searches:**

- "sharp reverse entropy power inequality log-concave real line constant 2 independent"
- "arXiv 2025 2026 reverse entropy power inequality one-dimensional log-concave optimal constant
  exponential Laplace equality"
- "\"Gini mean difference\" differential entropy log-concave exponential sharp inequality"
- "reverse entropy power inequality log-concave constant 2 independent real random variables
  sharp 2026"
- "entropy of sum of two independent log-concave random variables maximized by opposite
  exponentials Laplace"

None of these turned up a prior proof of $C_1^*=2$ for distinct independent laws, or of the
Gini–entropy bound $E|X-X'|\le e^{h(X)-1}$ with its quadratic stability term. I believe both are
new, though this is a limited search and recent preprint activity in this area is high.

Remark **[heuristic]**: if $\sigma\le E|X-X'|$ held for all real log-concave laws, Claim 1's
$G\le s$ would imply the MNR variance bound $\sigma\le e^{h-1}$. This holds for every law I tried,
with equality at the exponential, but I did not check it in general.

**Scores (IEEE T-IT rubric, `paper/MANUSCRIPT_STANDARDS.md` §2):**

- **Correctness 4/5.** I found no gap, and the polynomial step is doubly certified. It is not 5/5
  because nothing is Lean-verified (required by §1.6), and the argument has been hand-checked once
  (by me) in a compressed form.
- **Novelty 4/5.** It resolves the sharp 1D constant for arbitrary distinct laws, beyond the
  common-law results of Cover–Zhang and Han et al. The Gini–entropy stability lemma and the
  survival-function/hazard reduction are new tools as far as I could find.
- **Significance 4/5.** It gives a clean, quotable sharp constant with equality cases and
  stability for an open question. A strict referee could score 3, because the i.i.d. sum
  conjecture, the additive $e^{h}$ form and all higher-dimensional constants remain open.
- **Exposition 2/5** (as an attempt file). It is very dense, several "by differentiation" and
  "by Fubini" steps need writing out, and it has one misattributed justification. A paper would
  need a full rewrite, with the certificate moved to an appendix.

**Recommendation:** a short Full Paper, or a Note if significance is judged 3. Drafting first
requires two things: (a) satisfying the Lean gate for Claims 1–2, which is substantial work, since
quantile change of variables, Prékopa for convolutions and survival functions, and entropy
integrals all need Bridge-level support; and (b) a second fresh-context referee.

**Strongest case for rejection.** The real targets in this area are the i.i.d. sum conjecture
(Fu–Li Conjecture 1.1), the additive inequality $e^{h(X+Y)}\le e^{h(X)}+e^{h(Y)}$ and the
higher-dimensional constants. This paper resolves none of them, and for distinct laws it proves
only the squared, entropy-power version. The proof is a chain of lossy, ad hoc estimates ($1/9$,
$9/4$, $L=(r+2)/3$, $k=27/100$) closed by a computer-certified polynomial. That suggests the method
is tuned to this one constant and may not generalize. The question "distinct laws in dimension one"
is mostly a catalog formulation rather than a named conjecture in the literature, which weakens the
significance case. Novelty also rests on a limited search against a fast-moving 2025–2026 preprint
literature.

## What remains open

- Formal (Lean) verification. No frozen statement exists yet, so a statement PR would come first.
- The additive form $e^{h(X+Y)}\le e^{h(X)}+e^{h(Y)}$ for distinct laws, which the target leaves
  open.
- The i.i.d. sum constant ($[e^{2\gamma}/2,2]$ in the catalog), the symmetric constant, and all
  $n\ge2$ constants.

## References

- Target: [2026-12-13-codex-scheduled.md](2026-12-13-codex-scheduled.md) and
  [code/reverse_epi_certificate.py](code/reverse_epi_certificate.py).
- Earlier attempts: [2026-12-12-codex-new-r1-d.md](2026-12-12-codex-new-r1-d.md) (nested-interval
  coupling, reused in Claim 1) and [2026-12-12-codex-scheduled.md](2026-12-12-codex-scheduled.md)
  (opposite monotone half-line case).
- Referee code: [code/referee_certificate.py](code/referee_certificate.py),
  [code/referee_claim1_numerics.py](code/referee_claim1_numerics.py),
  [code/referee_main_numerics.py](code/referee_main_numerics.py).
- J. Melbourne, P. Nayar, C. Roberto, "Minimum entropy of a log-concave variable with fixed
  variance," *Probab. Theory Relat. Fields*, 2025, doi:10.1007/s00440-025-01431-3 (published
  text read).
- Z. Fu, J. Li, "A reverse entropy power inequality for i.i.d. log-concave random variables,"
  arXiv:2510.09206v4, 2026 (read).
- B.-X. Han, G. Zhan, C. Zhou, Z.-N. Zhu, "Sharp Rogers–Shephard inequalities for Rényi entropy,"
  arXiv:2610.15716v1, 2026 (abstract page read).
- M. Madiman, J. Melbourne, P. Xu, "Forward and reverse entropy power inequalities in convex
  geometry," arXiv:1604.04225v2 (§3.4 read).
- S. D. Kominers, "The Ball–Nayar–Tkocz conjecture on entropy norms," hexagon:2612.01485v1
  (abstract page read).
- T. M. Cover, Z. Zhang, "On the maximum entropy of the sum of two dependent random variables,"
  IEEE Trans. Inf. Theory, 1994 (cited via Fu–Li; not re-read).
