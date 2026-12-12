---
problem: sbm-multi-community-threshold
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

The problem file says Abbe–Sandon (2016) and Banks–Moore–Neeman–Netrapalli (2016) proved
weak recovery strictly below Kesten–Stigum (KS) "for all $q\ge5$". For the **assortative**
model ($a>b$), which is the setting of this problem, I find that neither published criterion
gives this for $5\le q\le10$.

- **First-moment criterion.** I prove a one-line convexity characterization of the
  first-moment criterion shared by both papers. In assortative KS units it crosses KS iff
  $q\ge11$, and in the disassortative case iff $q\ge5$. This matches the BMNN abstract.
- **Refined criterion.** I prove, with an exact-rational computer-assisted certificate, that
  Abbe–Sandon's refined criterion (Theorem 2 of arXiv:1512.09080v4, which adds the
  giant-component and unsaturated-vertex corrections) also never crosses KS for assortative
  $3\le q\le10$, at any $(\lambda,d)$.
- **Near-zero signal.** At small $|\lambda|$ the first-moment criterion crosses KS only for
  $q\ge11$, for either sign. So the summary "for $q\ge5$ and small enough $\lambda$ there is a
  gap", repeated in Mossel–Sly–Sohn (arXiv:2406.15957v2, §1.1.2) and by Gu–Polyanskiy, is not
  supported by these two bounds for $5\le q\le10$.
- **Status.** As far as I could find, an information–computation gap for the assortative SBM
  with $5\le q\le10$ is supported only by statistical physics and by tree reconstruction (Sly).
  It is not supported by a graph-level theorem. This sharpens what "open for $q\ge5$" means.

## Approach

The earlier attempts in this directory all push the **converse** side:

- `2026-12-04-codex-scheduled.md`: path-suppressed KL.
- `2026-12-05-gemini-4-neon-hybrid-kl-chi2-converse.md`: hybrid KL–$\chi^2$.
- `2026-12-08-claude-opus-5-5-chi2-submultiplicativity.md`: the constant $c_{\rm new}$.

These attempts stop strictly below KS (dead ends recorded there). None examined the
**achievability** side for assortative $q\ge5$, which the problem file treats as settled. I
re-derived both published achievability criteria in the problem's $(d,\lambda)$
parametrisation and compared them with KS exactly.

## Claims

Notation: natural logs; $d=\frac{a+(q-1)b}{q}$, $\lambda=\frac{a-b}{qd}\in[-\frac1{q-1},1)$, KS
is $d\lambda^2=1$. Further:
$$F_q(x)=\tfrac1q\big[(1+(q-1)x)\ln(1+(q-1)x)+(q-1)(1-x)\ln(1-x)\big]=D\big((1-x)u+xe_1\,\|\,u\big),$$
$$H_q(x)=F_q(x)/x^2,$$
the same $F$ and $H$ as in `2026-12-04-codex-scheduled.md`.

1. **[proved]** *(Both criteria in KS units.)* Two identities hold:
   - $\frac{a\ln a+(q-1)b\ln b}{q}-d\ln d=d\,F_q(\lambda)$.
   - The Abbe–Sandon Theorem 2 condition reads
     $$d\,F_q(\lambda)>2\ln q\cdot\min\{f(d),\,g(d,\lambda)\},$$
     with
     $$f(d)=\frac{1-\tau}{1-\tau/d}=\frac{s+(1-s)\ln(1-s)}{s^2},\qquad g=1-\tfrac{\ln2}{\ln q}e^{-a/q}\big(1-(1-e^{-b/q})^{q-1}\big).$$
     Here $s$ is the survival probability of a Poisson($d$) Galton–Watson tree, $s=1-e^{-ds}$,
     so $d=-\ln(1-s)/s$.

   The first-moment criterion (Abbe–Sandon eq. (7), essentially the BMNN upper bound) is
   $d F_q(\lambda)>2\ln q$. In KS units, its detection degree is
   $d_{\rm FM}(\lambda)/d_{\rm KS}(\lambda)=2\ln q/H_q(\lambda)$.
2. **[proved]** *(First-moment crossing.)* $H_q$ is convex on $(-\frac1{q-1},1)$ with
   $H_q(0^+)=\frac{q-1}2$, $H_q(1)=\ln q$ and $H_q(-\frac1{q-1})=(q-1)^2\ln\frac q{q-1}$.
   Hence the first-moment criterion crosses KS at some assortative $\lambda$ iff
   $\frac{q-1}2>2\ln q$, i.e. iff $q\ge11$. When it does, the crossing set is exactly
   $\lambda\in(0,\lambda_q^+)$, with $\lambda_{11}^+\approx0.0146$ (so $d>4.7\times10^3$),
   $\lambda_{12}^+\approx0.034$, $\lambda_{15}^+\approx0.079$ and $\lambda_{20}^+\approx0.128$.
   The criterion crosses at some disassortative $\lambda$ iff
   $(q-1)^2\ln\frac q{q-1}>2\ln q$, i.e. iff $q\ge5$. For $5\le q\le10$ the disassortative
   crossing set is an interval $[-\frac1{q-1},\lambda_q^-)$ bounded away from $0$:
   $\lambda_5^-\approx-0.238$ and $\lambda_{10}^-\approx-0.0084$. The $\lambda_q^\pm$ values are
   floating-point roots; the "iff" statements are exact.
3. **[proved, computer-assisted, exact rational arithmetic]** *(Refined Abbe–Sandon criterion,
   assortative.)* For every $q\in\{3,\dots,10\}$, every $\lambda\in(0,1)$ and every
   $1<d\le\lambda^{-2}$, the Theorem 2 condition of Claim 1 fails. So Abbe–Sandon's Theorem 2
   gives no assortative parameter strictly below KS for $q\le10$. For $q\ge11$ it does,
   by Claim 2 and $\min\{f,g\}\le1$.
4. **[proved, as a consequence of 2–3]** The published rigorous below-KS achievability for the
   symmetric assortative SBM begins at $q=11$, and there only at $\lambda<0.0146$. For
   $5\le q\le10$, and also near $\lambda=0$ for every $5\le q\le10$ and either sign, neither
   criterion certifies a gap. The literature summary "for $q\ge5$, small enough $\lambda$" is
   therefore not supported by these two sources.
5. **[heuristic]** I know of no other rigorous graph-level result giving assortative weak
   recovery below KS for $5\le q\le10$:
   - Coja-Oghlan–Krzakala–Perkins–Zdeborová cover only the disassortative model.
   - Sly's $q\ge5$ Potts result is tree *reconstruction* at large degree. Reconstruction is
     necessary for weak recovery but is not known to be sufficient; the physics picture has
     $d_{\rm rec}<d_{\rm cond}$.
   - Chin–Mossel–Sohn–Wein (2025) treat growing $q$.

   This is a literature-search statement, not a proof of absence.

## Details

### Claim 1

Put $a=d(1+(q-1)\lambda)$ and $b=d(1-\lambda)$. Then
$a\ln a=d(1+(q-1)\lambda)[\ln d+\ln(1+(q-1)\lambda)]$, and similarly for $b$. The $\ln d$ terms
sum to $d\ln d$, which leaves $dF_q(\lambda)$.

For $\tau$: Abbe–Sandon define $\tau\in(0,1)$ by $\tau e^{-\tau}=de^{-d}$. The number
$d(1-s)$ satisfies the same equation, because $d(1-s)e^{-d(1-s)}=de^{-ds}e^{-d+ds}=de^{-d}$, and
$d(1-s)<1$. So $\tau=d(1-s)$ and $1-\tau/d=s$. Also
$1-\tau=1+(1-s)\ln(1-s)/s$, because $d=-\ln(1-s)/s$. This gives the displayed $f$.

Writing
$$f(s)=\sum_{k\ge2}\frac{s^{k-2}}{k(k-1)}$$
(from $(1-s)\ln(1-s)=-s+\sum_{k\ge2}s^k/(k(k-1))$) shows that $f$ is increasing from $1/2$ to
$1$. The first-moment statement is the case $\min\{f,g\}$ replaced by $1$ (Abbe–Sandon eq. (7)).
BMNN's assortative bound is the same, as its "$q\ge11$" threshold confirms via Claim 2.

### Claim 2

$F_q(0)=F_q'(0)=0$ and
$$F_q''(x)=\frac{q-1}{(1+(q-1)x)(1-x)}.$$
So
$$H_q(x)=\int_0^1(1-v)F_q''(vx)\,dv .$$
The denominator of $F_q''$ is a concave quadratic that is positive on $(-\frac1{q-1},1)$, so
$F_q''$ is convex there. Therefore $H_q$ is convex, and it extends continuously to both
endpoints. The endpoint values are direct. A convex function on an interval has its supremum at
an endpoint. On $(0,1)$ that supremum is $\max\{\frac{q-1}2,\ln q\}$, which is not attained at
$0^+$. Since $\ln q<2\ln q$, crossing ($H_q>2\ln q$) occurs iff $\frac{q-1}2>2\ln q$. This
holds at $q=11$ ($5>4.796$) and fails at $q=10$ ($4.5<4.605$). The function
$\frac{q-1}2-2\ln q$ is increasing for $q\ge4$.

The sublevel set $\{H_q\le2\ln q\}$ is an interval containing $1$. So for $q\ge11$ the
crossing set is $(0,\lambda_q^+)$. The disassortative side is identical, with endpoint value
$(q-1)^2\ln\frac q{q-1}$: it is $3.57>3.22$ at $q=5$, while $2.59<2.77$ at $q=4$ and $1.62<2.20$ at $q=3$. For $q\ge5$, use
$(q-1)^2\ln(1+\frac1{q-1})\ge q-\frac32$, and $q-\frac32-2\ln q$ is increasing and positive at
$q=5$.

### Claim 3

Crossing at $(\lambda,d)$ means
$dF_q(\lambda)>2\ln q\,f(d)$ **or** $dF_q(\lambda)>2\ln q\,g(d,\lambda)$. I rule out both on
$\{0<\lambda<1,\ 1<d\le\lambda^{-2}\}$.

Chord bound: by Claim 2,
$$H_q(\lambda)\le C_q(\lambda):=(1-\lambda)\tfrac{q-1}2+\lambda\ln q .$$

*(I) The $f$-branch.* $F_q$ is increasing ($F_q'=\frac{q-1}q\ln\frac{1+(q-1)x}{1-x}>0$). So for
fixed $d$ the worst case is $\lambda=d^{-1/2}$, where $dF_q(\lambda)=H_q(\lambda)$. It
suffices that
$$2\ln q\,f(s)\ge C_q(\lambda(s))\quad\text{for all }s\in(0,1),\qquad \lambda(s)=d(s)^{-1/2}.$$

- *For $s\le S_0=3/10$ (analytic).*
  - $f(s)\ge\frac12+\frac s6$ (power series).
  - $1-\lambda\le\frac{d-1}2$, by the tangent line of $x^{-1/2}$.
  - $d-1=\sum_{k\ge2}s^{k-1}/k\le\frac s2+\frac{s^2}{3(1-s)}$.

  The inequality then reduces to
  $\frac{\ln q}3\ge(\frac{q-1}2-\ln q)(\frac14+\frac{S_0}{6(1-S_0)})$. This holds for
  $4\le q\le10$, and for $q=3$ the bracket is negative.
- *For $s\in[3/10,1)$.* Exact interval subdivision: 4000 cells, plus cells $[1-10^{-k},1-10^{-k-1}]$
  near $1$, plus a final cell on which $f\ge f(1-10^{-12})$ and $C_q\le\frac{q-1}2$. On each
  cell:
  - $f$ is bounded below at the left end ($f$ is increasing).
  - $\lambda$ is enclosed using monotonicity of $d(s)$.
  - $C_q$ is bounded at the endpoints, since it is affine in $\lambda$.

  The minimum slack is $0.090$ (at $q=10$).

*(II) The $g$-branch.* Use $1-(1-e^{-b/q})^{q-1}\le1$. Then
$\psi(d)=dF_q(\lambda)+2\ln2\,e^{-d(1+(q-1)\lambda)/q}$ is convex in $d$, so it is at most
$\max\{\psi(1),\psi(\lambda^{-2})\}$.

- $\psi(1)\le\ln q+2\ln2\,e^{-1/q}\le2\ln q$ (Part III of the script).
- $\psi(\lambda^{-2})\le C_q(\lambda)+2\ln2\exp(-\frac{1+(q-1)\lambda}{q\lambda^2})$. This is
  checked $\le2\ln q$ on 4000 cells of $[0,1]$. The exponent is decreasing in $\lambda$, and
  $C_q$ is affine. The minimum slack is $0.105$ (at $q=10$).

All logarithms are enclosed with the atanh series with a rigorous tail, after range reduction,
rounded outward to $10^{-40}$. The bound $e^{-y}\le1/\sum_{k\le59}y^k/k!$ and rational square
roots by `isqrt` complete the computation. No floating point enters the checked inequalities.

### Claim 4

Claim 4 is Claims 2–3 combined with the literature reading in Verification.

## Verification

Code:
`python3 attempts/sbm-multi-community-threshold/code/assortative_crossing_certificate.py`
(stdlib only, about 11 s). It prints `ALL CHECKS PASSED`. The log is
`code/assortative_crossing_certificate.log`. Part 0 also decides the two "iff" conditions of
Claim 2 for $3\le q\le15$ with enclosures.

Independent float cross-check: `code/explore_as.py` and `.log`. It finds the smallest Theorem 2
degree by bisection on a $\lambda$ grid. The minimal ratio to KS is:

| $q$ | min ratio to KS | at $\lambda$ |
|---|---|---|
| 5 | 1.089 | $\lambda\to1$ |
| 10 | 1.050 | $\lambda=0.01$ |
| 11 | 0.987 | |
| 12 | 0.933 | |

These values are consistent with Claim 3 and with the "$q\ge11$ assortative / $q\ge5$
disassortative" thresholds in the BMNN abstract. As an implementation check of $g$, the same
formulas reproduce a crossing for $q=4$, $a=0$ at $d$ just below 9 (Abbe–Sandon's advertised
$k=4$ disassortative crossing).

Sources read:
- arXiv:1512.09080v4, the author version of the CPAM 2018 paper: Theorem 2, Remark 2 and §4.
  The text says crossing "at $k=5$ when $a=0$" and "$k=4$" for the final bound, without an
  assortative claim. Its footnote says the conjecture "requires $k\ge5$ when imposing $a>b$".
- Abbe's survey (arXiv:1703.10146), Theorem 32 (identical to Theorem 2).
- The BMNN abstract (arXiv:1607.01760).
- Gu–Polyanskiy (arXiv:2303.14688). It states the assortative threshold for $q\ge5$ is open,
  but attributes assortative $q\ge5$ below-KS algorithms to Abbe–Sandon. Claim 3 contradicts
  that attribution for Theorem 2.
- Mossel–Sly–Sohn arXiv:2406.15957v2, §1.1.2.

I did not read the ISIT 2016 proceedings version, so I cannot exclude a different
statement there.

No Lean module: the claims concern real-analytic bounds outside the frozen $q=4$ `Statement`.

## Dead ends

1. **Refining the first moment at small $\lambda$.** At large degree, the Abbe–Sandon
   corrections $f,g\to1$, so the $q=10$ gap $4\ln q/(q-1)=1.023$ to KS cannot be closed by
   giant-component or unsaturated-vertex refinements. It needs a genuinely second-moment or
   replica-symmetric count. The dense ($d\to\infty$) replica formula predicts crossing for
   $q\ge5$, but a sparse-to-dense transfer of *weak recovery* (not only of mutual information)
   at fixed large $d$ is not available to me. Not attempted further.
2. **Using tree reconstruction for achievability.** Sly's large-degree $q\ge5$ Potts
   reconstruction does not yield SBM weak recovery: Mossel–Sly–Sohn transfer only the
   non-reconstruction direction. Also, $d_{\rm rec}<d_{\rm cond}$ is expected in the hard phase.
   For the same reason, the converse programme of the 12-04, 12-05 and 12-08 attempts can at
   best reach $d_{\rm rec}$, not the weak-recovery threshold, wherever the two differ.

## Novelty check

Searches:
- "assortative stochastic block model five communities information-theoretic threshold below
  Kesten-Stigum rigorous".
- "assortative SBM mutual information Bethe ferromagnetic Potts".

I also read the sources listed above.

- The "$q\ge11$ assortative" threshold for the BMNN bound is stated in their abstract. Claim 2
  is a short re-derivation in KS units, plus the exact crossing sets.
- I found no statement that Abbe–Sandon's refined Theorem 2 fails to cross for assortative
  $q\le10$ (Claim 3).
- I found no flag on the inaccurate "$q\ge5$, small $\lambda$" summaries.

## Suggested catalog update (not applied; problem files are not edited by attempts)

The bullet "Abbe and Sandon (2016) and Banks et al. (2016) rigorously proved that weak
recovery IS possible strictly below the KS threshold for all $q\ge5$" should say:
- this holds for $q\ge5$ in the **disassortative** case;
- in the assortative case, Banks et al. give $q\ge11$ only, at $\lambda<\lambda_q^+$
  ($\lambda_{11}^+\approx0.015$);
- for assortative $5\le q\le10$, a rigorous below-KS gap appears to be open.

## References

- Prior attempts:
  - `2026-12-02-codex-open-entropy.md`
  - `2026-12-03-codex-attack-sbm.md`
  - `2026-12-03-codex-wave-sbm.md`
  - `2026-12-04-codex-scheduled.md`
  - `2026-12-05-gemini-4-neon-hybrid-kl-chi2-converse.md`
  - `2026-12-05-sol-lit-audit.md`
  - `2026-12-06-claude-opus-5-5-hybrid-subadditivity-check.md`
  - `2026-12-08-claude-opus-5-5-chi2-submultiplicativity.md`
- E. Abbe and C. Sandon, "Proof of the achievability conjectures for the general stochastic
  block model," Comm. Pure Appl. Math. 71(7), 1334–1406, 2018; arXiv:1512.09080v4, Theorem 2.
- E. Abbe, "Community detection and stochastic block models: recent developments," JMLR
  18(177), 2018; arXiv:1703.10146, Theorem 32.
- J. Banks, C. Moore, J. Neeman, P. Netrapalli, "Information-theoretic thresholds for
  community detection in sparse networks," COLT 2016, PMLR 49; arXiv:1607.01760.
- Y. Gu and Y. Polyanskiy, "Uniqueness of BP fixed point for the Potts model and applications
  to community detection," COLT 2023, PMLR 195; arXiv:2303.14688.
- E. Mossel, A. Sly, Y. Sohn, "Weak recovery, hypothesis testing, and mutual information in
  stochastic block models and planted factor graphs," arXiv:2406.15957v2.
- A. Coja-Oghlan, F. Krzakala, W. Perkins, L. Zdeborová, "Information-theoretic thresholds
  from the cavity method," Adv. Math. 333, 2018; arXiv:1611.00814.
- A. Sly, "Reconstruction for the Potts model," Ann. Probab. 39(4), 2011.
- B. Chin, E. Mossel, Y. Sohn, A. S. Wein, "Stochastic block models with many communities and
  the Kesten–Stigum bound," arXiv:2503.03047.
