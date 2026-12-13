---
problem: mac-second-order-region
date: 2026-12-13
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee pass on
`2026-12-12-claude-opus-5-5-coop-tight-and-adder.md` (commit 703a1111). I checked it claim by
claim against the primary sources. Claims 1–4 and 8 are confirmed. Claims 5 and 6 are confirmed
with small repairs; Claim 5's numerical coverage statement can in fact be proved.

**Claim 7, the alleged error in Kosut's paper, is only partly right.**
- What holds: the matrix printed as eq. (312) omits $\bar\gamma^2/4$ in its (1,1) entry, and
  eq. (305) has a typo.
- What is refuted: the attempt says Kosut's *plotted* achievability curve is too optimistic. It
  is not. I digitised Fig. 3 from the vector graphics of arXiv v2 and of the accepted
  manuscript. Both plot the **correct** (unconditional) variance to plotting precision: at
  $\gamma=\tfrac14$, $\alpha=1$ the plotted value is $-1.6721$ nats, not $-1.4665$.
- Consequence: Kosut's error is a transcription typo in a displayed matrix of an illustrative
  example. No theorem, figure or conclusion of his paper is affected.

I see no paper-worthy result in the attempt.

## Approach

1. I read AGENTS.md, the template, the problem file and both earlier attempts, and ran the
   attempt's four scripts. I ran them with `python3 -B` and skipped the slow part 3 of
   `adder_mac_dispersion.py`; everything I ran reproduced the printed numbers.
2. I obtained the primary sources by legitimate routes; versions are listed under References.
   I compared Kosut Sec. VI-A across arXiv v1, arXiv v2 and the accepted manuscript.
3. I checked each `[proved]` step by hand, wrote two independent scripts, and digitised Kosut's
   Fig. 3 from its PDF vector paths. That last step decided Claim 7.

## Claims

1. **[proved]** *(Verdict on target Claim 7: CONFIRMED-WITH-REPAIRS, narrowed; the figure part is REFUTED.)*
   - **Confirmed: what is printed.** In Kosut's Sec. VI-A (binary additive erasure MAC, uniform
     inputs) the matrix displayed in (312),
     $\gamma\bar\gamma\begin{pmatrix}5/2&3/2\\3/2&1\end{pmatrix}$, is exactly
     $V_{\rm joint}=E[\operatorname{Cov}(\imath\mid X,Y)]$. The ensembles of the works Kosut
     cites (Tan–Kosut Def. 13: $\operatorname{Cov}(\imath)$; SMG eq. (13)) all give the same
     matrix, $V_{\rm iid}=V_{\rm cc}$, which differs from $V_{\rm joint}$ only in the (sum,sum)
     entry, by $+\bar\gamma^2/4$. Eq. (305) should read $\gamma\bar\gamma(1+3\cdot\mathbb 1(x=y))$.
     The average $5/2$ used in (307) is correct, so the converse (308)–(309) is unaffected.
   - **Refuted: the effect on the figure.** Fig. 3 plots the lower bound computed from
     $V_{\rm iid}$, not from the printed (312):

     | Digitised curve | max deviation from $V_{\rm iid}$ | max deviation from (312) |
     |---|---|---|
     | Fig. 3(a), 21 values of $\alpha$ | $<10^{-4}$ | $0.206$ |
     | Fig. 3(b), all ~650 path vertices | $\le 1.1\times10^{-3}$ | $1.071$ |

     In Fig. 3(b), the plotted value at $\gamma=0$ is $-1.0710$ nats
     $=\tfrac12\Phi^{-1}(10^{-3})$ bits, the correct ensemble value. The printed (312) would
     give $0$ there. So the attempt's statements "the plotted achievability curve is too
     optimistic" and "the plotted sum-rate coefficient $-1.4665$ nats is not supported" are
     false.
   - **Scope.** The error is a typo in a displayed equation. It sits in an illustrative
     example, outside every theorem, and Kosut's computation behind the figure was right. It
     is not substantive.
   - **Versions.** The typo is in arXiv v1 (eq. (270)), arXiv v2 (eq. (312)) and the accepted
     manuscript on NSF-PAR (eq. (312), IEEE T-IT running head, created Jan. 2022). I could not
     access the final typeset IEEE Xplore version. Crossref lists no erratum or update for
     DOI 10.1109/TIT.2022.3151711.
2. **[proved]** *(Verdict on target Claim 2: CONFIRMED.)* The two-atom minimiser and its
   uniqueness are correct for Tan's admissible set (2609.18013v1, (19)–(23)), as checked step
   by step in Details.
3. **[proved]** *(Verdict on target Claim 3: CONFIRMED.)* The exact expansions of $\imath_1$ and
   $\imath_{12}$ on the power spheres give $V(P_1)$, $V(S)+P_1P_2/q^2$ and
   $P_1(2+S)/(2(1+P_1)q)$. These match Tan 2608.18231v1, (18)–(19).
4. **[proved]** *(Verdict on target Claim 4: CONFIRMED.)* The cooperative-converse plus
   i.i.d.-threshold-decoder argument is complete. The KKT step makes the interaction variance
   vanish for a product cooperative CAID.
   - One citation repair is needed: for $\varepsilon>\tfrac12$, and for $\bar V_\varepsilon=0$,
     cite the exact DMC statement used (PPV 2010, Thms. 48–49 with the $V_{\max}$ convention,
     or Tan's FnT monograph). Only $o(\sqrt n)$ is needed there, so exotic-channel
     $O(n^{1/3})$ terms are harmless.
5. **[proved]** *(Verdict on target Claim 5: CONFIRMED-WITH-REPAIRS.)* For the noisy AND MAC,
   every point of the **open** sum face $0<R_1<\bar C$ is covered by some product CAID
   $pq=\tfrac12$ with slack individual constraints, for every $\delta\in[0,\tfrac12)$.
   - This replaces the attempt's uncertified grid statement, which was placed inside a
     `[proved]` claim. The proof is in Details.
   - The additive-group corollary is correct, including the corner region
     $\{L_1+L_2^+\le\sqrt{V_Z}\Phi^{-1}(\varepsilon)\}$.
6. **[proved]** *(Verdict on target Claim 6: CONFIRMED-WITH-REPAIRS.)*
   - **Confirmed.** The uniqueness proof via $4ab\le r^2$ and the exact matrices ($39/64$ vs
     $15/32$; $11/16$ vs $5/8$) are correct.
   - **Repairs.** (i) The claim mixes labels: its SMG tangent-term part is `[sketch]`. (ii) The
     derivative stated in the attempt is $dH/dp$ on $(0,\tfrac12)$, written in terms of $u$.
     (iii) "Best known" holds only relative to the listed random-coding ensembles. (iv) Fig. 3(b)
     already plots this sum-rate value ($\tfrac12\Phi^{-1}(\varepsilon)$ bits at $\gamma=0$), so
     the value is not new; only the uniqueness and no-time-sharing remarks are.
7. **[heuristic]** *(Verdict on target Claims 8–9.)* Claim 8 is correctly labelled heuristic,
   and its numbers reproduce ($\text{loss}/\rho^4\to0.7213=1/(2\ln2)$). Claim 9 is correctly
   labelled conjectural. Nothing I found contradicts it.
8. **[proved]** *(Verdict on target Claim 1: CONFIRMED as a report of the literature.)* The
   regions quoted match Tan 2609.18013v1 Thm. 4 / (19)–(27) and 2608.18231v1 Cor. 5 /
   (18)–(25). Two caveats:
   - I did not verify Tan's converse proofs either. The Gaussian problem is resolved only if
     those unrefereed v1 preprints are correct.
   - The attempt's label "[proved — modulo …]" is not in the protocol vocabulary. It should be
     `[proved]` (complete argument in a cited reference) with the caveat stated in prose.

## Details

**1. Kosut (312) and Fig. 3.**

*Notation.* Kosut's inputs are $X,Y$ and the output is $Z$. His weighted sum is
$R_1+\alpha R_2=\alpha(R_1+R_2)+(1-\alpha)R_1$, so $S_1$ is the sum density and $S_2$ is the
user-1 density $\log W/P_{Z|Y}$.

*Densities and variances.* Under uniform inputs:
- $\imath_{12}$ takes the values $0$, $1$, $2$ bits with probabilities $\gamma$,
  $\bar\gamma/2$, $\bar\gamma/2$. Its mean is $1.5\bar\gamma$, and
  $\operatorname{Var}\imath_{12}=2.5\bar\gamma-2.25\bar\gamma^2=\tfrac52\gamma\bar\gamma+\tfrac14\bar\gamma^2$.
- Given $(x,y)$, $\imath_{12}=c_{xy}\mathbb 1\{\text{no erasure}\}$ with $c_{xy}=1+\mathbb 1(x=y)$.
  The conditional variance is therefore $c_{xy}^2\gamma\bar\gamma\in\{\gamma\bar\gamma,4\gamma\bar\gamma\}$.
  This is $1+3\cdot\mathbb 1(x=y)$, not $1+4\cdot\mathbb 1(x=y)$ as printed in (305). The
  average is $\tfrac52\gamma\bar\gamma$, which is the (1,1) entry of (312).
- $\imath_1=\mathbb 1\{\text{no erasure}\}$ bit, so its conditional and unconditional variances
  are both $\gamma\bar\gamma$. The covariance is $\tfrac32\gamma\bar\gamma$ in both cases.
- $E[\imath_{12}\mid X]=1.5\bar\gamma$ for both values of $X$, so SMG's correction terms vanish
  and $V_{\rm cc}=V_{\rm iid}$. This agrees with Kosut's footnote 9 ("for this channel these all
  produce the same bound").

*Exact check.* `code/referee_kosut312_check.py` Part A verifies these identities in exact
rational arithmetic at 41 values of $\gamma$. Every entry is a polynomial of degree at most 2
in $\gamma$, so this proves them for all $\gamma$.

*No prior work gives the printed matrix.* SMG v5 §II (text before (12)) credits Huang–Moulin
with $V_{\rm iid}=E\operatorname{Cov}(\imath\mid U)$, which is still unconditional in $X_1,X_2$.
SMG (25) introduces $V_{\rm joint}$ explicitly as unattainable without cooperation. So none of
the cited works [14], [16]–[18] claims the printed matrix. I could not obtain [15] (Haim–Kochman–Erez, IEEEI 2012).

*Digitising Fig. 3.* `pdftocairo -svg` converts the figure page to vector paths, which Part C of
the script parses.
- Calibration uses the axis boxes and printed tick labels: $[0,1]\times[-1.8,-0.6]$ for (a) and
  $[0,1]\times[-1.8,0.2]$ for (b). It is self-consistent: the $\alpha=0$ endpoint of (a) reads
  $-0.9275=\sqrt{\gamma\bar\gamma}\,\Phi^{-1}(10^{-3})\ln2$.
- The lower-bound curves match $V_{\rm iid}$ to plotting precision. The minimum of curve (b),
  $-1.785$ near $\gamma\approx0.44$, is the extremum of $\tfrac52\gamma\bar\gamma+\tfrac14\bar\gamma^2$
  (at $\gamma=4/9$). The printed (312) would put the extremum at $\gamma=\tfrac12$ with value
  $-1.693$.
- The same result holds for the arXiv v2 page 27 and the NSF-PAR accepted manuscript page 21.

*Verdict.* A displayed-equation typo, with correct underlying computation. It is fair to Kosut
to call it a typo (two misprints in (305) and (312)), not a substantive error.

**2.** I checked the following steps by hand.
- $f(a)=\int_0^1C'(a+t(S-a))dt$ is strictly convex and decreasing, because $a\mapsto a+t(S-a)$
  is affine with slope $1-t>0$ and $C'$ is strictly convex and decreasing.
- The root exists in $[0,P_1)$: $f(0)=C(S)/S\ge R_2/P_2$ is equivalent to the labelling, and
  $f(P_1)<R_2/P_2$ is equivalent to $R_1<C(P_1)$.
- The reweighting $w=(S-a)\nu/P_2$ has unit mass, puts no mass on $\{S\}$, and satisfies
  $E_wA=J/P_2$.
- Jensen's inequality, and strict Jensen for uniqueness, apply.
- The weights of $\nu^*$ are $m=P_2/(S-x)$ and $1-m$. User 1's rate constraint holds with
  equality: $m(C(S)-C(x))=R_2$. User 2's holds because $(1+x)(1+S-x)\ge1+S$.

As an independent check, `code/referee_claims_2_5_check.py` (1) samples $2\times10^4$ random
admissible 2–4-atom profiles in each of 12 random instances; none goes below $P_2x$.

**3.** The expansions are
$\imath_1-nC(P_1)=[-P_1(\|z\|^2-n)+2\langle x_1,z\rangle]/(2(1+P_1))$ and
$\imath_{12}-nC(S)=[-S(\|z\|^2-n)+2\langle x_1+x_2,z\rangle+2\langle x_1,x_2\rangle]/(2q)$.
Their second moments follow from $\operatorname{Var}\|z\|^2=2n$ and
$E\langle x_1,x_2\rangle^2=nP_1P_2$. The cross term is
$P_1S/(2(1+P_1)q)+P_1/((1+P_1)q)$, which equals Tan's $V_{1,\Sigma}$.

**4.** I checked the following steps.
- *Converse.* The MAC code is a cooperative DMC code with $M_1M_2$ equiprobable messages.
- *KKT.* $E[\imath_{12}\mid x]=D(W_x\|P_Y^*)=\bar C$ on the support, so
  $\operatorname{Var}\imath_{12}=\bar V$.
- *Change of measure.* The bound holds for each of the three wrong-pair types, since the
  independent wrong codewords make each test pass with probability at most
  $e^{-\log M_k-\gamma}$.
- *Individual tests.* These have linear slack. The sum test has the CLT limit
  $\Phi((L_1+L_2)/\sqrt{\bar V})$; when $\bar V=0$ it is deterministic.
- *Sign conventions.* The $\varepsilon>\tfrac12$ case needs $\bar V_\varepsilon=\bar V_{\max}$,
  which is part of the hypothesis.

**5. Coverage proof.**
- Put $p=\Pr[X_1=1]\in[2^{-1/2},1)$ and $q=1/(2p)$, and let $I_1(p),I_2(p)$ be the individual
  mutual informations.
- Then $I_1+I_2-\bar C=I(X_1;X_2\mid Y)>0$. The posterior of $(X_1,X_2)$ given $Y$ is
  proportional to $P_1(x_1)P_2(x_2)W(y\mid x_1\wedge x_2)$. It factorises only if the matrix
  $[W(y\mid x_1\wedge x_2)]$ has rank 1, which fails for $\delta\ne\tfrac12$.
- So the face intervals $(\bar C-I_2(p),I_1(p))$ are non-empty and move continuously in $p$.
- Suppose $r$ lies between two covered points but in no interval. Then the parameter set splits
  into the closed, disjoint, non-empty sets $\{b\le r\}$ and $\{a\ge r\}$, which contradicts
  connectedness. Hence the union is an interval.
- As $p\to1$: $I_1\to0$ and $I_2\to\bar C$, so the left end tends to $0$. By the user swap,
  the union is $(0,\bar C)$.
- The script's table confirms positivity of $I(X_1;X_2\mid Y)$ and the limits for
  $\delta\in\{0,0.1\}$.

**6.**
- $ab=[p(1-q)][q(1-p)]\le(r/2)^2$ by AM–GM, with equality iff $p=q$.
- The crossing argument is valid: $H$ is strictly concave and uniquely maximised at the uniform
  law. Every point with $4ab=r^2$ on the simplex is $\mathrm{Bin}(2,\sqrt a)$, because
  $(\sqrt a+\sqrt b)^2=1$.
- $H(\mathrm{Bin}(2,p))=2h(p)-2p(1-p)$ has $dH/dp=2[\log_2\frac{1+u}{1-u}-u]>0$ for $p<\tfrac12$.

## Verification

Reproduction commands (run from the problem directory; runtimes are about 1 s and 3 s):
- `python3 code/referee_kosut312_check.py` runs Parts A–B. Part A is exact.
- `python3 code/referee_kosut312_check.py fig3.svg` adds Part C. Make `fig3.svg` with
  `pdftocairo -svg -f 27 -l 27 2007.15664v2.pdf fig3.svg`, or use page 21 of the NSF-PAR PDF.
  Part C uses SciPy floating point and is a figure-reading check, not a certificate.
- `python3 code/referee_claims_2_5_check.py` (seed 20261213), floating-point spot checks.

The attempt's own scripts (`adder_mac_dispersion.py` parts 1–2, `coop_tight_examples.py`,
`pair_correlation.py`) reproduce exactly the numbers printed in the attempt.

Out of scope: no Lean (none exists for this problem; `lean_status: pending`). I did not verify
Tan's Props. 11–20 or the corner converse.

**Novelty and paper-worthiness (IEEE T-IT bar).**
- *Claim 4 and the AND example.* Every ingredient is textbook: cooperative converse, KKT, i.i.d.
  threshold decoding. My searches found no prior statement in this form, but it is
  folklore-level. Novelty 2, Significance 2.
- *Claim 6.* This is a short remark; Kosut's figure already uses the value.
- *Claim 7.* After the refutation above, this is a typo report: two misprinted equations with
  correct underlying computations. It is worth at most a courtesy note to the author, not a
  publication.

**Verdict: no manuscript (neither Note nor Full Paper).** The routes the attempt itself names,
a verified replication of Tan's converses or any adder-MAC converse beating wringing, remain
the paper-worthy targets.

## Dead ends

- *Accessing the final typeset IEEE version.* The Crossref AAM link
  `ieeexplore.ieee.org/ielam/...-aam.pdf` returned an HTML page, not the PDF, and the IEEE
  Xplore version is paywalled. I used the NSF-PAR accepted manuscript instead: IEEE T-IT
  running head, same equation numbering as v2, typo present, figure correct.
- Haim–Kochman–Erez, IEEEI 2012 (Kosut's [15]) was not found online. Footnote 9 of Kosut
  asserts that all of [14]–[18] give the same bound for this channel.

## References

- Target attempt: `2026-12-12-claude-opus-5-5-coop-tight-and-adder.md`. Earlier attempt:
  `2026-12-12-codex-new-r1-c.md`. Its Claim 1 is consistent with what I checked; I did not
  check its Claim 2.
- O. Kosut, "A second-order converse bound for the multiple-access channel via wringing
  dependence," *IEEE Trans. Inf. Theory*, vol. 68, no. 6, pp. 3552–3584, Jun. 2022,
  DOI 10.1109/TIT.2022.3151711 (Crossref metadata). Versions read:
  - arXiv:2007.15664v1 (Jul. 2020), Sec. VI-A, eqs. (254)–(270);
  - arXiv:2007.15664v2 (Sep. 2021), Sec. VI-A, eqs. (296)–(312), Fig. 3;
  - accepted manuscript, NSF-PAR `par.nsf.gov/servlets/purl/10358329` (33 pp., created
    2022-01-24), p. 21, eqs. (305)–(312), Fig. 3.
- J. Scarlett, A. Martinez, A. Guillén i Fàbregas, "Second-order rate region of
  constant-composition codes for the multiple-access channel," *IEEE Trans. Inf. Theory*,
  vol. 61, no. 1, pp. 157–172, 2015. I read arXiv:1303.6167v5, labelled "final version (IEEE
  Transactions on Information Theory)": eqs. (12)–(15), (25) and the remarks in §II.
- V. Y. F. Tan, O. Kosut, "On the dispersions of three network information theory problems,"
  *IEEE Trans. Inf. Theory*, vol. 60, no. 2, pp. 881–903, 2014. I read arXiv:1201.3901v3,
  Def. 13, eq. (48).
- V. Y. F. Tan, arXiv:2609.18013v1 (Sep. 2026), (19)–(27), footnote 1 and the AI-use
  disclosure; arXiv:2608.18231v1 (Aug. 2026), (18)–(25).
- E. Haim, Y. Kochman, U. Erez, arXiv:1207.1345 (abstract read: error exponents of linear codes
  on modulo-additive MACs).
- Y. Polyanskiy, H. V. Poor, S. Verdú, *IEEE Trans. Inf. Theory* 56(5), 2010 (DMC converse;
  cited, not re-read).
