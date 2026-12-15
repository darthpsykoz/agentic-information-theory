---
paper: perfect-code-radicals
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: coding-theory
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "The radical bounds sharpen a recent preprint through a squared gap divisibility and a finite exclusion. Independent review repaired a small-parameter estimate and confirmed the finite computation. Formal verification is pending."
next_steps: "Formalize the spectral argument, divisibilities and exponent bounds, check the interface with the finite exclusion, and run independent kernel and publication checks."
tags: [perfect-codes, lloyd-polynomial, abc-triples, coding-theory]
---

# Peer Review & Editorial Ledger for `perfect-code-radicals`

## Editorial Verdict

- **Status** — In review/revision. The requested draft proceeds with Lean pending. No validation is claimed.
- **Preprint category** — Note Preprint. One uniform necessary condition for perfect radius-two codes and an exact finite improvement merit a focused treatment.
- **Correctness & Rigor** — 4/5. The elementary arguments have been checked informally. Only the finite exclusion has an exact computational certificate.
- **Originality & Technical Novelty** — 4/5. The two congruences after normalization and the squared gap factor give quantitative bounds beyond those found in the sources below.
- **Significance & Scope** — 3/5. The improvement applies uniformly even at multiples of two or three. It gives no unconditional nonexistence theorem for the entire remaining class.
- **Clarity, Conciseness & Exposition** — 4/5. The comparison uses the same primitive sum throughout, and the implementation details are in the Appendix.
- **Standalone compliance** — Checked the title, abstract, first page, running title, citations, contact information, AI and pending Lean disclosure, and disclaimer. All five bibliography entries appear in the text.
- **Build check** — Direct Tectonic compilation and `python3 -B scripts/check_papers.py --compile perfect-code-radicals --strict-bib` passed. No undefined citations, references, overfull boxes, or bookmark warnings were detected.

## Strongest Case for Rejection

Sambale already isolates these three integers, proves the prime restrictions, and obtains conditional finiteness. In fact his restrictions alone give a uniform quadratic estimate $c>P^2/120$, as Section I now explains. A larger exponent alone does not rule out a single exceptional primitive sum without additional input. This could warrant rejection if it amounted to optimizing constants in the same argument. The case for a Note rests on different arithmetic information. Normalizing a quadratic identity first gives two small integers controlling complementary prime sets. The further product divisibility with a squared gap factor permits the elimination of the unknown length ratio. An independently reproducible search then yields a unit constant for all radical sizes. These additions still leave a substantial gap to a classification.

## Paper-to-Lean Verification Map

| Stated result in `main.tex` | Backing source or pending work | Verdict |
|---|---|---|
| Section II, spectral and arithmetic reduction | Derive the two integral zeros and the gap divisibility for an arbitrary finite alphabet and an indicator of a perfect partition. No paired statement is present. | NONE |
| Lemma 1 | Formalize the integer quotients, congruences, and divisibility by the product with squared gap factor. | NONE |
| Theorem 1 | Formalize all three ranges, including the zero case and the exact constants 520 and 800. | NONE |
| Proposition 1 | [Exact finite checker](../../attempts/perfect-codes-non-prime-power/code/verify_perfect_audit.py), function `audit()`, with the fixed ranges and filters in Section IV and the Appendix. | NUMERIC |
| Theorem 2 | Formalize the nonvanishing of the quotient and the reduction at exponent 23/11 to the finite proposition. | NONE |

The catalog entry has `lean_status: pending`. There is no frozen Lean proposition for this problem. Any subsequent formalization of these necessary conditions belongs in the manuscript-specific proof area. No result claims to settle the existence question. The comparative literature facts in Table I are external and none is used as an input to a proof.

## Primary-Source Literature Verification Log

| Reference | Version inspected | URL | Locators and comparison |
|---|---|---|---|
| H. F. H. Reuvers | Technische Hogeschool Eindhoven, 1977 PhD thesis, institutional version of record | [Publisher scan](https://pure.tue.nl/ws/portalfiles/portal/2326087/140570.pdf) | Printed p. 31, PDF p. 37, Lemma 3.2.7(c),(e). Read the scanned formula directly. Part (e) is equation (1) rearranged. |
| P.-J. Cazorla García | *Mathematics*, vol. 12, no. 11, article 1642, May 23, 2024, journal HTML | [Published article](https://www.mdpi.com/2227-7390/12/11/1642) | Section 4, Theorem 3, (28)–(29) and final proof of Theorem 1, then Section 5.1 on the fixed-alphabet limitation. The polynomial in Section II here is twice (29). |
| M. A. Bennett | arXiv:2607.27555v1, July 30, 2026, preprint | [Author preprint](https://arxiv.org/pdf/2607.27555) | Theorems 2–5 and Section 2, (1)–(7), Proposition 2.1. Restricted primes for the two roots and the close-pair method. No logarithm bound is imported. |
| B. Sambale | Hexagon 2612.01648v1, December 13, 2026, preprint | [Version 1](https://hexagonmath.org/pdf/2612.01648v1) | Lemma 1, Proposition 3, Corollary 5, Theorem 9 and following discussion, proof of Theorem 12, Theorem 15 and discussion on pp. 10–11. Checked the identical primitive triple, 0.0018 at exponent 3/2 for q at least 10 and 0.046 at exponent 2 in the coprime case. The table conservatively keeps the same lower limit on q. Theorems 18–20 use different cutoffs. |

I searched for “perfect 2-codes” with “Sambale”, “radical”, “abc”, “quality”, “Lloyd”, “Reuvers”, “Bennett”, and “arbitrary alphabets”. I found no later version or published replacement for either 2026 preprint and no match for the normalized congruences, the squared gap divisibility, or the resulting exponents. This is a limited literature check. The preprints serve as comparisons only.

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6, drafting and self-audit)

- **Scope and provenance** — Read the problem and all five attempts and their scripts. The December 12 spectral argument and December 14 arithmetic arguments apply to radius two. Radius-one signed relaxation, parity estimates, and the separate fixed-ratio logarithm search are outside this Note.
- **Proof audit** — A shortest path excludes distances below five. The two shells separate adjacency values, and the tensor denominator yields the gap condition for nonlinear codes. For odd alphabets the product of the two roots has exactly one factor of two. The proof never cancels a factor 13 modulo a root prime. The congruence at k equal to one imposes no restriction from k minus one.
- **Additional sharpening** — The [December 14 audit](../../attempts/perfect-codes-non-prime-power/2026-12-14-codex-audit-and-sharpening.md) gives exponents 9/4 and 25/12. In the draft, $D=9q-(k-1)(k+8)$ equals $(k+8)d^2-(k-1)(k+9)q$. Thus $XY^2$ divides $D$. When $D=0$, $3d/(k-1)$ is integral and the two gcd bounds give $g\le24$. In the remaining small-alphabet range, $P/k<864t$ and $Pk<13800^2t^6\lambda/2$ give the exponent 16/7. The exact comparisons are $432\cdot13800^2=82270080000<40^7$ and $800^7=209715200000000000000<266635235464391245607=23^{15}$. A violation at 23/11 therefore forces the same bound $W<460$ as the earlier calculation. No change to the finite search is needed.
- **Computation** — Ran `python3 -B attempts/perfect-codes-non-prime-power/code/verify_perfect_audit.py`. The successive counts were 129259, 5358779, 16866, 1612, 0. Checked the CRT enumeration for the modulus one and all two-power cases, the direct quotient scan above 100000000, integer square tests, recovery of the quadratic roots, and repeated gcd stripping. The computation contains no floating-point estimates. Its header describes the original application at 25/12. Only the finite proposition receives numerical credit.
- **Presentation** — The abstract is a single paragraph within the word limits. The rendered eight-page PDF separates elementary and computer-assisted statements and discloses pending verification. Only one drafting pass is recorded.

### Round 2 (2026-12-14, GPT-6, independent fresh-context adversarial referee)

- **Proof correction.** The earlier large-alphabet argument used $1620\lambda<9720W^2$ for $k\le2$. From $W>\lambda^2/6$ one gets only $1620\lambda<58320W^2$ without further information. Retaining $X$ repairs the estimate. For $k=1$ no prime at least five divides 9, so $P\le162\lambda<5832W^2$. For $k=2$ the product $Y$ is empty, $X\le5$ and $P\le30<1080W^2$. Both estimates meet the required $11000W^2$ threshold.
- **Spectral and arithmetic audit.** I checked the walk multiplicities, separation of the two shells, tensor denominators and both root identities. The proof uses coverage for the gap. The odd-alphabet valuation follows from $V\mid q^n$ and $q^2rs=2V$. The support of $g$ allows cancellation modulo $X$ even at 13. In $D=(k+8)d^2-(k-1)(k+9)q$, both terms contain $Y^2$ and $X$ is coprime to $Y$. I expanded $9d^2-(k-1)^2(k+9)=kD$ and made the quotient argument for $g\le24$ explicit. In particular the two gcd bounds can be multiplied even when the gcds share primes.
- **Constants.** The scale inequality is strict at $q=6$ because $5(1-1/6)/4=25/24$. For $k\ge3$ in the large range the coefficient is $648\cdot16=10368$. In the remaining range $169j-21h^2<0$ and $h^2+j>0$, including negative $j$. I checked $29(169/3+21)=6728/3<2300$, $414000<26^4$, $36\cdot2300\cdot9=745200<864^2$ and $432\cdot13800^2=82270080000<40^7$. Since $t^7\lambda\le(t\lambda^2)^7$, the last inequality gives the denominator $20\cdot40=800$ at exponent $16/7$. No decimal rounding enters these estimates.
- **Finite reduction.** The factor $qd-3$ for $j=0$ has 3-adic valuation at most one and 2-adic valuation at most three. The exponent difference is $16/7-23/11=15/77$. Raising to the seventh power and comparing $800^7$ with $23^{15}$ gives $P^{1/11}<23$, so $W<460$. I checked both branches of $B_k$, the bounds on $g,h,b$, and all integer endpoints. No exponent appears in the enumeration. The previous checker therefore suffices at $23/11$.
- **Independent computation.** I read and ran the linked checker, including the CRT and quotient scan, with assertions enabled. I independently reproduced the counts 129259, 5358779, 16866, 1612, 0 in a scratch implementation. I stepped $h$ through $g^{-1}$ modulo five, solved $b\equiv\pm h$ separately on prime powers below $k=20000000$ (using modulus $k/2$ when $8\mid k$), and scanned $h^2+kj$ for squares above that threshold. I recovered $r$ via $4r=q(d^2-1)+6-2d$ and used $s=r+d$. The support test used divisibility of $y^{\operatorname{bitlength}(x)}$ by $x$ in place of gcd stripping. Only the linked checker is needed to reproduce the finite proposition.
- **Sources and presentation.** I independently read the four versions listed above, including the scan of Reuvers p. 31, the published Cazorla García equations (28)–(29) and §5.1, Bennett §2 through Proposition 2.1, and Sambale Proposition 3, Corollary 5, Theorem 9, the proof of Theorem 12 and Theorem 15 with its p. 11 comparison. Searches combining “perfect 2-codes”, “abc”, “rad”, “Lloyd”, “Sambale”, “Bennett” and “arbitrary alphabets” yielded no stronger radical comparison. I added the elementary uniform quadratic consequence of the prior restrictions to Section I. I checked all four references in the PDF, the 178-word abstract, disclosure, date, page metadata and absence of internal references. No matching Lean statement or backing proof was present.
- **Independent disposition.** Correctness 4/5 pending formalization, novelty 4/5 for the new congruences and elimination, significance 3/5 for the focused necessary condition, exposition 4/5. The strongest rejection argument above limits the contribution to a prospective Note. Keep the draft in review at `major-update`.

### Round 3 (2026-12-15, GPT-6, editorial revision)

Revised the exposition around the transition from individual alphabets to variable prime divisors, including how recent preprints address the two exceptions in the published small-alphabet calculation. Retained the quadratic estimate implicit in earlier restrictions and explained why normalization before reducing modulo primes improves the exponent. Separated the elementary bounds from the exact exclusion of potential violations of the unit-constant bound. The conclusion identifies prime multiplicities and the residual high-quality sums as open directions. No changes to the technical body, proof scope or verification status.

Added H. W. Lenstra, Jr., [Discrete Mathematics 3 (1972), 125–132, journal scan at Leiden](https://hdl.handle.net/1887/3790), §1, Theorem 1, for Lloyd's integral-root condition over arbitrary alphabets. Verified the DOI and issue in Crossref. Reinspected Reuvers's institutional thesis scan, printed p. 31, Lemma 3.2.7(e), Cazorla García's published HTML, Theorem 1, §§4 and 5.1, Bennett v1, Theorem 3 and §2, and Sambale v1, Theorems 9–10, 12 and 15 with the p. 11 discussion, via the versions linked in the primary-source log. Bennett and Sambale are cited for context only. In particular the connection between the alphabet ranges follows from $94=2\cdot47$ and $166=2\cdot83$.

### Round 4 (2026-12-15, GPT-6, independent fresh-context adversarial referee)

The introduction now includes the preprint's direct computational exclusions through $10^7$ and for largest prime factor at most 19. This sets a more demanding benchmark than the two exceptions in the earlier small-alphabet calculation. I clarified which integer receives the squared prime factors and stated the primitive normalization explicitly in the abstract.

I checked [Lenstra's journal scan](https://hdl.handle.net/1887/3790#page=1), §1, Theorem 1, Reuvers p. 31, Lemma 3.2.7(e), Cazorla García's journal Theorem 1, Bennett v1, Theorem 3 and §2, and Sambale v1, pp. 2–3 and 9–13, especially the proof of Theorem 12, Theorem 15 and its coprime refinement, and Theorems 18–19, at the links above. The computational exclusions are attributed to that preprint. Neither is assumed in the proof.

I checked the two-shell spectral argument, the support of the common divisor, cancellation after division by its square, and the exceptional cases $k=1,2$ and $D=0$. The bound $P^2<432\cdot13800^2 t^7\lambda$ absorbs into $40^7W^7$ since $\lambda\ge1$. The exponent difference $15/77$ yields the strict search cutoff from $800^7<23^{15}$. I reviewed the two enumeration branches and reran the mapped checker with assertions enabled. The counts were 129259, 5358779, 16866, 1612 and 0. Only the finite exclusion remains NUMERIC.

**Strongest Case for Rejection.** The new quality threshold could leave every presently undecided alphabet undecided. Its contribution is a uniform restriction on all surviving parameter sets through a normalized quadratic identity and squared divisibility. This warrants a Note. Correctness 4/5, Novelty 4/5, Significance 3/5, Exposition 4/5. Keep major-update pending formalization.

Tectonic compiled the revised draft with no overfull boxes, unresolved citations or references, or bookmark warnings. All 5 bibliography entries are cited. The manuscript and bibliography contain no internal work logs or file references.

### Exposition Polish (2026-12-15)

Elevated the Abstract, Section I (Introduction), and Section V (Conclusion and Open Problems) to strengthen classical coding-theory motivation, quantitative prior-art positioning (full-width Table I and four-point benchmark analysis), pre-Section II conceptual proof mechanisms, explicit main-contribution summaries, and four sharply scoped open problems, and tightened the plain-language summary in `README.md`. Sections II--IV, the Appendix, `references.bib`, and all theorem/lemma/proposition/equation/table/citation labels in `labels.json` remain unchanged; `editorial_status` and the Paper-to-Lean Verification Map are unchanged pending formalization.

## Known Limitations

The proof needs perfect coverage for the gap condition. The numerical exclusion checks a superset of all possible violations of Theorem 2. It imposes no global cutoff on parameters of codes satisfying that bound. Neither open radius is resolved.

## Concrete Next Steps

1. Formalize the spectral argument, Lemma 1, Theorem 1 and the reduction of Theorem 2 to Proposition 1, including both small values of $k$.
2. Match the formal search domain to the integer checker and require coordinator kernel replay, standard-axiom checks and full publication checks before validation.
