---
paper: affine-deletion-redundancy
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 4
last_reviewed: 2026-12-15
verdict_summary: "Sharp leading redundancy for binary affine codes and a positive-fraction rate separation, independently reviewed with Lean proofs pending."
next_steps: "Formalize the interval, marker, asymptotic and rate arguments before validation."
tags: [affine-codes, deletion-codes, synchronization, redundancy]
---

# Peer Review & Editorial Ledger

## Editorial Verdict

**In review/revision.** Full-Paper Preprint candidate. The matching converse and construction determine a leading constant for a family of error budgets. The converse also answers the affine separation question for binary insertion/deletion correction.

- **Correctness & Rigor** 4/5. The mathematical arguments survived independent review. Formal checks are pending.
- **Originality & Technical Novelty** 5/5 provisionally. Local derivative alignments and odd marker sums permit sharp constants without restricting the offset vector.
- **Significance & Scope** 5/5. The separation holds for an interval of positive constant fractions, and the fixed-count analysis extends into the growing regime.
- **Clarity, Conciseness & Exposition** 4/5. The proof distinguishes equality of summaries from literal marker agreement and tracks their separate costs.
- **Standalone compliance** checked against the templates. Independent AI review and pending formalization disclosed.
- **Build check** Tectonic compiled the PDF. The strict bibliography and compile check passed across 159 manuscripts with 0 errors and 0 warnings. No unresolved references, citations, bookmark warnings or overfull boxes.

## Strongest Case for Rejection

A small-budget marker construction alone might merit a Note. Affine encoders are restrictive, unrestricted redundancy is logarithmic at fixed budget, and this method leaves the constant-fraction affine tradeoff undetermined. The stronger case for a Full Paper is the simultaneous sharp leading constant and strict positive-fraction rate separation sought by Cheng et al. Neither a uniform efficient decoder for growing budgets nor priority over unseen work is claimed.

## Paper-to-Lean Verification Map

| Stated result | Backing declaration or source | Verdict |
|---|---|---|
| Theorem 1, all integer $1\le t\le n$, $s=2t-1$, ceiling bound | Pending interval partition and dimension proof | NONE |
| Lemma 1, $c<s$ implies $\ell\le c+R$ for any interval | Pending derivative, alignment and local rank proof | NONE |
| Theorem 2, $\limsup t^5/n<32/9$, additive error and equivalent | Pending construction, syndrome, path and limit proofs | NONE |
| Theorem 3, $0<\delta<1/2$, both one-sided limits and strict separation | Pending supersequence count, entropy and rate comparison | NONE |
| Unrestricted classical bounds in Section I | Levenshtein, published translation, Lemma 2 and Theorem 1 | CITED |
| Prior linear and affine results in Section I | Abdel-Ghaffar et al., journal abstract and Lemma 3, and Cheng et al., author version | CITED |
| Unrestricted fixed-count comparison | En Gad, preprint only | CITED |

The underlying unrestricted problem has no paired statement yet. The affine results require their own paper proofs. Finite tests provide regression evidence only.

## Primary-Source Literature Verification Log

| Reference | Version inspected | URL | Locators and scope |
|---|---|---|---|
| Abdel-Ghaffar, Ferreira and Cheng | IEEE Trans. Inf. Theory 56(10), Oct. 2010, 5223–5234 | [Author copy](https://www.researchgate.net/publication/224174405_Correcting_Deletions_Using_Linear_and_Cyclic_Codes) | Abstract and lead-in to Lemma 3 on p. 5224 give the one-half ceiling. Some displayed formulas are absent from the HTML text. |
| Cheng, Guruswami, Haeupler and Li | SIAM J. Discrete Math. 37(2), 2023, journal record and abstract | [SIAM](https://epubs.siam.org/doi/abs/10.1137/21M142798X) | Linear rate ceiling and high-rate affine construction. Full journal text unavailable in this check. |
| Same authors | [v4 history](https://arxiv.org/abs/2007.09075), July 21, 2022 | [Author text](https://arxiv.org/html/2007.09075) | Sections 1.3, 8 and 10, Theorems 1.5 and 8.3. Affine encoder is a translated linear image. The stated fraction is written $O(\epsilon^3)$ for fixed gap. Section 10 asks for any separation from unrestricted insdel codes. All locators refer to this version. |
| E. En Gad | [v2 history](https://arxiv.org/abs/2609.19493), October 18, 2026 | [Preprint](https://arxiv.org/html/2609.19493v2) | Theorem 1.1 and Section 1.4. Mixed edits include deletions. The remainder is doubly logarithmic. No dependence on this result. |

## Round-by-Round Review Log

### Round 1 (2026-12-14, GPT-6, drafting and revision)

- Reviewed all four attempts for fixed-t-deletion-code-redundancy, especially the December 14 audit. The substring-hash attempts are independent of the manuscript.
- Checked projection versus supported differences, empty derivative, singleton runs, disjoint paths, empty suffix, zero complete intervals and the direction of the ceiling. Traced both signs of marker shifts, odd group sizes with remainders, top and singleton levels, unequal block widths and endpoint cuts. Recomputed the cancellation $2tL-sL=L$ and threshold $(3\sqrt2/8)^{-2}=32/9$.
- Replayed both earlier inline Python scripts and ran python3 -B attempts/fixed-t-deletion-code-redundancy/code/verify_fixed_t_audit.py. The latter checked 29,210 cosets, 42,910 qualifying intervals, 16,382 alignments, marker polynomials through 49, 452,752 shared-output pairs, 169,736 path patterns and 511 output degrees. The tests do not certify the asymptotics.
- Searched for affine insdel separation, affine redundancy for fixed deletions, and high-rate affine converse results through 2026. No matching claim surfaced in this search. Kept author-version numbering and distinguished the two regimes. The affine result does not determine unrestricted logarithmic coefficients.
- Checked single-paragraph abstract, keywords, citations, metadata and manuscript independence.

### Round 2 (2026-12-14, GPT-6, independent fresh-context referee)

- **Converse.** Recomputed the two annihilator ranks and the prefix-basis argument. At $c=2t-2$ the run count is still at most $t-1$. Singleton runs remove a pair, and the empty derivative gives zero runs. The directed path count includes isolated vertices. Only a strict dimension advantage gives a nonzero supported difference. Made the empty interval and final shortening explicit. The partition works with zero full intervals, empty suffix, $t=1$ and $t=n$. The ceiling follows from integral redundancy.
- **Construction.** Corrected the abstract to specify nonzero self-shifts. A local check by itself does not rule out overlap of two different markers. Checked both signs, zero padding, odd group sums, the two possible remainders in triple merging and the one-level case. Made explicit why ordered disjoint spans charge distinct deletions. Equal summaries force zero displacement in clean groups, leaving at most $6t$ suspect children and finally at most $2t$ suspect singletons. Even cuts at the edges of adjacent payloads enclose a whole marker. The first and last segments are disjoint in steps for one cut. No cut is needed for identical payloads.
- **Constants and limits.** Recomputed $L=1+[t(t+1)-\lfloor t/2\rfloor(\lfloor t/2\rfloor+1)]/2$. The squared coefficient in the occupied fraction is $9/32$. Strict limsup below $32/9$ gives fixed slack. No endpoint equality is asserted. The rounded payload width costs at most $s$ extra checks and $2tL-sL=L$. Verified the floor error, logarithmic terms and both one-sided rate limits. Added the eventual positivity of $t/n$ before using the Bernoulli bound. The target after greedy completion preserves fair independent trials. The mixed insertion/deletion equivalence uses equal input lengths.
- **Sources.** Independently checked all sources above, including the SIAM abstract and author v4, Construction 8.2, Theorems 1.5 and 8.3, and the exact separation question in §10. Used the source's $O(\epsilon^3)$ notation in Table I and added the primary linear-code citation. En Gad v2, Theorem 1.1 has the doubly logarithmic remainder. Searches for affine insdel separation and square-root deletion redundancy found no superseding result. Priority remains provisional.
- **Regression checks.** Reran both Python fences and the audit script with Python 3 and bytecode disabled. All five earlier hash tests passed. Reproduced 12,571 fixed-marker pairs, all three shortened examples and every round 1 audit count including 5,428 valid coset/budget pairs. The finite checks leave the general proofs and all four NONE rows pending formalization.
- **Referee scores.** Correctness 4/5 pending Lean, novelty 5/5, significance 5/5, exposition 4/5. The strongest case for rejection above remains the restriction to affine encoders. The answer to the published authors' separation question and the matching constant across growing budgets justify retaining a Full-Paper Preprint candidate at major-update.

### Round 3 (2026-12-15, GPT-6 editorial revision)

Revised the abstract, introduction and conclusion to compare all three code classes at one deletion, to explain the two uses of the factor $2t-1$, and to separate the finite converse from the asymptotic construction. The discussion identifies the layout constraint and the unresolved affine rate tradeoff. The four pending proof entries, comparison table and technical sections are unchanged. Retain major-update pending formalization.

Added [Levenshtein, published English translation, February 1966](https://nymity.ch/sybilhunting/pdf/Levenshtein1966a.pdf#page=2). Checked Lemma 1 for mixed edits, Lemma 2 equation (3) for the fixed-count logarithmic bounds, and Theorem 1 equations (4)–(5) for the single-deletion equivalent and lower bound. Used the theorem statements because the extracted text omits a weight in the displayed checksum. Reopened the [2010 author copy](https://www.researchgate.net/publication/224174405_Correcting_Deletions_Using_Linear_and_Cyclic_Codes), Theorem 1 and surrounding text, and checked the one-half bound and repetition example against the [SIAM journal abstract](https://epubs.siam.org/doi/abs/10.1137/21M142798X). Verified the fixed-gap notation, boundary and inserted zeros and exact question in [Cheng et al., author v4](https://arxiv.org/html/2007.09075), Theorem 1.5, Construction 8.2 and §10. Rechecked [En Gad v2](https://arxiv.org/html/2609.19493v2), Theorem 1.1 for the alphabet, mixed budget and doubly logarithmic remainder. No argument depends on the preprint.

### Round 4 (2026-12-15, GPT-6 independent fresh-context adversarial review)

- Found an imprecision in the abstract and Section I. Equality of all summaries alone can still leave up to $2t$ differing markers in an aligned pair. Distinguished this stage from the final syndrome on the markers themselves, and restored the full square root in Table I. No change to the construction. Checked the two dimensions in the interval argument, including the empty derivative and singleton runs, and the strict inequality required to leave the diagonal. Recomputed the group counts, cut ordering and the cancellation of $sL$ against $2tL$. The growth threshold is strict. Both one-sided rate estimates give the stated separation only for sufficiently small fixed positive fractions. Reran the Round 1 audit with identical counts.
- Independently reopened the sources at the URLs in Round 3. Checked Levenshtein (1966) Lemmas 1–2 and Theorem 1, (3)–(5), Abdel-Ghaffar et al. (2010) abstract, Cheng et al. author v4 Theorems 1.5 and 8.3, Construction 8.2 and §10, and En Gad v2 Theorem 1.1. The cubic notation follows the author version exactly. The mixed-edit comparison is preprint context only. No internal framing or unreferenced entries found. All four proof entries remain NONE.
- **Strongest Case for Rejection.** A construction occupying order $t^2$ positions per marker has no direct bearing on the optimal rate at positive error fractions, where efficient affine codes were already known. The interval converse works beyond the range of that construction and answers the explicit separation question. Within the smaller range the construction attains the leading constant. Retain the Full-Paper Preprint target at major-update. Correctness 4/5 pending Lean, novelty 5/5, significance 5/5, exposition 4/5.

### Exposition Polish (2026-12-15)

- Elevated the Abstract, Section I (Introduction), and Section VI (Conclusion and Open Problems) to full *IEEE Transactions on Information Theory* exposition standards without modifying any statement, proof, constant, or label in Sections II--V or `references.bib`.
- Added the four-question quantitative prior-art positioning (Section I-A), upgraded Table~\ref{tab:rates} to a full-width comparative table across unrestricted, linear, and affine regimes, added an explicit Main Contributions summary (Section I-B) and Organization paragraph (Section I-C), and expanded Section VI with four sharp open problems aligned with the scope boundaries of Theorems~\ref{th:lower}--\ref{th:gap}.
- Verified zero diff in `labels.json`, zero compiler/hyperref/overfull-hbox warnings, and clean `check_papers.py` / `stamp_paper_dates.py` checks. Retain `major-update` pending Lean 4 formalization.

## Known Limitations

The marker length limits the proved growth range. The rate comparison does not identify the optimal affine rate. Formal verification remains outstanding.

## Concrete Next Steps

1. Formalize each NONE row and replay all dependencies with standard-axiom checks.
2. Have the coordinator independently rerun kernel and publication checks before validation.
