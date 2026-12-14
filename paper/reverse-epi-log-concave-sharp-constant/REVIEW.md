---
paper: reverse-epi-log-concave-sharp-constant
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
paper_type: full-paper
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Sharp one-dimensional reverse EPI N(X+Y) <= 2(N(X)+N(Y)) for independent log-concave X, Y with different laws, equality exactly for opposite one-sided exponentials of equal scale, built on a new Gini-entropy inequality E|X-X'| <= e^{h-1} and a hazard-rate coupling. Pass-2 fresh-context adversarial referee re-derived every proof and found no mathematical gap; it fixed a mis-rounded certified enclosure, a missing-support detail in the rearrangement lemma, an unverifiable remark, and missing prior art (Ball-Nayar-Tkocz 2016, Madiman-Nayar-Tkocz 2021, Fu-Li Thm 1.2). Scores 4/4/4/4 (Correctness capped at 4 only by the Lean gate); recommended Full Paper once the Lean gate is met."
next_steps: "(1) Blocking: Lean 4 formalization of every NONE row (Theorems 1-3, Corollary 1, Propositions 1-3 analytic parts, Lemmas 1-9 and 11), starting with the scalar chain of Section V-D and the Gini-entropy theorem; (2) after Lean, a coordinator kernel re-check and promotion to t-it-ready as a Full Paper; (3) optional, non-blocking: check the published numbering of Li (2018), Melbourne-Tkocz (2021), Madiman-Nayar-Tkocz (2021) and Ball-Nayar-Tkocz (2016) against the journal versions."
tags: [entropy-power-inequality, reverse-epi, log-concave, gini-mean-difference, collision-entropy, laplace-distribution, sharp-constants, entropy-inequalities]
---

# Peer Review & Editorial Ledger: `reverse-epi-log-concave-sharp-constant`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). The verification map records the scalar argument and the equality witness now checked in Lean. The analytic reductions to the scalar inequalities remain open.
- **Preprint category:** Full-Paper Preprint (target). Justification by contribution depth: the paper resolves a problem posed after Bobkov–Madiman (2012) in the one-dimensional case, the sharp constant of the reverse EPI for distinct independent log-concave laws (previous best 2π/e ≈ 2.3115, lower bound 2). It characterizes the extremizers and adds stability. It also introduces two reusable tools: the Gini–entropy inequality with stability term (Theorem 2), and the coupling of Gini mean difference and collision functional of a sum through hazard rates of symmetrized survival functions (Lemmas 7–9). It is not a single-lemma note. If a later referee scores Significance at 3 (the higher-dimensional constants, the i.i.d. constant and the additive two-law form stay open), the Note category would be the fallback.
- **Drafter self-scores (Pass 1 drafter, NOT an independent referee pass):**
  - **Correctness & Rigor:** `4/5`. The proofs are complete in the text, three independent referee reports confirmed the argument, and the certificate is exact. Not 5/5 because nothing is Lean-verified (§1.6).
  - **Originality & Technical Novelty:** `4/5`. Theorem 2 and the hazard-rate coupling appear new (see the novelty search below). The Rényi-2 inequality is credited to Li (2018), and only its equality cases are claimed.
  - **Significance & Scope:** `4/5` (3 defensible). The result is clean and quotable and settles the one-dimensional constant. Scope: dimension one and the squared (entropy-power) form only.
  - **Clarity, Conciseness & Exposition:** `4/5` (self-assessed). The paper was rewritten from scratch with a roadmap (Sec. III-C), an obstruction/ingredient discussion (Sec. I-C) and the certificate and routine facts in appendices. The attempt-file form was scored 2/5 by both referees.
- **Standalone compliance:** `main.tex` and `references.bib` contain no repository paths, agent or model names, or catalog vocabulary (grep checked). The repository is mentioned once, in the closing "Verification" paragraph of Sec. VIII, by pointing to the first-page repository URL.
- **Build check:** see the Verification section below.

## Strongest Case for Rejection (Mandatory Adversarial Check)

The result is one-dimensional and covers only the squared (entropy-power) form. The natural stronger statements remain open: the additive inequality e^{h(X+Y)} ≤ e^{h(X)} + e^{h(Y)} (Han et al., problem (60)), the i.i.d. constant (Fu–Li Conjecture 1.1), the symmetric constant, and all n ≥ 2 constants. The proof is a chain of lossy, tuned estimates: the constant 1/9 in Theorem 2 (numerically about 1.34 is true), the cutoff 9/4, the choice L = (r+2)/3, and the box k = 27/100. It ends in a computer-certified bivariate polynomial inequality, which suggests a method fitted to one constant. The distinct-law one-dimensional question is a natural specialization of Bobkov–Madiman's problem, but no source in the literature states it as a named conjecture. Novelty rests on searches of a fast-moving 2025–2026 preprint literature.

**Why it is not fatal.** The question was genuinely open: the best published constant was 2π/e, the newest preprints (Han et al. Oct 2026; Fu–Li v4 Nov 2026) state the two-law question as open, and neither contains the constant 2 for distinct laws. The answer is sharp, with a complete equality characterization and stability. The tuned constants serve only the final reduction. The two structural ingredients, the Gini–entropy inequality and the hazard-rate coupling, are clean and reusable; the hazard coupling, for example, gives a three-line proof of Li's collision-entropy inequality plus its equality cases. The residual risk is significance (3 vs 4), which decides Full Paper vs Note, not acceptance.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

The entry `InfoTheory.PaperProofs.ReverseEpiLogConcaveSharpConstant` and its `Polynomial`, `Scalar`, `GiniScalar`, and `Sharpness` support modules passed the targeted build and kernel replay. The entry guard checks the standard axioms. Numbers are as printed in `main.pdf` (see `labels.json`).

| Stated result in `main.tex` | Backing proof / certified script | Verdict |
|---|---|---|
| Theorem 1 (sharp reverse EPI, equality) | `ReverseEpiLogConcaveSharpConstant.normalized_ratio_le_two`, `reverse_epi_sharpness_pair`, `opposite_exponential_convolution_pdf` | `WEAKER` (all three normalized scalar branches, the necessary scalar equality conditions, and an actual log-concave opposite-exponential equality pair; the analytic reductions and classification of arbitrary equality pairs remain open in Lean) |
| Corollary 1 (h(X+Y) ≤ max h + log 2) | `ReverseEpiLogConcaveSharpConstant.max_entropy_of_reverse_power` | `WEAKER` (the exact scalar implication, including equality iff the reverse-power bound is tight and the input entropies coincide; the distributional premises remain open in Lean) |
| Theorem 2 (Gini–entropy inequality, stability, equality) | `ReverseEpiLogConcaveSharpConstant.gini_gap_of_gain_loss` | `WEAKER` (the final gain-loss implication with the exact $1/9$ term and strict normalized Gini gap for a nonzero profile; the analytic inputs, rearrangement and equality classification remain open in Lean) |
| Theorem 3 (qualitative L¹ stability) | Sec. VI + Lemma 11 (App. D) | `NONE` |
| Proposition 1 (quantitative near-equality, ε ≤ 1e-4) | `ReverseEpiLogConcaveSharpConstant.normalized_deficit_lower_bound`; constants in `code/scalar_constants_check.py` | `WEAKER` (the exact normalized deficit inequality used in the proof; the three stated near-equality estimates remain open in Lean) + `NUMERIC` (constants) |
| Proposition 2 (collision entropy: inequality and equality cases) | Inequality: Li (2018) Thm 3.3, reproved in the text. Equality: proof in Sec. VII-A; s·T ≤ 1 is now derived in two lines from FMW Thm 2.9 (concavity of log(α∫f^α) at α = 1, 2), with Melbourne–Tkocz Cor. 6.2 cited as the explicit statement | inequality `CITED` + reproved; FMW Thm 2.9 `CITED`; equality `NONE` |
| Proposition 3 (k summands: monotone, ≤ 2π/e, limit, three-summand closed form) | Proof in Sec. VII-B. Upper bound from MNR Thm 1.1 / Cor. 2.3 (`CITED`). Enclosure (2.1192, 2.1193) by `code/three_summand_bound.py` | `NONE` + `CITED` + `NUMERIC` |
| Lemma 1 (basic facts) | App. B; part (ii) is Prékopa (1973) | `NONE` + `CITED` |
| Lemma 2 (rearrangement) | Sec. IV-A | `NONE` |
| Lemma 3 (profile ℓ) | Sec. IV-B | `NONE` |
| Lemma 4 (bookkeeping J, A, D) | Sec. IV-B | `NONE` |
| Lemma 5 (gain/loss) | Sec. IV-C | `NONE` |
| Lemma 6 (Jensen and Laplace-tangent entropy bounds) | Sec. V-A | `NONE` |
| Lemma 7 (sum identities for G and T) | Sec. V-B | `NONE` |
| Lemma 8 (single crossing) | Sec. V-B | `NONE` |
| Lemma 9 (hazard bounds) | Sec. V-B | `NONE` |
| Lemma 10 (polynomial certificate) | `ReverseEpiLogConcaveSharpConstant.scalarPolynomial_bounds`, `scalarPolynomial_pos`, `scalarPolynomial_zero`; independent exact checks in `code/reverse_epi_certificate.py`, `code/referee_certificate.py`, `code/referee2_certificate.py` | `MATCH` (both quantitative bounds, strict positivity away from the origin, and the zero at the origin) |
| Lemma 11 (compactness) | App. D | `NONE` |

Remarks: Remark 1 (constant ≈ 1.34 numerically, a non-certified observation, labelled as such); Remark 2 (independence used only in Lemma 7); Remark 3 (√ε order sharp, closed-form computation in the text); Remark 4 (unbalanced entropy powers, derived in the text from Proposition 1); Remark 5 (quantitative L¹ stability: after Pass 2 it only says such a rate could be obtained and that the √ε order is suggested by Remark 3, explicitly not proved; the unverifiable 805·ε^{1/4} claim was removed); Remark 6 (2.13116 at a = 0.84, labelled non-certified).

### Lean pass on the normalized estimates and sharpness

The scalar theorem takes the Gini and entropy bounds from Sections IV and V as ordinary mathematical hypotheses. The sharpness proof uses the repository's real-line densities, convolution, and entropy power. The log densities of the two standard, oppositely oriented exponentials are concave on their supports, their convolution is Laplace, and their entropy-power ratio is exactly two.

In Appendix C, handle $\varepsilon=0$ before using the strict intermediate bounds. Theorem 1 then supplies the equality pair, for which all three left sides in Proposition 1 vanish. The subsequent strict estimates apply when $\varepsilon>0$.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

Checked on 2026-12-13 by the drafter's literature sub-agent, through arXiv PDFs and abs pages, the Crossref API, an author-hosted published text and the MDPI open-access PDF. No shadow libraries were used.

| Reference | Version inspected | URL | Statements checked |
|---|---|---|---|
| Bobkov–Madiman, JFA 262(7) 2012 | arXiv 1109.5287v1 (only version) | https://arxiv.org/abs/1109.5287 | Thm 1.1, eq. (1.7) (log-concave case, absolute constant, M-position, constant not explicit); Prop. 9.2 |
| Madiman–Melbourne–Xu, IMA Vol. 161 (2017) | arXiv 1604.04225v2 | https://arxiv.org/abs/1604.04225 | §3.4 (iid N(X−Y) ≤ e²N(X); Madiman–Kontoyiannis conjecture N(X−Y) ≤ 4N(X) in 1-D); §3.5.3 (Cover–Zhang restated); Lemma 2.4 (Rényi comparison) |
| Melbourne–Nayar–Roberto, PTRF 194 (2026; online Oct 2025) | published text (author copy) + arXiv 2309.01840v2 | https://perso.pages.math.cnrs.fr/users/cyril.roberto/Articles/Melbourne-Nayar-Roberto.pdf | Thm 1.1 (h ≥ ½ log Var + 1, exponential extremal); Cor. 2.3 (2π/e, **uncorrelated** X, Y). Numbering identical in both versions |
| Marsiglietti–Kostina, Entropy 20(3) 2018, art. 185 | published MDPI PDF | https://www.mdpi.com/1099-4300/20/3/185/pdf | Thm 3 (h ≥ log(2√Var)); Thm 7 (πe/2, uncorrelated) |
| Cover–Zhang, IEEE T-IT 40(4) 1994 | abstract only (paywalled) + restatements in MMX §3.5.3 and Marsiglietti–Kostina eq. (10) | doi:10.1109/18.335945 | max h(X+Y) = h(2X) for identical log-concave marginals, any dependence. No theorem number cited in the paper |
| Fu–Li, arXiv:2510.09206 | v4 (9 Nov 2026) | https://arxiv.org/abs/2510.09206 | Conj. 1.1 (i.i.d.: exponential maximizes h(X+Y) − h(X)); Thm 1.2 (min-entropy, independent); Remark 3.3 (cites Li for Rényi-2) |
| Han–Zhan–Zhou–Zhu, arXiv:2610.15716 | v1 (11 Oct 2026) | https://arxiv.org/abs/2610.15716 | Thm 1 (common law, h(X−X') ≤ h(X) + n log 2); Thm 3 (h_p(aX−bX') ≤ h_p(X) + n log(a+b), 1 ≤ p ≤ ∞); §VIII.A eq. (60) (additive Shannon two-law question, open) |
| J. Li, Studia Math. 242(3) 2018 | arXiv 1704.02634v2 | https://arxiv.org/abs/1704.02634 | Thm 3.3 (C₁(f) convex for log-concave f, symmetry not needed), hence e^{h₂(v·X)} is a norm. Journal numbering not checked |
| Melbourne–Tkocz, IEEE T-IT 67(1) 2021 (published title "Reversal of …") | arXiv 2005.10930v1 | https://arxiv.org/abs/2005.10930 | Thm 6.1; Cor. 6.2 (h_α ≤ h_β + d log(c(α)/c(β)), credited to FMW; gives h ≤ h₂ + 1 − log 2); Conj. 6.1 (Madiman–Kontoyiannis). Published numbering probably VI.1/VI.2; the paper cites no number |
| Fradelizi–Madiman–Wang, Progr. Probab. 71 (2016) | arXiv 1508.04093v2 | https://arxiv.org/abs/1508.04093 | Thm 2.9 (α ↦ αⁿ∫f^α log-concave). The h-vs-h₂ comparison is not stated explicitly there; the paper therefore cites Thm 2.9 together with Melbourne–Tkocz |
| Ball–Nayar–Tkocz, Studia Math. 235(1) 2016 (added in Pass 2) | arXiv 1509.05926v2 (8 Oct 2015); journal metadata via Crossref (doi:10.4064/sm8418-6-2016; Crossref lists online-first pages 1–14, volume/issue/pages 235(1):17–30 from the journal record) | https://arxiv.org/abs/1509.05926 | Conj. 1 (e^{h(<v,X>)} a norm for symmetric log-concave X; equivalently e^{h(X+Y)} ≤ e^{h(X)}+e^{h(Y)} for symmetric log-concave (X,Y) in R²); Thm 1 (true with exponent κ = 1/5); Prop. 1 (constant e); Remark 2 (κ = 1 holds for log-concave (X,Y) with Y ~ tX, t > 0, symmetry not needed). Cited without theorem numbers |
| Madiman–Nayar–Tkocz, IEEE T-IT 67(1) 2021, 81–94 (added in Pass 2) | arXiv 1811.00345v4 (13 Oct 2020); journal metadata via Crossref | https://arxiv.org/abs/1811.00345 | Cor. 18 (arXiv numbering): N(X+Y) ≤ (πe/6)(N(X)+N(Y)) for uncorrelated symmetric log-concave X, Y. Cited without number |
| Prékopa, Acta Sci. Math. 34 (1973) | bibliographic data only (via citing works) | — | Marginals of log-concave functions are log-concave (cited without theorem number) |
| Hardy–Littlewood–Pólya, Inequalities (1952) | not accessed | — | Chebyshev's sum/association inequality, cited without theorem number, with a one-line proof in the text |
| Shannon (1948), Stam (1959), Cover–Thomas (2006) | standard references, bibliographic data | — | EPI background only |

**Novelty search (2026-12-13).** Web searches combined Gini / mean difference / entropy / log-concave / exponential for Theorem 2, and "sharp reverse entropy power inequality one-dimensional log-concave constant 2 independent" for Theorem 1 (2025–2026 included). They found no prior statement of E|X−X'| ≤ e^{h(X)−1} and no prior proof of C₁* = 2 for distinct laws. Related items found but not cited: an SSRN preprint by Kominers on a 9/16 exponent for the Ball–Nayar–Tkocz norm conjecture (centrally symmetric, dependent setting, not vetted); a hexagonmath.org preprint by the same author on the BNT conjecture (centrally symmetric, excludes our extremizers).

## Provenance (internal; names allowed here only)

- **Theorems 1–2, Lemmas 2–10, Theorem 3 sketch:** `attempts/reverse-epi-log-concave-constant/2026-12-13-codex-scheduled.md`, Claims 1–3, and `code/reverse_epi_certificate.py`. The nested-interval distance formula (Lemma 2(b)) comes from `2026-12-12-codex-new-r1-d.md`. The opposite monotone half-line case of `2026-12-12-codex-scheduled.md` is superseded and not used.
- **Repairs from the referee reports** (`2026-12-13-claude-opus-5-5-referee.md`, `…-referee-2.md`):
  - R1: D ≤ 1/2 now comes from the increment bound (Lemma 4). The drafter gives a proof without integration by parts, anchoring at ℓ(1/2).
  - R2: A₀ ≥ B₀ via 9(r² − 2L² + 1) = (7r − 1)(r − 1) and d ≤ 1, in Sec. V-D.
  - R3: Step 4 of the proof of Theorem 1 states that strict monotonicity of Ψ forces s = r/d.
  - R4: the compactness argument is written out in full (App. D): common envelope, mode localization, a.e. selection, log-concavity of the limit via Arzelà–Ascoli on log f_n, convergence of entropies, Gini means and medians.
- **Proposition 1:** Step 4.1 of `2026-12-13-gemini-4-neon-audit-and-extensions.md`, as confirmed by `2026-12-13-claude-opus-5-5-referee-gemini-extensions.md`, rewritten from the deficit inequality (eq. deficit-full) with constants re-derived and checked in `code/scalar_constants_check.py`.
- **Proposition 2:** the equality characterization and hazard proof come from the gemini file (Claim 2). Following referee-3, the inequality is credited to Li (2018) and the h − h₂ comparison to FMW / Melbourne–Tkocz.
- **Proposition 3:** the closed form comes from the gemini file §5.3, and 2.13116 from referee-3. Monotonicity uses a simpler argument than referee-3's: add ηW with W Gaussian and use h(S + ηW) ≥ h(S). Referee-3 used the infimal-convolution lemma, which is not needed.
- **Remarks 4–5:** come from the gemini file §5.2 and Claim 4, presented per referee-3's include/remark/drop table. 805 is quoted only with ε < 5.27e-32, and the trivial 4e8 bound is not quoted.
- **Dropped, per referee-3:** both ℝ^d corollaries (the Shannon sharpness claim is false for d ≥ 2), the k-summand Rényi-2 bound and the Rényi-2 curve. The h − h₂ "4-line Choquet proof" novelty framing is dropped too. The optional Gini-stability proposition (T2, 45/225 constants) is omitted for focus; it can be added as an appendix in revision.
- **Drafter additions:**
  - Corollary 1, including the observation that Y = −X' gives the 1-D Madiman–Kontoyiannis inequality h(X − X') ≤ h(X) + log 2. This case is also covered by Han et al. Thm 1 (preprint), so it is not claimed as new.
  - Table II.
  - The obstruction discussion: the variance route loses a factor of about 1.16 at the extremal pair.

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass-1 drafting agent)

- **Mathematical correctness:** every step re-derived while rewriting.
  - Points checked in detail: the Laplace-tangent bound; the identity (r²+r+1)² = (r+1)²(r²+1) + r²; the sign of ∂F/∂a₂ (needs L ≤ r); t ≤ T_X in both cases x > 0 and x = 0; the deficit identity (eq. deficit); dΨ/dlog σ ≥ 671/816; the Prop. 1 constants (47, 13, 13.77, 2.44, 24.22, 2.31); the three-summand closed form, rederived by hand.
  - No errors found beyond the referee repairs R1–R4, which are applied.
- **Novelty & literature check:** see the log above. Li (2018) is credited for the Rényi-2 inequality. The MNR result needs only uncorrelatedness; independence is used only in Lemma 7 (Remark 2).
- **Standalone & formatting check:** IEEEtran 12pt one-column, `newtxtext`, no amsthm, hyperref metadata, `\markboth` short title, `\thispagestyle{plain}`, `\IEEEPARstart`. Abstract 249 words, no displayed math, citations or refs. IEEEkeywords present. Acknowledgment has the agent/Lean-pending disclosure and the verbatim Alphabet disclaimer. 15 BibTeX entries, all cited.
- **Disagreements with the referee reports:**
  1. Referee-3's monotonicity repair for C*_{1,k} via the infimal-convolution lemma is unnecessary; a two-line Gaussian perturbation argument suffices.
  2. Referee-3 attributes h − h₂ ≤ 1 − log 2 to FMW directly. FMW states only the log-concavity of α ↦ α∫f^α (Thm 2.9), and the explicit comparison is Melbourne–Tkocz Cor. 6.2. The paper cites both.
  3. Referee-1's heuristic σ ≤ G remark is not used. The paper says only that the Gini and variance (MNR) inequalities do not obviously imply each other.

### Round 2 (2026-12-13, Pass-2 fresh-context adversarial referee)

- See the section "Pass 2 — Fresh-Context Adversarial Referee" below.

## Pass 2 — Fresh-Context Adversarial Referee (2026-12-13)

Referee: an independent agent with no part in drafting. It read `main.tex`, `references.bib` and `code/` before the earlier attempt files and referee reports, and formed its verdict from the manuscript and primary sources.

### Per-result verdicts (every proof re-derived line by line)

| Result | Verdict | Notes |
|---|---|---|
| Lemma 1 (basic facts) | correct | (iii) right-derivative computation of p and the three quantile formulas re-derived; (iv) tent bound ∫−log ϑ = 1; (v) Jensen. |
| Lemma 2 (rearrangement) | correct after a wording fix | Nested-interval mean distance a/4 + (b²/12 + δ²)/a re-derived; equality-case S_ℓ/S_r argument checked (uses strict monotonicity of λ). **Fix:** the formula f* = M e^{−ψ} was asserted on all of R but ψ as defined vanishes on x < 0; C now includes x ≥ 0 and ψ = +∞ on (−∞,0). |
| Lemma 3 (profile ℓ) | correct | increments bound, ∫ℓ = 0, ℓ(0+) ≤ 1, formulas for G and T. |
| Lemma 4 (bookkeeping) | correct | J ≥ 0 and D ≥ 0 by Chebyshev; A ≤ 1 − q via ∫_q^1 log((1−q)/(1−u)) = 1 − q; D ≤ 1/2 via the ℓ(1/2)-anchored bound, ∫(2w−1)log w = 1/2. |
| Lemma 5 (gain/loss) | correct | Layer-cake identities; chord bound; (1−q)(e^t − 1) ≤ q − z; the identity 2w − w² − Θ(B) − wΘ'(B) = (w − B)(1 − w − B/3) expanded by hand; w ≤ 3/4 when q ≥ 1/4. |
| Theorem 2 (Gini–entropy) | correct | Both cases re-derived: q < 1/4 gives 1 − G > A/8 > 4A²/9 ≥ x²/9; q ≥ 1/4 with the A ≥ 2/9 and A < 2/9 subcases, (11/9)² < 3/2, 2/27 > 0.27². No boundary gap at q = 1/4 or A = 2/9. Equality via Lemma 2(c). Numerically, the bound held with nonnegative slack on 2,400 random log-concave laws from 13 families. |
| Lemma 6 (entropy bounds) | correct | φ_u'(v) = (v−u)(v−1+u)/v², maximum at v = min{u,1−u} ≤ 1/2, ∫(−log m − 1 + 2m) = log 2 + 1/2; strict maximum gives the Laplace equality case. |
| Lemmas 7–9 (sum identities, single crossing, hazard bounds) | correct | |a+b|+|a−b| = 2 max; T_S = ∫U'V'; single crossing of log W + t/a; a₁ + a₂ = 1/H via −(UV)'; association for a₁ ≤ 1/G_X (α↑, V↓) and T_S ≥ H a₁ a₂ (α, β ↑); U'V' = 0 a.e. beyond β₀. Bounded-support inputs (α → ∞ at the endpoint) are covered. |
| Lemma 10 (certificate) | correct, `NUMERIC` | Own sympy derivation of P from Ψ(r/d) (identity checked symbolically), same bidegree (4,7), quadratic part (8/9, −4/3, 8/9); own decomposition (two near-origin rows + 10 strips in y) has all Bernstein coefficients > 1/100 (min 0.016574…); 3,000 exact rational samples satisfy both quantitative bounds. |
| Theorem 1 (main) | correct | Step 1 identity and log-derivative 2(1 − r³)/(…), 17689/16393, e < 68/25 ⇒ ρ < 1.996. Step 2: L ≤ (r+1)/2 and (r+1)²/2 ≤ r² + 1. Step 3: ∂F/∂a₂ = (L²a₁² − 1)/(a₁+a₂)² ≤ 0 needs La₁ ≤ L/r ≤ 1 (holds); t ≤ T_X in both cases x > 0, x = 0; the deficit rearrangement (eq. deficit) re-derived; dΨ/dlog σ ≥ 671/816; Ψ(r/d) bound with log z ≥ 2(z−1)/(z+1), A₀ ≥ B₀ via (7r−1)(r−1). Step 4 equality and the same-orientation exclusion (h(Gamma(2)) = 1 + γ). No hidden WLOG loss: ρ is symmetric in (X,Y) and dilation invariant; reflection is never used. |
| Corollary 1 | correct | |
| Proposition 1 | correct | All constants re-derived (4.1, 6.15, 2.05, 47, 13, 13.77, 2.44, 24.22 < 25, 2.31, 5ε, 3ε). |
| Theorem 3 + Lemma 11 (compactness) | correct | Envelope: E|Z| ≤ G by median optimality, y₋ with f ≥ 1/20 in [−5,5], y₊ with f ≤ 3/400 in [6,56], slope ≥ log 2/61; mode localization; monotone a.e. selection; Arzelà–Ascoli for log f_n on compacts inside the positivity hull; entropy convergence via |v log v| ≤ (2/e)√v and the Λ*Λ ≤ C'e^{−κ|y|/2} envelope; Gini means and medians pass to the limit. Median-centring of the limit pair re-derived for both signs of a. |
| Proposition 2 | correct; proof made self-contained | Inequality (Li 2018) and equality characterization checked. **Improvement:** s·T ≤ 1 is now derived in two lines from FMW Thm 2.9: φ(α) = log(α∫f^α) concave, φ(1) = 0, φ'(1) = 1 − h, φ(2) = log T. |
| Proposition 3 | correct | Monotonicity via adding ηW needs only h(S + ηW) ≥ h(S) (no continuity of h in η required); the upper bound uses MNR Thm 1.1 and independence; Gamma(k) Stirling expansion; the three-summand density and the closed form 1 + log 4 − (√e/2)E₁(1/2) re-derived by hand (integration by parts). |

**Mathematical gaps remaining open:** none found. The only blocking item is the Lean gate (§1.6).

### Defects found and fixed in Pass 2

1. **Outward-rounding error (App. A, "Other exact computations").** The paper printed the certified enclosure of (16/3)exp(−√e E₁(1/2)) as [2.119257520345, 2.119257520346]. The exact endpoints are 2.11925752034482085… and 2.11925752034482120…, so the printed lower endpoint was *above* the true value. Corrected to [2.119257520344, 2.119257520345] (outward). `code/three_summand_bound.py` printed round-to-nearest endpoints (e.g. `[2.119257520345, 2.119257520345]`); it now prints outward-rounded endpoints, and `code/README.md` was updated. The (2.1192, 2.1193) enclosure in Proposition 3 was always correct.
2. **Table III rounding.** The smallest Bernstein coefficient 8287273992513519/5·10¹⁷ = 0.0165745… was printed as "0.016575…" (rounded up, while "…" signals truncation of a lower bound). Now "0.016574…".
3. **Lemma 2(a) support detail.** f* = M e^{−ψ} was asserted on R, but ψ as defined is 0 on x < 0 where f* = 0. Fixed (see the table above).
4. **Unverifiable remark (Remark 5, "An explicit L¹ rate").** It asserted a bound 805·ε^{1/4} valid for ε < 5.27·10⁻³² from an argument "we know" but do not include. A reader cannot check this, and §1.6 forbids unproved quantitative claims outside clearly labelled remarks. Rewritten without the constants, explicitly as not proved.
5. **Missing prior art.**
   - Ball–Nayar–Tkocz (Studia Math. 2016): the additive form e^{h(X+Y)} ≤ e^{h(X)} + e^{h(Y)} (which implies the constant 2) holds for log-concave (X,Y) with Y ~ tX, t > 0 (their Remark 2), and their conjecture is the symmetric dependent analogue. This is the closest prior two-variable additive result and is cited by Han et al.; it was absent from Section I and Table I. Added (text and Table I row).
   - Madiman–Nayar–Tkocz (IEEE T-IT 2021, Cor. 18 of arXiv v4): πe/6 for symmetric uncorrelated log-concave summands. Added to Section I, Table I and open problem 2.
   - Fu–Li Thm 1.2: the sharp two-law min-entropy analogue (independent, different laws, exponential extremizers). Added to Section I.
6. **Misattribution.** Section I said "Fu and Li conjecture that the exponential law is extremal"; Fu–Li label it "Conjecture 1.1 (Folklore)". Reworded.
7. **Inaccurate outline statement.** Sec. III-C said the Jensen route gives the constant 2 "only when r ≥ 9/4"; it works from r ≈ 2.15. Reworded ("only when r is large (we use it for r ≥ 9/4)"). Also softened "must" to "needs/should" in the obstruction paragraph (a heuristic, not a theorem).

No other defects: no repository leakage (grep), all 17 BibTeX entries cited, unrefereed preprints (Fu–Li, Han et al.) appear as arXiv items and are marked "(preprint)" in Table I.

### Re-run outputs (Pass 2, 2026-12-13)

- `python3 -I reverse_epi_certificate.py`, `referee_certificate.py`, `scalar_constants_check.py`: identical to the recorded outputs (`CERTIFIED`, `ALL SCALAR CHECKS PASSED`).
- `<venv>/bin/python -I referee2_certificate.py` (sympy 1.14.0): `ALL BERNSTEIN COEFFICIENTS POSITIVE: True`.
- `python3 -I three_summand_bound.py` (after the fix): `c3 in [2.119257520344, 2.119257520345] (outward-rounded)`, `CERTIFIED: 2.1192 < c3 < 2.1193`.
- `<venv>/bin/python -I referee3_three_summand.py` (mpmath 1.3.0, 55 s): closed form matches quadrature to 2.7e−51; best a = 0.84, ratio 2.13116461797 (non-certified, labelled as such in the paper).
- **Independent referee checks** (scratch scripts, not added to the paper):
  - Certificate: own sympy derivation of P from Ψ; symbolic identity Ψ(r/d)[log → 2(z−1)/(z+1)] = P/((A₀+B₀)L(r+c)) verified; own 12-piece Bernstein cover, all coefficients > 1/100; 3,000 exact rational samples satisfy Lemma 10's bounds.
  - Main inequality (floating point, FFT convolution on a 2·10⁻³ grid over [−60, 60], NOT certified): 1,200 random pairs from 13 log-concave families (one-sided exponentials of both orientations, uniform, Gaussian, asymmetric Laplace, gamma, truncated exponentials, plateau-exponentials, Weibull, beta, logistic): max ρ = 1.99657 (opposite exponentials of unequal scales). Nelder–Mead in the plateau-exponential and truncated-exponential families converged to ρ = 1.999999 at plateau width → 0, truncation → ∞, equal opposite scales, i.e., to the extremal pair; never above 2 beyond grid error. Opposite exponentials give 1.999998 (grid), same orientation 1.5861 (= e^{2γ}/2).

### Rounding and labelling audit

Every printed numerical bound was checked for direction: ρ < 1.996 (upper, from 1.99583); 671/816, 145/816, 17689/16393 exact; Prop. 1 constants all rounded in the safe direction; (2.1192, 2.1193) correct; App. A enclosure **fixed** (item 1); Table III minima **fixed** (item 2); "0.00144…" and "0.00250…" are truncations of lower bounds (correct). Approximate values ("≈ 2.3115", "≈ 1.586", "≈ 1.73", "about 1.16", "≈ 2.08", "about 1.34", "≈ 2.13116") are presented as approximations, and the two non-certified computations (Remark 1, the k = 3 remark) are labelled as numerical observations.

### Sources checked in Pass 2 (legitimate routes only)

- Li, arXiv 1704.02634v2: Thm 3.3 (C₁(f) convex for log-concave f, "not necessary symmetric"; with Def. 3.3, ρ_{C₁}(v) = N₂(v·X)^{−1/2}, so e^{h₂(v·X)} is a norm). No equality characterization in Li, so Proposition 2's equality case is new as far as we can tell.
- FMW, arXiv 1508.04093v2: Thm 2.9 (α ↦ αⁿ∫f^α log-concave on (0,∞)) and smoothness of G(α) in the proof of Thm 2.3.
- Melbourne–Tkocz, arXiv 2005.10930v1: Cor. 6.2 with α = 1, β = 2 gives h ≤ h₂ + log(e/2); Thm 6.1.
- MNR, arXiv 2309.01840v2: Thm 1.1 and Cor. 2.3 (uncorrelated, 2π/e); journal metadata via Crossref (PTRF 194(3–4):2173–2191, Apr 2026).
- Han–Zhan–Zhou–Zhu, arXiv 2610.15716v1: abstract, Thm 1, Thm 3 (1 ≤ p ≤ ∞), §VIII.A eq. (60) (two-law additive question, open); §I cites BNT and Fu–Li Thm 3.4.
- Fu–Li, arXiv 2510.09206v4 (9 Nov 2026): Conj. 1.1 "(Folklore)", Thm 1.2 (two-law min-entropy), Thm 3.4.
- Ball–Nayar–Tkocz, arXiv 1509.05926v2 and Madiman–Nayar–Tkocz, arXiv 1811.00345v4 (see the log above).
- Crossref metadata for MT21, MNR, Li18, MNT21, Cover–Zhang, Bobkov–Madiman: volume, issue, pages and dates in `references.bib` match.

**Novelty search (Pass 2).** Web searches for the sharp constant 2 for independent log-concave pairs with different laws, for "reverse entropy power inequality" with distinct laws in dimension one (2025–2026), and for Gini mean difference vs. differential entropy inequalities (E|X − X'| ≤ e^{h−1}, h ≥ 1 + log E|X−X'|). No prior statement of either result was found. The closest items are MNR's variance analogue (neither implies the other: the uniform and Gaussian laws have G > σ), arXiv 2601.12414 (SD vs Gini mean difference, no entropy), and the BNT/HZZZ additive results for dilates of one law. The newest preprints (HZZZ Oct 2026, Fu–Li v4 Nov 2026) still pose the two-law question as open.

### Scores (IEEE T-IT bar, 1–5)

- **Correctness & Rigor: 4/5.** No gap found after a full re-derivation, and the certificate was independently reproduced. It is not 5/5 only because §1.6 requires Lean proofs (or certified numerics) for every numbered result, and the analytic results have none. Mathematically I would score it 5.
- **Originality & Novelty: 4/5.** The Gini–entropy inequality with stability term and the hazard-rate coupling of G and T for sums are new tools. The sharp two-law constant, with equality and stability, is new. Not 5: the endgame is a tuned chain (1/9, 9/4, L = (r+2)/3, k = 27/100) closed by a certified bivariate polynomial, rather than a structural argument.
- **Significance & Scope: 4/5.** The paper settles the one-dimensional constant of the Bobkov–Madiman reverse EPI, an explicitly open quantity (2 ≤ C₁* ≤ 2π/e), with full equality cases. Not 5: dimension one, squared (entropy-power) form only; the stronger additive two-law form (HZZZ (60), BNT's conjecture) remains open, and the method gives no route to higher dimensions.
- **Clarity & Exposition: 4/5.** It has a clear roadmap (Sec. III-C) and an obstruction/ingredients discussion, and the certificate, basic facts, Prop. 1 constants and compactness are in appendices. At 26 pages it is long but not padded: each section carries a distinct result. Minor: the stability section (Prop. 1, Thm 3, three remarks) could be trimmed in a later revision.

### Recommendation

**Full Paper** (not Note): it resolves a recognized open constant, adds the equality characterization and stability, and introduces two reusable inequalities. Keep `editorial_status: major-update` until the Lean gate (§1.6) is met; no other blocking item remains. Novelty and Significance are both ≥ 4, so archive-or-delete is not indicated.

### Strongest Case for Rejection

(i) *Prominence.* The two-law, one-dimensional constant is a natural specialization of Bobkov–Madiman, but no source names it as a conjecture. The more prominent questions (the additive form of BNT/HZZZ, the i.i.d. constant, higher dimensions) are untouched. A critic could say the paper answers the easiest well-posed version.
(ii) *Weaker than known special cases in form.* For dilates of one law (BNT Remark 2; HZZZ Thm 3) the stronger additive inequality is known. The paper's squared form for general pairs is therefore weaker in form than those results, though broader in scope.
(iii) *Method.* The proof funnels through tuned, far-from-optimal constants (1/9 vs a numerical 1.34; the cut at 9/4) and ends in a computer-certified polynomial inequality. It may not transfer to the additive form, to Rényi orders, or to k ≥ 3.
(iv) *Verification status.* None of the analytic arguments is formalized. Correctness rests on human-style proofs checked by AI referees and on floating-point experiments.

*Why not fatal.* (i)–(ii): the best published constant for distinct laws was 2π/e, and closing it to the sharp 2 with extremizers and stability is a definitive answer to a clean question. (iii): the two new tools stand on their own (e.g. a three-line proof of Li's h₂ inequality with its equality cases). (iv) is exactly what the Lean gate addresses.

## Known Limitations

- No Lean formalization. This is the blocking item.
- The constants 1/9, 14, 25, 3 and the range ε ≤ 1e-4 are far from optimal. The L¹ stability is only qualitative in the paper.
- The Hardy–Littlewood–Pólya and Prékopa sources were not opened; both are cited only for classical statements, with a one-line proof of Chebyshev's inequality included. The published numbering of Li (2018) and Melbourne–Tkocz (2021) is unchecked; the paper cites Li Thm 3.3 (arXiv numbering) only. The Ball–Nayar–Tkocz and Madiman–Nayar–Tkocz papers (added in Pass 2) are cited without theorem numbers; their volume/page data come from Crossref and the journal record.

## Verification Commands and Outputs (2026-12-13)

Run from `paper/reverse-epi-log-concave-sharp-constant/code/`. Full outputs are recorded in `code/README.md`.

- `python3 -I reverse_epi_certificate.py`: three rows, 170 coefficients, minima 8287273992513519/5·10¹⁷ (≈0.016575), 243/10000 and 8287273992513519/5·10¹⁷; all > 1/100.
- `python3 -I referee_certificate.py`: `CERTIFIED`, triangle min ≈ 0.0014407, 13 boxes min ≈ 0.0025027, quadratic part 8/9, −4/3, 8/9.
- `<venv>/bin/python -I referee2_certificate.py` (sympy 1.14.0): `ALL BERNSTEIN COEFFICIENTS POSITIVE: True` (minimum 0.00882753).
- `python3 -I scalar_constants_check.py`: `ALL SCALAR CHECKS PASSED`.
- `python3 -I three_summand_bound.py`: `c3 in [2.119257520345, 2.119257520345]`, `CERTIFIED: 2.1192 < c3 < 2.1193`.
- `<venv>/bin/python -I referee3_three_summand.py` (mpmath 1.3.0, ~50 s): closed form matches quadrature to 3e−51; best ratio 2.13116461797 at a = 0.84 (not certified).
- `tectonic -X compile main.tex`: 25 pages, 0 errors, 0 undefined references/citations, 0 overfull hboxes, 0 hyperref warnings (only font-substitution notices).
- `python3 scripts/check_papers.py --compile reverse-epi-log-concave-sharp-constant --strict-bib` and `python3 scripts/stamp_paper_dates.py --check`: see the final report of this round (run after this file was written).
- **Pass 2 (2026-12-13), after the fixes:** `tectonic -X compile main.tex`: 26 pages, 0 errors, 0 undefined references/citations, 0 overfull hboxes, 0 hyperref warnings (only font-substitution notices and one underfull box from the URL line in `\thanks`). `python3 scripts/check_papers.py --compile reverse-epi-log-concave-sharp-constant --strict-bib`: 0 errors, 0 warnings (labels.json refreshed). `python3 scripts/stamp_paper_dates.py --check`: clean.
