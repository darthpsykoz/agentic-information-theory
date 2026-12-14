---
paper: reverse-epi-log-concave-sharp-constant
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
paper_type: full-paper
category: entropy-inequalities
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Pass-1 draft of the sharp one-dimensional reverse EPI N(X+Y) <= 2(N(X)+N(Y)) for independent log-concave X, Y with full equality characterization, a new Gini-entropy inequality E|X-X'| <= e^{h-1}, and stability. Three independent referee reports found no mathematical error and the polynomial step is certified in exact arithmetic, but no Lean formalization exists yet, so the manuscript is held at major-update under the Lean gate."
next_steps: "(1) Lean 4 formalization of every NONE row (Theorems 1-3, Corollary 1, Propositions 1-3, Lemmas 1-9, 11), starting with the scalar inequality chain and the Gini-entropy theorem; (2) fresh-context adversarial referee pass on main.tex; (3) optional: check the published numbering of Li (2018), Melbourne-Tkocz (2021) and Cover-Zhang (1994) against the journal versions."
tags: [entropy-power-inequality, reverse-epi, log-concave, gini-mean-difference, collision-entropy, laplace-distribution, sharp-constants, entropy-inequalities]
---

# Peer Review & Editorial Ledger: `reverse-epi-log-concave-sharp-constant`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). The Lean gate is not met: no analytic result has a Lean proof. The polynomial step and the scalar constants are certified in exact rational arithmetic.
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

No Lean module backs this paper yet. Numbers are as printed in `main.pdf` (see `labels.json`).

| Stated result in `main.tex` | Backing proof / certified script | Verdict |
|---|---|---|
| Theorem 1 (sharp reverse EPI, equality) | Proof in Sec. V; uses Lemma 10 | `NONE` (Lean pending) |
| Corollary 1 (h(X+Y) ≤ max h + log 2) | Two-line proof after Theorem 1 | `NONE` |
| Theorem 2 (Gini–entropy inequality, stability, equality) | Sec. IV | `NONE` |
| Theorem 3 (qualitative L¹ stability) | Sec. VI + Lemma 11 (App. D) | `NONE` |
| Proposition 1 (quantitative near-equality, ε ≤ 1e-4) | App. C; constants in `code/scalar_constants_check.py`; uses Lemma 10 bounds | `NONE` (analytic) + `NUMERIC` (constants) |
| Proposition 2 (collision entropy: inequality and equality cases) | Inequality: Li (2018) Thm 3.3, reproved in the text. Equality: proof in Sec. VII-A, using FMW Thm 2.9 (via Melbourne–Tkocz Cor. 6.2) for s·T ≤ 1 | inequality `CITED` + reproved; equality `NONE` |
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
| Lemma 10 (polynomial certificate) | `code/reverse_epi_certificate.py`; independent re-checks `code/referee_certificate.py`, `code/referee2_certificate.py` | `NUMERIC` |
| Lemma 11 (compactness) | App. D | `NONE` |

Remarks: Remark 1 (constant ≈ 1.34 numerically, a non-certified observation, labelled as such); Remark 2 (independence used only in Lemma 7); Remark 3 (√ε order sharp, closed-form computation in the text); Remark 4 (unbalanced entropy powers, derived in the text from Proposition 1); Remark 5 (ε^{1/4} L¹ rate with constant 805, stated only with its true range ε < 5.27e-32 and explicitly not included or proved); Remark 6 (2.13116 at a = 0.84, labelled non-certified).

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

### Round 2 (pending)

- Fresh-context adversarial referee pass required.

## Known Limitations

- No Lean formalization. This is the blocking item.
- The constants 1/9, 14, 25, 3 and the range ε ≤ 1e-4 are far from optimal. The L¹ stability is only qualitative in the paper.
- The Hardy–Littlewood–Pólya and Prékopa sources were not opened; both are cited only for classical statements, with a one-line proof of Chebyshev's inequality included. The published numbering of Li (2018) and Melbourne–Tkocz (2021) is unchecked; the paper cites Li Thm 3.3 (arXiv numbering) only.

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
