---
paper: binary-multiple-descriptions-excess-rate-converse
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
paper_type: note
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Pass-2 (fresh-context adversarial referee) Note on binary symmetric multiple descriptions near the no-excess-rate line: a non-asymptotic multiscale converse G_d(sigma) = O(sqrt(sigma log 1/sigma)) for every central distortion d in [0,1/2), exponent 1/2 via an explicit Zhang-Berger code lifted through a BSC(d), constant kappa = (1-s^2) arsinh 1, and at d = 0 a fully proved local comparison (El Gamal-Cover needs (2K+o(1))Delta^2, Zhang-Berger (K+o(1))Delta^2). Every proof was re-derived independently and found correct; Table II and all constants were recomputed from scratch in interval arithmetic. Pass 2 fixed a false identity F(s,s) = 2s artanh s (correct: 4s artanh s), two false rounded-constant chains in Lemma 8 (statement unaffected), and an outdated description of the Zhang-Berger tightness literature. Lean pending; sqrt(log) gap open; Zhang-Berger 1987 full text still unread. Referee scores 4/3/3/3 (Note)."
next_steps: "(1) Blocking: Lean 4 formalization of every NONE row, or an explicit coordinator decision on the gate. (2) Read the Zhang-Berger 1987 full text (library access or author copy) to exclude a prior local EGC/ZB coefficient computation; if found, recast Theorem 3 as a re-derivation and lower Novelty. (3) Coordinator: fix problems/binary-multiple-descriptions-excess-rate.md (d=0 attainment is El Gamal-Cover 1982 and the converse Berger-Zhang 1983; Wolf-Wyner-Ziv proved only D >= 1/6; the Fu-Yeung 2002 title is 'On the rate-distortion region for multiple descriptions'; update the Brolin-Chen-Liu 2026 status of ZB tightness)."
tags: [multiple-descriptions, binary-source, hamming-distortion, excess-rate, zhang-berger, el-gamal-cover, outer-bound, hypercontractivity, martingale, source-coding]
---

# Peer Review & Editorial Ledger: `binary-multiple-descriptions-excess-rate-converse`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Pass 1 (drafter) and Pass 2 (fresh-context adversarial referee) are complete; see the Pass 2 section below.
- **Preprint category:** Note Preprint, chosen by contribution depth.
  - The paper delivers one focused advance: the stability exponent 1/2 near a classical no-excess line, up to a sqrt(log) factor. It adds a constant refinement and a local comparison of the two classical inner bounds.
  - It does not settle D^bin(R), the first-order constant, or Zhang–Berger (ZB) optimality.
  - The proof architecture is reusable: a multiscale hypercontractivity-ribbon filtration with reciprocal-weight martingale pairing. It is applied here to one problem only.
  - The paper runs to 21 single-column pages, mostly complete proofs. It is still a Note by content.
- **4-Axis IEEE T-IT referee scores.** Pass-2 referee scores (independent): Correctness 4, Novelty 3, Significance 3, Exposition 3; reasons in the Pass 2 section. The Pass-1 drafter self-assessment, which agrees, follows:
  - **Correctness & Rigor: 4/5.** Capped by the Lean gate. Every numbered result has a complete written proof in the paper. Every printed constant and both columns of Table II are interval-certified.
    - The two ingredients the earlier audit flagged as sketch-level are now proved explicitly, at d = 0, by Lemma 9 (local transport inequality, with explicit remainder and no compactness argument) and by the ZB converse in the proof of Theorem 3. These are the local compactness lemma and the ZB coefficient K.
    - The d > 0 analogue is demoted to Remark 2, with numerics only.
  - **Originality & Technical Novelty: 3/5.**
    - The multiscale converse, the exponent 1/2 and the local factor 2 do not appear in any source we could inspect.
    - The arsinh(1) step improves only a constant.
    - At d = 0 the multiscale argument was developed in earlier preliminary work of this program, and the paper says so (Sec. I-C, item 1).
    - The ZB 1987 full text was not inspected, so a local EGC/ZB computation there cannot be excluded.
  - **Significance & Scope: 3/5.**
    - The paper fixes the stability exponent of a 1980 problem for every d, and quantifies the role of the common codeword at first order.
    - The sqrt(log(1/σ)) gap and the first-order constant remain open. If ZB is optimal, the log factor is an artifact.
  - **Clarity, Conciseness & Exposition: 3/5.**
    - The manuscript was rewritten from scratch from the attempt files, which an earlier audit scored 2/5.
    - It has a roadmap (Sec. IV-A), a prior-art table, quantitative positioning, and routine facts in appendices.
    - Remaining weaknesses: it is long for a Note (21 pages), and the proof of Theorem 2 in Sec. V-A is dense.
- **Standalone compliance:** `main.tex` and `references.bib` contain no repository paths, catalog vocabulary, agent or model names, or attempt references. This was checked by grep for "catalog", "attempt", "Lean module", "InfoTheory", "codex", "gemini", "claude" and "REVIEW". The only mention of earlier work is "the starting point of this work".
- **Build check:** `python3 scripts/check_papers.py --compile binary-multiple-descriptions-excess-rate-converse --strict-bib` gives `OK`, with 0 errors and 0 warnings (see the end of this file).

## Strongest Case for Rejection (Mandatory Adversarial Check)

**The case.**
- The main theorem leaves an unexplained sqrt(ln(1/σ)) gap, and Table II shows the converse 4.7–6.6 times above the best code. The 13% gain of Theorem 2 is a constant in front of a factor that is probably an artifact of the method.
- Theorem 3 is a first-order local computation at one central distortion (d = 0).
- The d = 0 case of Theorem 1 was obtained in earlier unpublished work of the same program. The new content is the d > 0 extension (posterior replacement), the constant, and the local comparison. A strict editor could call this an incremental Note.
- Novelty against Zhang–Berger 1987 rests on its abstract, since the full text was inaccessible.

**Why it is not fatal for a Note.**
- No published bound on G_d(σ) that tends to zero at an explicit rate is known to us. The pre-existing outer bounds do not even reach D_*(0) at σ = 0 (Witsenhausen–Wyner give 1/5 < 0.2071).
- Fixing the exponent at 1/2, with a matching-order inner bound, is a clean and quotable statement about a classical problem.
- The method is new in this setting: one dependence budget is shared across geometrically many hypercontractivity scales, with increments paired at reciprocal weights. It explains exactly where the log comes from (Remark 3).
- The local factor 2 is an exact, fully proved first-order statement.
- The paper is candid about every limitation.
- The residual risks are Novelty (3 vs 2) and the unread ZB87 full text. If that text contains the local ZB/EGC coefficients, Theorem 3 should be recast as a re-derivation and the Novelty score lowered.

**Pass-2 referee's own case (independent).**
- *Significance is the weak axis.* The headline converse carries a sqrt(ln(1/σ)) factor that the paper itself suspects is an artifact (if ZB is optimal, G_0(σ) = (1−k+o(1))·sqrt(ln2·σ)). The "exponent 1/2" statement is therefore an exponent statement with a log loss, and the arsinh(1) refinement (Theorem 2) only moves a constant in front of that log. A strict AE could say the first-order question, the one that matters for D^bin, is untouched.
- *Incrementality.* At d = 0, Corollary 1(a) predates this manuscript (the paper says it was "the starting point"); the d > 0 extension is a clean but short addition (one exact linear identity, Lemma 3, plus the joint budget, Lemma 2).
- *Narrowness of Theorem 3.* It is a first-order local computation at one central distortion; the d > 0 version is only numerical (Remark 2).
- *Unverified prior art.* The Zhang–Berger 1987 full text, the obvious place for a local EGC/ZB computation, is still unread.
- *Why not fatal for a Note.* I re-derived every proof and found no mathematical gap. Before this paper no bound on G_d(σ) tending to zero at any explicit rate was known to me or found in the searches below; the method (one dependence budget shared across geometrically many hypercontractivity-ribbon scales, reciprocal-weight pairing) is new in this problem and explains exactly where the log comes from; and the local factor 2 between EGC and ZB is an exact first-order statement that the paper proves in full, including an elementary ZB converse. Novelty 3 and Significance 3 are, in my judgment, the honest scores; neither is ≤ 2.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Numbers as printed in `main.pdf` (`labels.json`). No Lean formalization exists yet.

| Stated result in `main.tex` | Backing proof / certified script | Verdict |
|---|---|---|
| Lemma 1 (divergence facts) | written proof, App. A | NONE (pending Lean) |
| Lemma 2 (joint budget) | written proof | NONE (pending Lean) |
| Lemma 3 (posterior replacement) | written proof; sign identity enumerated in `code/certify_constants.py` | NONE (pending Lean) |
| Lemma 4 (filtration: existence, budget, cell inequality) | written proof + App. B | NONE (pending Lean) |
| Lemma 5 (residual correlation) | written proof | NONE (pending Lean) |
| Lemma 6 (energies) | written proof | NONE (pending Lean) |
| Lemma 7 (transport) | written proof; cubic identity exact in `code/certify_constants.py` | NONE (pending Lean) |
| Proposition 2 (master inequality) | written proof | NONE (pending Lean) |
| Theorem 1 (stability converse) | written proof | NONE (pending Lean) |
| Corollary 1 (explicit forms) | written proof | NONE (pending Lean) |
| Lemma 8 (reflected-product bound) | written proof (re-derived in Pass 2); constants 0.2359, 0.4238, 0.0987, 45.47 and F(s,s)=4s artanh s=κ in `code/certify_constants.py` and independently in `code/referee_pass2_checks.py` [2]–[3] | NONE (pending Lean); constants NUMERIC |
| Theorem 2 (exponent 1/2, constant κ) | written proof | NONE (pending Lean) |
| Proposition 1 (constructions, lifting) | written proof; moments exact in `code/certify_constants.py` | NONE (pending Lean) |
| Lemma 9 (local transport) | written proof; parametrisation identities exact, pointwise inequality enumerated | NONE (pending Lean) |
| Theorem 3 (local EGC vs ZB, d = 0) | written proof | NONE (pending Lean) |
| Table II | `code/certify_constants.py` (mpmath interval, outward rounding); recomputed from scratch in `code/referee_pass2_checks.py` [7] | NUMERIC |
| All printed constants (Sec. II-C, Table I) | `code/certify_constants.py`; `code/referee_pass2_checks.py` [1] | NUMERIC |
| Remark 2 (d > 0 factor 2) | `code/remark_numerics.py` [D], floating point | evidence only (remark, not claimed) |
| Remark 3 (DSBS(s²) sharpness of the per-scale estimate) | exact derivatives (algebraic, in text); global LCE optimality `code/remark_numerics.py` [B], floating point | evidence only (remark, not claimed) |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | What was checked |
|---|---|---|---|
| El Gamal–Kim, *Lecture Notes on NIT* (2010) | arXiv:1001.3404v1, full text of Lecture 14 | local `~/Downloads/1001.3404v1.pdf` | EGC Theorem 1 (with time sharing Q); ZB Theorem 4 (sum-rate form, convexity, U cardinality); no-excess optimality attributed to [Ahlswede85]; the binary d=0 example, where EGC attains (√2−1)/2 and "[Berger–Zhang 1983] showed D_min = (√2−1)/2"; the ZB-vs-EGC point (0, 0.1, 0.1) with sum rates 1.2564 and 1.2057 |
| Zhang–Berger 1987, IEEE T-IT 33(4):502–521 | full published abstract (OpenAlex inverted index, reconstructed verbatim in Pass 2); full text NOT read: closed access per OpenAlex and Semantic Scholar, no repository copy found by web search | https://api.openalex.org/works/doi:10.1109/TIT.1987.1057330 | The no-excess boundary portion is the curve (1/2+D1−2D0)(1/2+D2−2D0) = (1−2D0)²/2, an extension of Witsenhausen's hyperbola bound; the projection at fixed D0 is all D1,D2 ≥ D0 on or above it (so D1+D2 ≥ 2D_*(d) at no excess, by AM–GM); EGC not tight in the excess-rate case, by counterexample. Symmetric point = D_*(d) checked exactly. A local EGC/ZB coefficient computation in the body cannot be excluded. |
| Berger–Zhang 1983, IEEE T-IT 29(6):807–814 | published abstract (OpenAlex, re-read in Pass 2), full text not inspected (closed access); pages 807–814 per Crossref (Semantic Scholar lists 807–813) | DOI 10.1109/TIT.1983.1056759 | Proves that the least common side error at R=1/2, lossless central, is (√2−1)/2, "closing the 007 gap" from 0.200 ≤ d ≤ 0.207. This confirms the converse attribution. |
| Ahlswede 1985, IEEE T-IT 31(6):721–726 | published abstract (OpenAlex); full text NOT read. Pass 2 tried: Semantic Scholar's green-OA link = Bielefeld PUB record 1780426, which serves an Anubis proof-of-work anti-bot page (not bypassed); CiteSeerX record 10.1.1.30.6361 (same title) exists only as a 2013 Wayback snapshot of the summary page, its PDF/PS were never archived | DOI 10.1109/TIT.1985.1057102 | Single-letter characterization of the no-excess region via (old and new) wringing techniques; EGC tight there (also as stated in El Gamal–Kim, Lect. 14) |
| El Gamal–Cover 1982, IEEE T-IT 28(6):851–857 | abstract (OpenAlex) + statement in El Gamal–Kim | DOI 10.1109/TIT.1982.1056588 | Inner bound (3) |
| Witsenhausen–Wyner 1981, BSTJ 60(10):2281–2292 | abstract (OpenAlex) | DOI 10.1002/j.1538-7305.1981.tb00226.x | Converse D ≥ 1/5 at R1=R2=1/2, D0=0 |
| Witsenhausen 1980, BSTJ 59(6):1083–1087 | abstract and bibliographic data | DOI 10.1002/j.1538-7305.1980.tb03048.x | Lossless-central "minimal breakdown degradation" setting; the hyperbola bound is attributed to it in the ZB87 abstract |
| Wolf–Wyner–Ziv 1980, BSTJ 59(8):1417–1426 | bibliographic data (Crossref) only | DOI 10.1002/j.1538-7305.1980.tb03372.x | Cited only for posing the problem (no numerical claim attributed) |
| Ozarow 1980, BSTJ 59(10):1909–1921 | abstract | DOI 10.1002/j.1538-7305.1980.tb03344.x | Gaussian region (EGC tight) |
| Fu–Yeung 2002, IEEE T-IT 48(7):2012–2021 | abstract | DOI 10.1109/TIT.2002.1013140 | EGC tight when a decoder recovers a function losslessly; new outer bound enhancing Witsenhausen–Wyner. Its value near the no-excess line was not checked (cited only as a general outer bound). |
| Song–Shao–Chen 2014, IEEE T-IT 60(12):7547–7567 | bibliographic data (Crossref) | DOI 10.1109/TIT.2014.2360698 | Cited only as a general sum-rate lower bound for symmetric distortion constraints |
| Brolin–Chen–Liu 2026 | arXiv:2612.16425v1 (Dec 10, 2026), full PDF; Pass 2 read the abstract, Sec. I, Sec. IV-F (scope) and Sec. V, and grepped the rest for binary/Hamming/local content | https://arxiv.org/abs/2612.16425v1 | Six-symbol source with lossless central decoding where ZB = operational region and EGC is strictly smaller; computer-assisted ternary example where the single-letter ZB region is NOT tight (gap > 1.22709e-6 nats). No binary-source or excess-rate scaling result. Pass 2 corrected the paper's description of this work (it previously said only that the work 'studies this question'). Unrefereed preprint. |
| Lastras-Montaño–Castelli 2006, IEEE T-IT 52(2):681–695 (DOI 10.1109/TIT.2005.862073) | abstract (OpenAlex); IBM report RC23442 PDF did not download (timeout) | https://api.openalex.org/works/doi:10.1109/TIT.2005.862073 | Universal constant-gap (1.5 / 0.5 bit) outer bound relative to EGC for quadratic distortion. Constant gaps cannot force G_d(σ) → 0; not cited. |
| Zhang–Dumitrescu–Chen–Sun, LDGM-based MD coding for finite-alphabet sources (McMaster author copy) | first pages, author PDF | https://www.ece.mcmaster.ca/~sorina/papers/LDGM%20MDC.pdf | Analytic no-excess-sum-rate distortion region for general binary sources and ZB upper bound at no excess marginal rate; no excess-rate local analysis. Not cited. |
| Zhang–Berger 1995, Venkataramani–Kramer–Goyal 2003 | abstracts | DOIs 10.1109/18.370136, 10.1109/TIT.2003.815767 | Checked for relevance; not cited. ZB95 treats the no-excess *marginal* rate regime, and VKG generalizes ZB to L channels. |

**Searches.** OpenAlex and Crossref title searches; arXiv API search for abstracts containing "multiple description" and "binary" (newest first, 2010–2026); a web search for Zhang–Berger 1987. A prior literature pass recorded in the independent audit used the arXiv API and web searches for "binary multiple descriptions excess rate", "Zhang-Berger region tightness", "multiple description binary symmetric source outer bound" and "hypercontractivity multiple descriptions converse". No quantitative stability bound near the no-excess line and no local EGC/ZB coefficient was found. Pass 2 repeated the search independently (web searches for 'binary multiple descriptions excess rate outer bound', 'Zhang-Berger El Gamal-Cover small excess rate asymptotic slope', 'New results in binary multiple descriptions full text', '"nearly tight" El Gamal Cover binary'; OpenAlex/Semantic Scholar/Crossref metadata for every cited DOI; arXiv API for 2612.16425) and found nothing that anticipates Theorems 1–3. The McMaster thesis PDFs returned by the search are behind an access wall and were not read.

## Provenance (internal; not for the manuscript)

The paper builds on the following unpublished work of this research program (agent attempt files; no human contributors):
- The d = 0 multiscale converse, with the square root split, is in `attempts/binary-multiple-descriptions-excess-rate/2026-12-12-codex-new-r1-b.md`. Its bound is Corollary 1(a) at d = 0, and the paper says so as "the starting point of this work".
- The d > 0 extension, the reflected-product constant and the EGC/ZB factor 2 come from `2026-12-13-gemini-4-neon-audit-and-sharpening.md`.
- The joint budget and the posterior-replacement framework come from `attempts/multiple-descriptions-general/2026-12-03-codex-wave-md.md`.
- The independent audit is `2026-12-14-claude-opus-5-5-referee.md`. It restricted the admissible theorems and supplied the repairs used here. The Wyner-type √2 result was omitted as off-topic.

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 drafter)

- **Mathematical correctness.** Every proof was re-derived and written out.
  - **Order-of-limits repair (Remark 1).** The maximum over Z is kept inside Ψ until γ ↓ 0, so the closed form of Corollary 1(b) is never applied at the approximating parameters.
  - **Coupling between E_L and Z in Theorem 2.** This is resolved differently from the audit's suggestion. Step 1 first proves Z + M_eq = O(σ^{1/4}) using only the trivial bound E_L ≤ T_L. The bound E* on E_L then does not depend on the code's Z, and the remaining Z-term is maximized separately at cost O(√σ).
  - **Budget variable σ'.** In Theorem 2 it is taken as any positive upper bound, which avoids the case σ' = 0.
  - **Local compactness lemma.** The audit's sketch is replaced by Lemma 9, an elementary proof with no compactness argument. It uses two exact transport bounds and complement symmetry, so that u ≤ s/2, and then a third-order KL lower bound near the equilibrium marginals q. The far regime is handled by δ_Y ≤ s/2.
  - **ZB coefficient K at d = 0.** It is proved as a two-sided statement: the explicit fair-common-bit code, and a converse via Lemma 9 plus Cauchy–Schwarz with dual norm 1/(2K) + s² ln2/4 = 1/K.
  - **d > 0 lower bound in Theorem 2.** It uses a new elementary lifting, Proposition 1(c): X = Y_0 ⊕ Bern(d). It loses the factor A_d but is fully proved, so no d > 0 local analysis is needed.
- **Fixed from the audit.**
  - The DSBS integration-by-parts sign is corrected in Remark 3.
  - The "barrier" claim is restated as sharpness of the per-scale estimate only. Global LCE optimality is labeled numerical.
  - The d = 0 attribution is corrected: EGC attains (√2−1)/2, Berger–Zhang 1983 proved the converse, and Witsenhausen–Wyner 1981 gave 1/5 earlier.
- **Omitted.** The √2 Wyner-type result is left out, as instructed. The d > 0 factor 2 is a remark with numerics only.
- **Numerics.**
  - `code/certify_constants.py` ends with CERTIFIED. It covers the exact Q(√2) identities, the polynomial identities, the enumerations, the interval enclosures with outward rounding, and both Table II columns.
  - `code/remark_numerics.py` reproduces the audit's floating-point evidence for Remarks 2 and 3.
- **Standalone and formatting.**
  - The abstract is one paragraph of 243 words, with no math displays and no citations.
  - IEEEkeywords and the `\thanks` metadata are present. The Acknowledgment says that Lean is pending and contains the verbatim Alphabet disclaimer.
  - Every bib entry is cited, and every entry was checked against Crossref or OpenAlex metadata.

### Pass 2 (fresh-context adversarial referee, 2026-12-14)

The referee did not write the paper. Every statement was re-derived by hand from `main.tex` alone, and the numerics were redone in a new script, `code/referee_pass2_checks.py`, which does not import the drafter's code. Its output is in `code/referee_pass2_checks.out` and ends with `ALL OK`.

**Mathematical checks (all PASS unless noted).**
- **Lemma 1.** Taylor bounds for φ, Pinsker for signs, the two binary-divergence bounds, and (d): TV = 2|c|, E_Π t² = c²/V, E_Π|t|³ = |c|³ΣΠ⁻².
- **Lemma 2 (joint budget).** H(M) = n − H(Xⁿ|M), the cross-entropy average h(d′) + (d̄₀ − d′)log((1−d′)/d′) ≤ h(d′), and hence ω + z ≤ σ′ and z ≤ h(d′).
- **Lemma 3 (posterior replacement).** The identity is exact. 1{X≠A}+1{X≠B} = 1 − X(A+B)/2 was checked by enumeration ([5]).
- **Lemma 4.** (b) telescopes correctly. (c) The chain-rule computation for U′ = (U_j, V), the identity I(A;B) − I(A;B|V) = I(A;V) + I(B;V) − I(AB;V), and the ε-test with P(V=1) = ε are correct. Appendix B (lower convex envelope, Carathéodory) is correct.
- **Lemma 5.** Second-order expansion with F = f + g: E h₁² ≥ (1+ρ)² gives ρ ≤ η.
- **Lemma 6.** Abel summation with η_{L+1} = 0. (b): ‖Δm_j‖² = C_{j−1} − C_j + ‖Δz_j‖², and the bound E_L ≤ T_L is re-summed exactly. (c): ⟨m₀, x_L⟩ = 0 and weighted Cauchy–Schwarz.
- **Lemma 7.** The weights kr and 1 − kr, the bound kr|m−y| ≥ kr² − kmy, the cubic identity (checked at 5 points, [4]), and k(1+s)/2 = 1/2.
- **Martingale/posterior step and Pythagorean step (Proposition 2).** x_L = A′E[Y₀|W_L] + E[e|W_L] follows from W_L ⊥ Xⁿ | M. Also ‖(A+B)/2 − k m_L‖² = ‖(A+B)/2‖² − (2k − k²)‖m_L‖² ≤ 1, and k√2 = 1.
- **Theorem 1 and the order of limits.** The bound holds for every L, and T_L ↓ T_δ. Ψ is nondecreasing in σ and jointly continuous in (σ, d) (Berge). The γ ↓ 0 limit is taken with the maximum over Z still inside Ψ (Remark 1). At d = 0 the reference d′ = γ > 0 and z ≤ h(γ) → 0. PASS.
- **Corollary 1.** (a) The maximum over Z is c/(4A_d b₀ δ) and the merge uses Cauchy–Schwarz. (b) Concavity and f′(0) ≤ 0. (c) Follows from (a).
- **Theorem 2, upper bound.**
  - Step 1 gives M_eq + Z ≤ ε₁ = O(σ′^{1/4}) independently of the code, because b₀ < 1/2 is the binding coefficient.
  - In Step 2, the parallelogram identity, ‖m_L − m_j‖² = C_j − C_L + ‖z_L‖² − ‖z_j‖² ≤ η_j + δ + Z, and the Markov weight p_j are correct.
  - Step 3: the index count, (α−1)Ση_j ≤ 1, and the expression for E* were recomputed term by term. E* does not depend on the code's Z, so the E_L–Z coupling is handled correctly.
  - Step 4: the maximum over Z costs O(√σ′). Monotonicity of B_ε on (0, 1/e) handles points with smaller excess.
  - PASS.
- **Lemma 8.** P, Q, t, D(Q₁‖P₁) = 2μ artanh μ, E_Q t = 4μνc/((1−μ²)(1−ν²)), and ln(1+t) ≥ t − t² for t ≥ −1/2 all re-derived. **Two defects found** (below). The statement itself, with constant 46, was true throughout.
- **Proposition 1 and the BSC(d) lifting.**
  - (a) OR law: X fair, side error D, side marginal q + Δ, covariance √2Δ − Δ² (re-derived; also [6]).
  - (b) ZB slice: marginal q − su and covariance su − s²u², using 1/2 − s − q² = 0 and −1 + 4q + 2qs = s. Equal rates are feasible by I(X;UY₁) + I(X;UY₂) ≤ 2I(X;U) + I(X;Y₁Y₂|U) + I(Y₁;Y₂|U).
  - (c) Lifting X = Y₀ ⊕ N: the new X is fair, P(X≠Y₀) = d, and P(X≠Y_j) = d + A_d P(Y₀≠Y_j) = D_*(d) − A_dΔ. The Markov chain X − Y₀ − (U,Y₁,Y₂) gives a sum-rate requirement of exactly 1 − h(d) + I(X;U) + I(Y₁;Y₂|U) ≤ 1 − h(d) + σ, since I(X;U) ≤ I(Y₀;U). The individual-rate constraints hold at equal rates by the same inequality and the Y₁↔Y₂ symmetry. **The rates add correctly; PASS.**
- **Theorem 2, lower bound.** With u = ½√(ln2·σ)(1 − σ^{1/4}), σ(u) ≤ σ for small σ, and G_d is monotone. PASS.
- **Lemma 9.**
  - The 8-case bit inequality ([5]) and the two transport bounds were checked, including s/2 − q + q² = 0 and s/2 − 1/2 + q = 0 (exact; random-point check in [5]).
  - The complement symmetry u ↦ s − u, |u| ≤ 2|c|/s + |t|, √2 δ_Y ≤ c − st + u², and the remainder constant (ln2/s² + 2)/√2 are correct.
  - The near-equilibrium sharpening |c| ≤ (1+η)√(I_r/K) is correct: m_j → q, 2V → q², and 1/K = ln2·q².
  - The far regime uses δ_Y ≤ s/2, which holds because d_Y ≥ 0. PASS.
- **Theorem 3.**
  - ZB converse: 2I(X;U) + I(X;Y₀Y₁Y₂|U) ≥ I(X;U) + 1 − h(D₀′), |t_v| ≤ |τ_v| + d₀(v), and the dual-norm identity 1/(2K) + s²ln2/4 = 1/K (exact). The remainder bound C·E(I_r + t²) ≤ 2C(σ + h(D₀) + D₀) was re-derived.
  - EGC converse: τ_v ≡ 0 because Q ⊥ X, and concavity of h is used. Inverting Δ ≤ (1+η)√(σ/K) + 2Cσ gives σ ≥ (K − o(1))Δ², and likewise for EGC with 2K.
  - The factor 2 in the statement means lim σ_EGC/σ_ZB = 2. It is a first-order local statement at d = 0, and the paper states it that way. PASS.
- **Remarks 2–3.** Correctly labelled as evidence. In Remark 3, I_m′(s) = 0, I_m″(s) = 1 and H_m′(s) = −2 artanh s = −arsinh 1 were re-derived by hand, and the integration-by-parts signs are correct.
- **Floating-point side claim (Sec. I-C).** The "1.33–1.37" ratio was reproduced independently on a grid (1.327–1.373).

**Defects found and fixed in `main.tex`.**
1. **Lemma 8 statement and proof: false identity.** The text read F(±s,±s) = 2s artanh s = κ. In fact 2s artanh s = κ/2, and the correct value is F(s,s) = (1−s²)² artanh(s)/s = 4s artanh s = 2s arsinh 1 = κ. *Fixed* in the statement and the proof, which now shows the computation. The value κ, and everything downstream, was already right.
2. **Lemma 8 proof and Appendix C: false rounded-constant chains.** The text claimed η_j/0.2359 ≤ 1/10 / 0.2359 ≤ 0.4238 and 1/(4·0.0987·0.2359²) ≤ 45.47. Both are false: the values are 0.42391 and 45.516 ([2]). The drafter's script had certified the exact-value forms, ℓ = (1−s−1/10)² and ϖ = (s−1/10)², which give 0.42375 and 45.468. *Fixed:* the text now names ℓ and ϖ, states the bounds in exact-value form, and notes the weaker rounded composition. The conclusions |t| < 1/2 and the constant 46 in Lemma 8 were never affected.
3. **Introduction: outdated literature status.** The text said only that Brolin–Chen–Liu "studies" ZB tightness. Their v1 preprint reports a ZB-tight/EGC-loose six-symbol example and a computer-assisted ternary example in which the single-letter ZB region is not tight. *Fixed:* the paper now says this, notes that the claim is from a preprint and does not concern the binary source, and keeps the statement that tightness for the binary source is open.
4. **Calibration of two claims.**
   - The abstract and the introduction claimed that the per-scale estimate "cannot" remove the log, but global minimality in Remark 3 is only numerical. *Fixed:* "we give evidence that…", plus a parenthetical in Sec. I-C.
   - The abstract's "improves the leading constant by the factor arsinh(1)" did not say relative to what. It now says "relative to a plain correlation estimate". Sec. I-C now also states that Theorem 1 corresponds to the constant 1.
   - The abstract is 248 words (by whitespace split), and the checker passes.

**Attribution checks at d = 0 (PASS).**
- El Gamal–Kim (local arXiv:1001.3404v1, Lect. 14) gives the EGC scheme attaining (√2−1)/2 and credits "[6] = Berger–Zhang 1983" with D_min = (√2−1)/2.
- The Berger–Zhang 1983 abstract confirms the converse and the earlier bound 0.200 ≤ d.
- The previous referee read Witsenhausen–Wyner 1981 in full and confirmed 1/5.
- The Zhang–Berger 1987 abstract confirms that excess rate helps (EGC is not tight) and gives the hyperbola extension.
- The Ahlswede 1985 abstract confirms the single-letter no-excess region.

**BibTeX.** The 10 DOI-bearing entries were checked against Crossref (DOIs resolve; title, authors, journal, volume, issue, pages and month all match). Brolin–Chen–Liu was checked against the arXiv API (v1, 10 Dec 2026). El Gamal–Kim was checked against the local PDF. Every entry is cited. No change was needed.

**Not fixed (out of scope or open).** The sqrt(log) gap. Lean. The Zhang–Berger 1987 full text. The problem-file errors, which are for the coordinator: see `next_steps`.

**Pass-2 scores.**
- **Correctness 4/5.** No mathematical gap was found after an independent re-derivation; the score is capped by the Lean gate. The three defects were presentation errors in constants, with no effect on any theorem.
- **Novelty 3/5.** No prior stability bound or local EGC/ZB coefficient was found. The d = 0 converse predates the paper, and Zhang–Berger 1987 is unread.
- **Significance 3/5.** The paper fixes the exponent of a 1980 problem up to a log factor, but the first-order constant is open.
- **Exposition 3/5.** The paper is clear and honest, but long (21 pp.) and dense in Sec. V-A.
- **Verdict:** Note; `editorial_status` stays `major-update`. The blocking items are Lean and the Zhang–Berger 1987 full text.

## Known Limitations

- The sqrt(ln(1/σ)) gap between Theorems 1–2 and the ZB code is open. Table II ratios range from 4.75 to 6.60.
- The lower bound of Theorem 2 for d > 0 carries the factor A_d = 1−2d. The conjectured sharp ZB coefficient for d > 0 (Remark 2) is not proved.
- Theorem 3 is proved only for d = 0.
- The full texts of ZB87, BZ83 and Ahlswede85 were not inspected (Pass 2 retried through legitimate routes; see the source log).

## Concrete Next Steps

1. (Done 2026-12-14: Pass-2 referee; see above.) A further independent check could target Lean formalization of Lemmas 7–9 first.
2. Inspect the ZB87 full text through a legitimate route (library access or an author copy).
3. Lean 4 formalization, or a coordinator decision on the gate.
4. Coordinator: fix the attribution in `problems/binary-multiple-descriptions-excess-rate.md`. The slug is already registered in `build.py`.

## Build check output (Pass 1)

```
$ python3 scripts/check_papers.py --compile binary-multiple-descriptions-excess-rate-converse --strict-bib
Checked 138 manuscripts: 0 error(s), 0 warning(s).
$ python3 scripts/stamp_paper_dates.py --check      # no complaint for this slug
$ python3 -I code/certify_constants.py               # ... CERTIFIED
```
21 pages; abstract 243 words.

## Build check output (Pass 2)

```
$ python3 scripts/check_papers.py --compile binary-multiple-descriptions-excess-rate-converse --strict-bib
Checked 138 manuscripts: 0 error(s), 0 warning(s).
$ python3 scripts/stamp_paper_dates.py --check      # no complaint for this slug
$ python3 -I code/referee_pass2_checks.py           # ... PASS-2 REFEREE CHECKS: ALL OK
```
21 pages; abstract 248 words.
