---
paper: rll-constrained-high-noise-capacity
editorial_status: major-update
paper_type: full-paper
human_contributors: []
target_venue: "Full-Paper Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Pass-2 fresh-context referee: every theorem, lemma, proposition and corollary re-derived and found correct after minor repairs (entropy-continuity range, a mis-defined statistic in the BEC pair converse, the Doeblin coupling step, a missing lower-bound sentence in Theorem 3, wording in App. D); every printed constant independently re-certified in ball/exact arithmetic; no prior t^{5/3} or second-order high-noise law found. The feedback corollary's qualitative part (C_fb > C near eps = 1) is already implied numerically by Thangaraj's closed-form dual bound, so its new content is the exact order t^{5/3}; the paper now says so. Referee scores 4/4/4/4 (Correctness capped by the pending Lean gate); Full Paper."
next_steps: "(1) Blocking under the Lean gate: Lean 4 formalization of every NONE row, starting with Lemmas 2-4 and the converse of Theorem 1; (2) optional: check theorem numbering of Li-Han (2018), Han-Marcus (2007) and Sabag-Permuter-Pfister (2017) against the published IEEE versions (arXiv versions were read); (3) optional: certify the Remark 3 thresholds and the Thangaraj-bound comparison in ball arithmetic if they are ever promoted from remarks."
tags: [channel-capacity, constrained-coding, run-length-limited, binary-erasure-channel, binary-symmetric-channel, high-noise-asymptotics, markov-inputs, feedback-capacity, finite-state-channels]
---

# Peer Review & Editorial Ledger: `rll-constrained-high-noise-capacity`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Pass 1 (drafting) and Pass 2 (fresh-context adversarial referee, below) are done; the Lean gate is the remaining blocker.
- **Preprint category:** Full-Paper Preprint (target). The decision rests on contribution depth, not page count. The paper gives the first second-order (and first order-of-magnitude) result for the high-noise capacity of a classical constrained channel (Zehavi–Wolf 1988) on both standard channels, with matching converse and achievability and closed-form constants. It adds four cohesive analytical advances:
  - a structural characterization of near-optimal inputs, with a Markov-order lower bound;
  - the exact constant for all memories o(t^{-1/3});
  - an explicit Θ(t^{-1/3})-memory source with O(1/b) excess;
  - the exact order t^{5/3} of the feedback gain near ε = 1 (that some gain exists there is already implied numerically by Thangaraj's closed-form dual bound; see Pass 2).

  The proof architecture is reusable: a pair converse, a Walsh/hypercontractive analysis of cell processes, a return argument for Markov inputs, and Doeblin mixing for marker-renewal sources. A Note would have to drop most of these.
- **4-Axis IEEE T-IT scores.** The Pass-2 independent referee scores are in the Pass 2 section below: **4/4/4/4**, Full Paper. The Pass-1 drafter self-assessment follows for the record.
  - **Correctness & Rigor:** `4/5`. Every proof is written in full and was re-derived by the drafter. Every printed constant is certified (`code/certify_constants.py`). The score is capped at 4 because nothing is Lean-verified (§1.6) and no independent Pass-2 audit has been done.
  - **Originality & Technical Novelty:** `4/5`. No prior source gives a second-order high-noise term, or its order t^{5/3}, for any constrained channel (search below). The pair converse is elementary, but the joint limit (input law depending on t, correlation length t^{-1/3}) and the cell, return and renewal constructions are new.
  - **Significance & Scope:** `4/5`. It settles the high-noise end of a classical open problem on both standard channels, with a crisp structural message: optimal memory ≍ t^{-1/3}, and short memory costs 29–31%. It is limited to an asymptotic regime, and no interior value is obtained.
  - **Clarity, Conciseness & Exposition:** `4/5` (self-assessed). The attempt files were rewritten from scratch. The paper has a roadmap (Sec. I-C), Fig. 1 and Table II, and puts routine mechanics (Lemmas 1, 3, 5, 7, 9, 10 and the App. D rate computations) in appendices. A referee may still find Sec. VI/App. D dense.
- **Standalone compliance:** `main.tex` and `references.bib` were grep-checked. There are no repository paths, agent or model names, catalog vocabulary, or "attempt"/"frozen statement" wording. The repository is named only through the first-page URL and the one-paragraph verification note (Sec. VII-E).
- **Build check:** `python3 scripts/check_papers.py --compile rll-constrained-high-noise-capacity --strict-bib` reports 0 LaTeX errors or warnings, 0 undefined references or citations, and 0 overfull hboxes. The slug is not yet registered in `build.py` `PAPER_PROBLEMS`; the coordinator registers it.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Regime.** All results are asymptotic as t → 0. The paper computes no capacity at any interior parameter. The catalog-style question "is some finite-order Markov input optimal?" is answered only near the noisy endpoint, and Conjecture 1 is unproved.
- **Elementary core.** The converse is a chain-rule / linear-prediction pair bound plus r_k ≥ 1 − 2kd. An editor could call the t^{5/3} law a "bias versus correlation length" optimization that an expert would guess quickly.
- **Remainders.** The achievability remainder t^{11/6} is far from the converse remainder t^2, so the third-order term is open.
- **Incomplete memory curve.** The memory picture has a gap: necessary m ≳ 1.09 t^{-1/3}, sufficient for any fixed fraction of excess only m ≍ b t^{-1/3} with b large. Whether finite b suffices for o(t^{5/3}) is open, and the renewal constants (κ_32(1)) are not claimed optimal.
- **Partly expected feedback corollary.** That feedback helps near ε = 1 is already implied numerically by Thangaraj's closed-form dual bound (found in Pass 2). Its content is the exact order comparison t^2 vs t^{5/3}.
- See also the Pass-2 referee's own Strongest Case for Rejection in the Round-by-Round log.

**Why it is not fatal.** No second-order term was known for any constrained BSC/BEC at high noise. The best prior results stop at the leading term (Pfister) or at fixed-input expansions (Han–Marcus 2007 App. E, Ordentlich 2016), and those are not uniform at alternation. The constants are exact, the converse and achievability match, and the structural results (the triangular-vs-exponential profile dichotomy, the Markov-order threshold Θ(t^{-1/3})) are new qualitative information about optimal inputs. The elementary converse is a strength: it turns into a sharp theorem only together with the nontrivial cell construction and its higher-order Walsh control.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

No Lean formalization exists yet. Numbering is as printed in `main.pdf` (see `labels.json`). Pass 2 re-derived every row by hand and re-certified every NUMERIC item with the independent script `code/referee_certify.py` (output `code/referee_certify.out`, 54/54 PASS).

| Stated result in `main.tex` | Backing proof / certified script | Verdict |
|---|---|---|
| Theorem 1 (c_* t^{5/3} − 7t^2 ≤ C_0 − C ≤ c_* t^{5/3} + K_0 t^{11/6}) | Sec. III, App. A–B; constants `code/certify_constants.py` (b) | `NONE` (pending Lean) + `NUMERIC` (digits of c_*, 2J > c_*) |
| Corollary 1 (feedback gap near ε = 1) | Sec. III-C, using the SPK formula; `code/certify_constants.py` (e) | `NONE` + `CITED` (SPK16 Th. 1) + `NUMERIC` (0.2935) |
| Theorem 2 (structure of near-optimal inputs; Markov order) | Sec. IV | `NONE` |
| Corollary 2 (C − C_m ≥ c_η t^{5/3} for m ≤ (1−η)λ_* s) | Sec. IV; λ_* digits in `code/certify_constants.py` (b) | `NONE` + `NUMERIC` |
| Theorem 3 (short memory, c_s) | Sec. V, Lemmas 6–7, App. C | `NONE` + `NUMERIC` (digits of c_s, c_s − c_*) |
| Proposition 1 (Poisson defects) | Sec. V | `NONE` |
| Theorem 4 (renewal-cell source constant κ_N(λ)) | Sec. VI, App. D (Lemmas 9–10) | `NONE` |
| Corollary 3 (memory budgets: κ_32(1) < 0.3762 / 0.3493; K_1/b; m/s → ∞) | Sec. VI; `code/certify_constants.py` (b), (c) | `NONE` + `NUMERIC` |
| Lemma 1 (stationary reduction) | App. A | `NONE` |
| Lemma 2 (signs and defects) | Sec. II-B | `NONE` |
| Lemma 3 (analytic facts) | App. A; (e) uses Cover–Thomas Th. 17.3.3; (c) closed forms cross-checked in `code/certify_constants.py` (a) | `NONE` + `CITED` |
| Lemma 4 (pair converse) | Sec. II-D | `NONE` |
| Lemma 5 (moments of the cell process) | App. B | `NONE` |
| Lemma 6 (returns to the alternating context) | Sec. V | `NONE` |
| Lemma 7 (first-order inputs) | App. C | `NONE` |
| Lemma 8 (J ≤ J_N < J + 1/(2N+1)) | Sec. VI; cross-check `code/certify_constants.py` (d) | `NONE` + `NUMERIC` (cross-check only) |
| Lemma 9 (renewal source structure) | App. D | `NONE` |
| Lemma 10 (Doeblin mixing) | App. D; coupling step now written out (cf. Levin–Peres Th. 4.9); integer range claims checked exhaustively in `code/referee_certify.py` | `NONE` + `NUMERIC` (range check, N ≤ 60, L ≤ 4000) |
| Remark 3 (b ≈ 20.74 / 20.32; b = 34 optima; b(κ−c_*) → ≈1.6 / 1.5) | `code/numerics_illustrations.py`; reproduced by `code/referee_numerics.py` | numerical, NOT certified, labelled as such |
| Sec. VII-C first-order BEC values | `code/numerics_illustrations.py`; reproduced to all printed digits by `code/referee_numerics.py` | numerical, NOT certified, labelled as such |
| Sec. I-A / III-C: Thangaraj bound gap of order t² near ε = 1 | Pass-2 floating-point evaluation (mpmath, t = 10^{-2}, 10^{-3}, 10^{-4}: (t − U)/t² = 0.899, 0.977, 0.996 bits) | numerical, NOT certified, labelled "numerically" in the text |
| Remarks 1, 2, 4; Conjecture 1 | text | remarks; Remark 2 (HMM states) makes no claim |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

Checked on 2026-12-14 by the drafter and a literature sub-agent, through arXiv, author or publisher PDFs, the Crossref API and zbMATH Open. No shadow libraries were used.

| Reference | Version inspected | URL or local file | Statements checked |
|---|---|---|---|
| Zehavi–Wolf, IEEE T-IT 34(1) 1988 | Crossref record | doi:10.1109/18.2600 | metadata; first-order lower bounds (background only) |
| Shamai–Kofman, IEEE T-Commun 38(5) 1990 | Crossref record | doi:10.1109/26.54971 | metadata (background only) |
| Han–Marcus, AAP 19(3) 2009 | arXiv 0803.3360v3 (published IMS typeset) | https://arxiv.org/abs/0803.3360 | low-noise regime only: C = C(S) + (f−1) ε log(1/ε)-type expansion, Thm 3.2 / Cor 3.3; nothing at high noise |
| Han–Marcus, IEEE T-IT 53(7) 2007 | arXiv cs/0603059v2 (NOT the journal version) | https://arxiv.org/abs/cs/0603059 | §3 Remark 4 and App. E: second derivative at ε = 1/2 for a FIXED Markov chain, H''=−4((π10−π01)/(π10+π01))^2; no uniformity at alternation, no t^{5/3} term |
| Han–Marcus, IEEE T-IT 58(3) 2012 | Crossref record | doi:10.1109/TIT.2011.2173730 | metadata (cited as background) |
| Ordentlich, ISIT 2016 | arXiv 1601.06453v2 + Crossref (pp. 690–694) | local `rll_lit/1601.06453` | Thm 5, Cor 1: very-noisy expansion at fixed q < 1, O(ε^4) remainder not uniform as q → 1; cites Han–Marcus [14, App. E] |
| Pfister, LMS Lect. Note Ser. 385 (2011) 179–222 | arXiv 1001.1214v1; Crossref; zbMATH (series vol.) | local `rll_lit/1001.1214` | Thm 3.6, §4.1–4.2: leading term 8(1−p00)θ²/(2−p00)², sup 2θ² at p00 → 0, carries over to capacity; no second-order term |
| Li–Han, IEEE T-IT 64(1) 2018 | arXiv 1605.02175v1 + author copy (May 3, 2016); numbering of these versions | local `rll_lit/1605.02175`, `lihan_author` | Thm 3.1 / eq. (14), Cor 3.3: C and C^{(n)} share constant and linear terms at ε → 0 (no order gaps); Thm 4.2: series of C^{(1)}; Thm 5.3: feedback increases capacity for ε small enough |
| Sabag–Permuter–Kashyap, IEEE T-IT 62(1) 2016 | arXiv 1503.03359v1 AND published version (author PDF, BGU) | https://www.ee.bgu.ac.il/~haimp/IT_no_repeated_ones_erasure_channel.pdf | Th. 1 formula (used in Corollary 1); no proof of strict feedback gain for all ε; §VIII credits Li–Han for small ε |
| Sabag–Permuter–Pfister, IEEE T-IT 63(3) 2017 | arXiv 1604.01878v1 | https://arxiv.org/abs/1604.01878 | §V-B, Th. 4: restatement and alternative proof of the SPK formula (cited as such) |
| Permuter–Cuff–Van Roy–Weissman, IEEE T-IT 54(7) 2008 | Crossref record | doi:10.1109/TIT.2008.924681 | DP method background |
| Vontobel–Kavčić–Arnold–Loeliger, IEEE T-IT 54(5) 2008 | Crossref record | doi:10.1109/TIT.2008.920243 | background (algorithms) |
| Jacquet–Szpankowski, IEEE T-IT 56(11) 2010 | author PDF (journal text) | cs.purdue.edu/homes/spa/papers/capacity2010.pdf | two authors only (the coordinator brief's "Seroussi" was wrong: he co-authored only the ISIT 2007 version); Thms 5–6, Example 3: low noise, (1,∞) gives ε log(1/ε) first-order term |
| Thangaraj, IEEE T-IT 63(11) 2017 | arXiv 1609.00189v2 | local `rll_lit/1609.00189` | dual Markov-test upper bounds, numerical; no high-noise asymptotics |
| Huleihel–Sabag–Permuter–Kostina, IEEE T-IT 70(1) 2024 | arXiv 2303.18008v2 + Crossref | https://arxiv.org/abs/2303.18008 | upper bound on non-feedback capacity of the constrained BSC (numerical) |
| Wu–Han–Anantharam–Marcus, IEEE T-IT 68(3) 2022 | arXiv 1901.02678v4 + Crossref | https://arxiv.org/abs/1901.02678 | §3.2.1: numerical order-1 vs order-2 gap for the (1,∞) BEC at ε = 0.1 |
| Rameshwar, PhD thesis, IISc 2023 | author PDF | arvindrameshwar.github.io/thesis_arvind_final_submit_11Nov23.pdf | §4.4 first-order lower bounds (numerical) |
| O'Donnell, Analysis of Boolean Functions (2014) | arXiv 2105.10386v1 (book with typo fixes) | https://arxiv.org/abs/2105.10386 | §9.2 (2,4)-hypercontractivity ‖T_{1/√3} f‖_4 ≤ ‖f‖_2 |
| Levin–Peres, Markov Chains and Mixing Times, 2nd ed. (2017) | author PDF | pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf | Th. 4.9 and its proof (minorization ⇒ (1−δ)^{⌊t/r⌋}) |
| Marcus–Roth–Siegel, Handbook of Coding Theory II (1998) | zbMATH record | — | pp. 1635–1764 (background) |
| Cover–Thomas, 2nd ed. (2006) | standard reference | — | Th. 17.3.3 (entropy continuity) |
| **Pass 2 additions (2026-12-14, referee + literature sub-agent)** | | | |
| All 19 DOI'd entries | Crossref API records | `https://api.crossref.org/works/<doi>` | authors, title, venue, volume, issue, pages, month, year: all match |
| Sabag–Permuter–Kashyap 2016 | arXiv 1503.03359v1 | https://arxiv.org/abs/1503.03359 | Th. 1: C_fb = max_{0≤p≤1/2} H_b(p)/(p+1/(1−ε)) bits; the paper's nat form (eq. (11)) and its expansion re-derived |
| Li–Han 2018 | arXiv 1605.02175v1 | https://arxiv.org/abs/1605.02175 | Th. 3.1, Cor. 3.3: C = log λ − (2 log 2/(1+λ²))ε + O(ε²), same form for every C^{(n)}, so C − C^{(m)} = O(ε²) (remainder O(ε²), not O(ε² log)); Th. 5.3 (feedback helps for small ε); Rem. 5.4 (credits Thangaraj) |
| Thangaraj 2017 | arXiv 1609.00189v2 | https://arxiv.org/abs/1609.00189 | Th. 3(1): closed-form dual upper bound on the (1,∞) BEC capacity; Fig. 3 comparison with C_fb. Led to the rewording of Sec. I-A, Table I and Sec. III-C |
| Pfister 2011 | arXiv 1001.1214v1 | https://arxiv.org/abs/1001.1214 | Sec. 4.1–4.2: leading term 8(1−p00)θ²/(2−p00)² + O(θ⁴), capacity carry-over argued; no second-order term |
| Han–Marcus 2009 | arXiv 0803.3360v3 | https://arxiv.org/abs/0803.3360 | Cor. 3.3: low-noise ε log(1/ε) term; Table I row confirmed |
| Ordentlich 2016 | arXiv 1601.06453v2 | https://arxiv.org/abs/1601.06453 | Cor. 1: fixed-q expansion, not uniform as q → 0 |
| Peres–Quas (rare transitions) | arXiv 1012.2086v1 | https://arxiv.org/abs/1012.2086 | fixed noise, rare transitions; no high-noise term; not cited (not needed) |
| Chigansky, BSC with rare transitions | arXiv cs/0602074 | — | WITHDRAWN on arXiv; must not be cited (it is not) |
| Huleihel–Sabag–Permuter–Kostina 2024 | arXiv 2303.18008v2 | https://arxiv.org/abs/2303.18008 | RLL bounds are for the BSC, not the BEC; consistent with how the paper cites it |
| Rameshwar 2023 thesis | author PDF | https://arvindrameshwar.github.io/thesis_arvind_final_submit_11Nov23.pdf | title page: title, IISc Bangalore, July 2023; bib entry correct |

**Novelty search (2026-12-14).** The search covered:
- arXiv API queries: "input-constrained" capacity; RLL noisy capacity; high-noise constrained capacity; no-consecutive-ones; very noisy capacity.
- Semantic Scholar citations of Li–Han 2018, SPK 2016 and Thangaraj 2017 since 2018.
- OpenAlex topical queries.
- Web searches for "5/3", t^{5/3} and (1−2p)^{10/3} phrasing.

No source states a t^{5/3} law, any second-order high-noise term for constrained inputs, the short-memory constant, or a strict feedback gain away from ε ≈ 0 (Pass 2 correction: Thangaraj's closed-form dual bound already implies such a gain numerically; see Pass 2). This is a negative search result, not a proof of absence.

**Pass-2 novelty search (2026-12-14).** arXiv API queries (`"input-constrained" AND "high noise"`, `"very noisy" constrained capacity`, `"hidden Markov" AND "rare transitions"`, `"input-constrained" AND "low SNR"`, `"run-length" AND "low SNR"`, `"5/3" AND capacity AND constrained`, `"finite-state channel" AND "high noise"`, `"noisy constrained"`, `"no-consecutive-ones"`, author queries for Chigansky, Ordentlich, Zuk, Rameshwar, Thangaraj), eight OpenAlex queries and two web searches. Semantic Scholar refused requests (HTTP 429). Nothing found states a t^{5/3} law or any second-order high-noise term for a constrained channel. Read in full: Pfister, Peres–Quas, Han–Marcus 2007/2009, Li–Han, Ordentlich, Thangaraj, Huleihel et al., Rameshwar's thesis.

## Provenance (internal; names allowed here only)

- **Theorem 1:** R1 Claim 1 (`attempts/rll-constrained-noisy-capacity/2026-12-12-codex-new-r1-b.md`), rewritten.
  - The converse is made non-asymptotic: explicit −7t² for t ≤ 1/8, a single choice K = ⌊2s⌋, and a two-case variational argument that needs no a-priori bounds on a.
  - Achievability now has an exact moment computation (Lemma 5(b): M_k = (−1)^k(1−k/L) exactly for k < L, which R1 stated only up to O(1/L)), a spread/close split with explicit constants (Lemma 5(c)), and the hypercontractive cubic bound.
- **Theorem 2:** R1 Claim 2, Markov part only. The drafter simplified the Markov identity to A_{k+2} = (1−q)A_k. The HMM state-count claim was **dropped** (sketch-level per the referee) and survives only as Remark 2, which makes no claim.
- **Theorem 3, Lemmas 6–7, Proposition 1:** S2 (`2026-12-13-codex-scheduled.md`), rewritten. The drafter re-derived the return estimate with its own constants. The BSC first-order bound now uses only the upper bound E[(1−M²)²/(1−tM²)] ≤ 1/(1−t). The first-order a_s value corrects the referee note's 0.52057 to 0.520429... (certified).
- **Theorem 4, Lemmas 8–10, Corollary 3:** S3 (`2026-12-13-codex-scheduled-bec.md`).
  - The mixing lemma is rewritten as an explicit Doeblin minorization: q = 2N+4, L ≥ 8q, ε_N = (8q)^{−(q−1)}/8. The referee had checked it only structurally; S3 used q = 16(N+10).
  - The lower bound in Theorem 4 now comes from Lemma 4.
  - Corollary 3(ii) has an explicit constant K_1 = 247/(12λ_*) + 2λ_*² < 22 (S3 stated only O(1/b)).
  - Sharpened N = 32 constants: 0.3762 / 0.3493, certified (`code/certify_constants.py` (c)). The BSC value is exactly 44273/126750.
- **Corollary 1:** referee sharpening 2, proved in full. The cubic remainder constant is 0.2935: the referee-style value 0.2934 would be false, since ((ln2)²+ln2)/4 = 0.2934000486... (Pass 2: the earlier ledger value 0.29340005 was a rounded, not truncated, figure; the paper prints only the correct bound < 0.2935).
- **Remark 3:** referee sharpening 1 (b ≈ 20.74 / 20.32), numerical only, as instructed.
- **Remark 4:** R1 Claim 3, remark only.
- **Conjecture 1:** S1 Claim 2 (finite exceptional sets) was not included as a claim; the conjecture is weaker and is stated without proof. S1 Claim 1 (low-erasure K_m ε^{2m}) is **excluded**, per instruction.
- **Literature corrections versus the brief:**
  1. The brief attributed the input-constrained BEC feedback formula to "Sabag–Permuter–Pfister 2017". The formula is Sabag–Permuter–Kashyap 2016, Th. 1. SPP 2017 (Th. 4) gives an alternative proof and is cited as such.
  2. Jacquet–Szpankowski 2010 has two authors.
  3. Li–Han show only that all Markov orders agree to O(ε²) at small ε; the paper says so explicitly.
  4. The catalog problem file's statement that SPK "showed that feedback strictly increases capacity for every ε" is not supported by SPK (only Li–Han, for small ε). The paper does not repeat it. (Pass 2 addition: Thangaraj 2017's closed-form dual bound, Th. 3(1) of arXiv 1609.00189v2, lies below C_fb in his Fig. 3 and in our own floating-point evaluation over ε ∈ [0.001, 0.99]; Li–Han Remark 5.4 credits Thangaraj with this.)

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 drafting agent)

- **Mathematical correctness.** Every proof was re-derived while writing. Points checked in detail:
  - Lemma 4 BSC: the (1+Kt) eigenvalue bound and the handling of −2d² terms.
  - The variational case split in Theorem 1, including d = 0 and 2J > c_*.
  - Lemma 5(b): all four cases for k < L, plus k = L and k > L.
  - Lemma 5(c): spread sets use disjoint sign sets once pairwise distance > L.
  - The BEC |M| ≥ 3 bookkeeping.
  - Lemma 6: the good/bad pair count and the window event H.
  - Lemma 10: the range of v and the U_q feasibility.
  - App. D: conditioning on S_{−2K} only lowers the conditional entropy.
- **Defects fixed during drafting:**
  1. The cubic feedback constant was changed 0.2934 → 0.2935 after certification showed 0.2934000486....
  2. The BSC K_1 value was corrected to 20.60....
  3. The first-order optimizer a_s is 0.520429..., not 0.52057.
- **Numerics.** `code/certify_constants.py` certifies every printed constant (256-bit arb, exact rationals). `code/numerics_illustrations.py` reproduces the referee's first-order BEC table and the memory-budget thresholds; it is labelled non-certified in the paper.

### Pass 2 (fresh-context adversarial referee, 2026-12-14, claude-opus-5-5)

The referee did not write the paper. It read `main.tex`, `references.bib`, the problem file and the four attempts plus the earlier referee note, re-derived every numbered result by hand, wrote its own certification code (`code/referee_certify.py`, `code/referee_numerics.py`, written without reading `certify_constants.py`), and ran a separate literature sub-agent.

**Per-result verdicts.**

| Result | Verdict | Notes |
|---|---|---|
| Lemma 1 (stationary reduction) | PASS | Fekete step via a_n = γ_{n−1}; I(X;Y) ≥ I(X;Y∣Θ) − H(Θ); BEC identity H(Y_0∣·) = h(ε) + tH(X_0∣·). |
| Lemma 2 | PASS | |
| Lemma 3 | PASS after repair | (e) stated for δ ≤ 1/2, but the per-atom bound η(∣x−y∣) ≤ η(δ) needs η monotone, i.e. δ ≤ 1/e (η(1/e) > η(1/2)). Restricted to δ ≤ 1/e; every use has δ = O(1/L) or O(d). (a), (d), (f) re-derived (series, ψ expansion, χ² Parseval and the two-sign formula). |
| Lemma 4 (pair converse) | PASS after repair | BEC: the statistic V = (τ, ∗) for τ > K is not a function of Y_{−K}^{−1} (τ is unobserved there). Redefined V = ∗ on {τ > K}; the entropy identity is unchanged. BSC: Σ = (1−t)I + t Cov(Z), λ_max ≤ 1+Kt, (x−d²)² ≥ x² − 2d², all constants re-derived. |
| Theorem 1, converse | PASS | K = ⌊2s⌋, Kt ≤ 2t^{2/3} ≤ 1/2 iff t ≤ 1/8; both cases a ≥ 1/4 and a < 1/4 and d = 0 checked; final constant 4c_*+5 = 6.26 / 6.14 ≤ 7, so **the −7t² bound holds for every t ≤ 1/8** (not only asymptotically). K_0 in the upper bound is existential ("sufficiently small t"); the paper says so and does not claim an explicit value. |
| Lemma 5 | PASS after wording repair | (a), (b) all four window cases, k = L ((1−γ)/(4L)) and k > L re-derived; the k > L sentence said the sign sets overlap when both points are starts, which is false (they are disjoint even then); rewritten. (c) spread/close split verified: spread sets factorize given θ, count L(2n/L)^j/j!, Σ_{j≥3}x^j/j! ≤ x³ for x ≤ 1/2, close sets ≤ nL(ct)²((1+ct)^n − 1) ≤ 2c³n²Lt³. |
| Theorem 1, achievability | PASS | BSC: Λ_n ≤ ½Q_1 + ½Q_1^{1/2}Q_3, hypercontractive ‖f‖_4² ≤ Σ3^{∣S∣}f̂², every remainder is O(t^{11/6}) (largest ρ_1/n = 2nLt³). BEC: singleton/pair/≥3 split, atomwise d_L/2 pair comparison, Riemann bound Σ D(m/L) ≤ LJ; remainders t² ln L, nt²/L², nt³L. Block separation (C_0+Λ_n)/(n+1) and C_0 ≤ t. |
| Corollary 1 (feedback) | PASS; framing corrected | SPK Th. 1 formula confirmed (arXiv 1503.03359v1, bits). Expansion re-derived: h(1/2−x) ≤ ln2 − 2x², 1/(1+y) ≤ 1−y+y², max_x{tx ln2 − (2−t)x²} ≤ t²(ln2)²/4. Constant ((ln2)²+ln2)/4 = 0.2934000486... < 0.2935, and it enters with a minus sign in a lower bound, so rounding up is the correct direction. **Prior-art defect:** the text said C_fb > C "had been established only for small ε". Thangaraj's closed-form dual upper bound (Th. 3(1)) lies below C_fb in his Fig. 3; our own evaluation gives (t − U)/t² → 1 bit vs (t − C_fb)/t² → 1/2 bit, so it already implies C_fb > C near ε = 1 (numerically). Sec. I-A, Table I and Sec. III-C were rewritten: the new content of Corollary 1 is the exact order t^{5/3} and constant c_* of the gain, and the fact that the best closed-form dual bound has a gap of order t² only. |
| Theorem 2 | PASS after minor repair | (a) g'' ≥ 1; (b) uniform e_k argument (now states ℓ ≥ 1, δ ≤ 1 so the window stays inside (B+1)s); (c) A_{k+2} = (1−q)A_k for k ≥ m−1 and the affine contradiction (x_2−x_1)²/4 > 0 re-derived. |
| Corollary 2 | PASS | negation/sequence argument; m now explicitly ≥ 1 (C_0 denotes the unconstrained capacity). |
| Lemma 6 (returns) | PASS | β ≤ (m−1)d, P(A) ≥ (1+d)/2 − β ≥ 3/8, q ≤ 8d/3; cycles i.i.d. by strong Markov; on E_0 ∩ H the parity equals Π_{i<l}ξ_i because δ_i = 0 forces the defect-free length-2 cycle; pair counting gives ∣V−l∣ ≤ (#bad pairs) + 1, so the stated E bound 2 + (l+1)(β+d) holds with room. |
| Lemma 7 | PASS | BEC exact nearest-revelation formula, I_k ≤ α^{2k}, atomwise d/2 comparison; BSC Bayes update, innovation variance t(1−M²)²/(1−tM²) re-derived, M_{i+1} − d = −α(M_i^+ − d), V(1−α²) = α²E(M^+−M)². |
| Theorem 3 | PASS after repair | Lower bound re-derived (error terms O_B(√(m/s)), b ≤ 2a, b = 0 excluded). **Gap:** the statement claims the first-order input has loss t^{5/3}(g_s(a)+o(1)) (two-sided), but only the upper bound (Lemma 7) was proved. Added the lower bound: for that chain A = 0, u = 1, b = 2a, and the same chain of inequalities gives liminf ≥ g_s(a). |
| Proposition 1 | PASS after clarification | the squeeze sq → 2a_s and P(A) → 1/2 now stated explicitly (the earlier text cited only the upper bound on P(A)). |
| Theorem 4, Lemma 9 | PASS | legality and uniqueness of 0000; ρ ≥ i − M − 2; defects per block (N+7)/2; g_L formula and f_N limit; raw-sign coupling, δ_L. |
| Lemma 8 | PASS | convexity bound; BEC ∫(x/2)(ln3 − ln x) = ln3/4 + 1/8 < 1/2 (certified). |
| Corollary 3 | PASS | (i) 33L + 12 ≤ 34s for s ≥ 12; κ_32(1) re-certified by a route avoiding Φ_D; BSC exactly 44273/126750. (ii) A_N − ½ = 13/(2(2N+1)), A_N + ½ ≤ 19/6, 2N+1 ≥ b/(2λ_*), K_1 = 21.26.../20.60... < 22. |
| Lemma 10 (Doeblin) | PASS after repair | v-range, the restricted-U count 2w ≥ L/(8q), U_q ∈ [L/8, 7L/8], probability ≥ (8q)^{−(q−1)}/(4L), T ≤ q(M+L) all re-derived and the integer claims checked exhaustively (N ≤ 60, every admissible L ≤ 4000). **Defect:** the proof cited the Levin–Peres Th. 4.9 proof "where the minorizing law may be any fixed law", but that proof's algebra uses ΠP = Π and does not apply verbatim to a non-stationary ν. Replaced by the explicit Doeblin coupling (three sentences). The ε_N sentence was also tidied. |
| App. D rate computation | PASS after wording repair | BEC: deficits O(L^{−5}) corrected to O(L^{−5} ln L) (entropy continuity); harmless. BSC prediction bound: G = p·E[Z_0∣W,ς] Walsh coefficients, p ≥ (1−√t)^{2K} = 1 − o(1), degree-≥2 mass ≤ 4K²t², mixing bounds for degree 0/1 — all correct. The sentence listing "t^{1/3}" among terms that are o(t^{2/3}) was false as written (it referred to the t²/5 remainder, which is o(t^{5/3})); rewritten. |
| Remarks 1–4, Conjecture 1 | PASS | Remark 4 (dual) re-derived as a remark; Remark 2 makes no claim. |

**BSC reduction to a quadratic functional (checked as requested).** The converse uses the exact inequality E D(Ŷ) ≥ ½E Ŷ² plus a linear projection; the achievability uses (1+x)ln(1+x) ≤ x + x²/2 + ∣x∣³/2 with (2,4)-hypercontractivity for the cubic term, and Lemma 7/App. D use D(u) ≤ u²/2 + u⁴/5. All error terms are explicit; there is no Gaussian approximation step.

**Independent numerics.** `code/referee_certify.py`: 54/54 ball/exact checks PASS (every truncated digit in Tables I–II and the text, 2J − c_*, 4c_*+5 ≤ 7, K_1, κ_32(1) both channels, ((ln2)²+ln2)/4 < 0.2935, ln3/4 + 1/8 < 1/2, Lemma 8 for eight N, Lemma 10 integer ranges). `code/referee_numerics.py` reproduces every non-certified value (Sec. VII-C: 0.37594 ... 0.40553; Remark 3: 20.740 / 20.315, 0.3676 at N = 29, 0.3358 at N = 27); it showed the limit of b(κ − c_*) is ≈ 1.6 for the BEC but ≈ 1.53 for the BSC, so Remark 3 now says "1.6 (BEC) and 1.5 (BSC)". Abstract: "lose exactly 0.406270 t^{5/3}" changed to "lose asymptotically" (the statement is asymptotic and the digits are truncated).

**Bibliography.** All entries verified against Crossref/primary sources (see log); no withdrawn preprints; every entry cited; `--strict-bib` clean.

**Referee scores (independent).**
- **Correctness & Rigor: 4/5.** All proofs check out after the repairs above, none of which changed a statement except the domain of Lemma 3(e). Capped at 4 by the Lean gate.
- **Originality & Technical Novelty: 4/5.** No prior second-order or t^{5/3} high-noise result was found in a broader search than Pass 1. The joint limit and the cell/return/renewal constructions are new; the pair converse is elementary.
- **Significance & Scope: 4/5 (borderline 3–4).** Exact second-order asymptotics plus a structural memory threshold Θ(t^{-1/3}) for a classical constrained channel on both standard noise models. Lowered from what the Pass-1 text implied on one point: the qualitative feedback statement is not new.
- **Clarity & Exposition: 4/5.** Clear roadmap and tables; Sec. VI and App. D remain dense.
- **Decision:** Full Paper (all axes ≥ 4, and the contribution is several cohesive theorems, not a single bound). `editorial_status: major-update` until the Lean gate.

**Strongest Case for Rejection (Pass 2).** (i) The regime is a single asymptotic corner; nothing is said about interior capacities or about the open question of finite-order optimality there. (ii) The converse is an elementary pair bound, and the t^{5/3} law follows from a bias-versus-correlation-length optimization that an expert could guess; the depth lies in the achievability and memory results. (iii) The feedback corollary was presented as establishing a strict gain that Thangaraj's closed-form bound already implies numerically; after rewording, its content is the order t^{5/3}. (iv) Remainders t^2 vs t^{11/6} leave the third-order term open, and the memory curve between λ_* s and large b·s is not determined. (v) Nothing is Lean-verified. Why not fatal: (i)–(ii) are the usual limits of an asymptotic paper, and no prior source gives even the order of the second term; the structural results (triangular versus exponential profile, the Θ(t^{-1/3}) memory threshold, the exact short-memory constant) are new qualitative information; (iii) is fixed in the text; (v) is the standard gate, not a mathematical flaw.

## Known Limitations

- Lean formalization: none yet (gate).
- The achievability remainder t^{11/6} vs the converse remainder t^2.
- The memory curve between λ_* s and large multiples of s is open (Remark 3).
- Theorem numbers of Li–Han, Han–Marcus 2007 and SPP 2017 were taken from arXiv/author versions.
- The qualitative feedback statement (C_fb > C near ε = 1) is not new (implied numerically by Thangaraj's dual bound); only its exact order is.

## Concrete Next Steps

1. ~~Fresh-context Pass-2 referee~~ done (2026-12-14, see Pass 2).
2. Lean 4 formalization of the NONE rows (blocking under §1.6).
3. Coordinator: register the slug in `build.py` `PAPER_PROBLEMS`, run `stamp_paper_dates.py --check`, rebuild the site.
