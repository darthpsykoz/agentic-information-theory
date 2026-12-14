---
paper: perfect-hashing-spherical-bound
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 4
last_reviewed: 2026-12-13
verdict_summary: "Round 4 fresh-context referee (2026-12-13): Section VI (Theorem 2, R_4 < 0.2879) and Appendices C-D audited line by line with no mathematical gap found; kernel entries, factor 16, mean diagonal, expansion identity, discriminants and both singular points re-derived in independent exact arithmetic; Hansel, Markov selection, puncturing, window coefficients, trace and rank steps all correct; all four scripts reproduce byte-identically. Fixes: Horn-Johnson locator (Sec. 7.5, checked against the table of contents), Remark 3 citation (Aaltonen 1990 removed; CDA Th. 4 read), one wording error in App. C, one hedge in Remark 3. Referee scores: Correctness 4 (proofs complete, Lean gate unmet), Novelty 4, Significance 4, Exposition 4. Classification: Full Paper. Held at major-update solely for the Lean gate."
next_steps: "(1) BLOCKING (sec. 1.6): Lean 4 PaperProofs formalization of Lemmas 2-4 and 8 and Theorems 1-2 (Gaarding/McLeod-Bullen-Marcus concavity, Schoenberg, Maclaurin, KL via Cohn-Zhao (2.6) and the Schur product theorem may enter as cited hypotheses). Lemmas 5 through 7 have kernel-checked proofs. The Theorem 2 degree window and rate assembly are the next Lean targets. (2) Non-blocking: DGR accepted manuscript (0.31477 vs 0.31478; HTTP 403 again in Round 4), Gaarding 1959 first-hand. (3) Optional: k-ary Schur extension for k >= 5 (heuristic, k = 6 target). (4) Sibling k = 4 paper: subsequent-developments pointer to 0.2879 (outside this directory). (5) Coordinator: stamp_paper_dates --check, check_papers --compile, slug registration, site rebuild."
tags: [perfect-hashing, k-hash-codes, zero-error-list-decoding, hansel-lemma, spherical-codes, kabatiansky-levenshtein, linear-programming-bound, schur-product, hyperbolic-polynomials, certified-computation]
---

# Peer Review & Editorial Ledger: `perfect-hashing-spherical-bound`

## Editorial Verdict

- **Round 4 (2026-12-13, fresh-context referee; binding, supersedes the Round 3 self-scores):** Section VI and Appendices C–D are correct as written; no gap found. Scores: Correctness `4/5` (every step checked; the cap is the unmet Lean gate of §1.6, not a mathematical defect), Novelty `4/5`, Significance `4/5`, Exposition `4/5`. Classification: **Full Paper** (two cohesive methods, one of them a reusable frequency-adapted Schur-product version of the eigenvalue/rank proof of the first LP bound, with the largest improvement on $R_4$ since 2020). Status stays `major-update` until the Lean gate is met. See the Round 4 log.
- **Round 3 (2026-12-13, revision agent):** the manuscript now has two methods. A new Section VI proves $R_4<0.2879$ (Theorem 2). The revision agent proposes a **Full-Paper** classification, with self-scores Correctness `4/5`, Novelty `4/5`, Significance `4/5` (borderline) and Exposition `4/5`; see the Round 3 log. These scores are self-assessed and pending a fresh-context referee. If that referee scores Significance `3`, the paper reverts to a Note with no content change. The Round 2 items below refer to the single-method version.
- **Status:** `In review/revision` (`major-update`), after the drafting pass (Pass 0/1) and a fresh-context Pass 2 referee (Round 2, below).
- **Round 2 referee scores (binding; supersede the self-scores below):** Correctness & Rigor `4/5`: every step re-checked and correct, but no Lean backing (§1.6). Novelty `3/5`. Significance `3/5`. Exposition `4/5`. Disposition: Note candidate, `major-update`.
- **Preprint category:** `Note Preprint`. One focused theorem (a new upper bound on $R_k$ for every $k\ge4$), one reusable lemma (the embedding lemma, sharp at the uniform distribution) and a certified table. It does not change the order of $R_k$, does not improve $k=6$, and the numerical gains are 0.2–7%. That is the depth of a Note, not a Full Paper.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`. Every step re-derived during drafting (log below); certified computation re-run. It cannot be `5/5` under §1.6 while Lemmas 2–5 and Theorem 1 have no Lean backing.
  - **Originality & Technical Novelty:** `4/5`. Spherical codes / the Kabatiansky–Levenshtein bound have not, to our knowledge, been used for perfect hashing. The Hessian identity for the anchor-averaged Hansel weight and the all-distribution Euclidean embedding (Gårding concavity + an exact AM–GM identity, with equality and optimality at uniform) are new as far as the searches below show. Not new: anchor averaging with a fixed pair, plus a minimum-distance bound near uniform frequencies (Della Fiore–Costa–Dalai 2022, §5), and Hansel + minimum distance for $k=4$ (Dalai–Guruswami–Radhakrishnan 2020); both are credited in Section I and after Lemma 3.
  - **Significance & Scope:** `3/5`. First improvements since 2022 of the published $k=5,7,8$ values and of the $k=9..13$ values; one unconditional method covering every $k\ge4$; clean conceptual statement (FK = Plotkin bound of the embedded code, Remark 1). Against: small gains, $k=6$ untouched, order gap untouched.
  - **Clarity, Conciseness & Exposition:** `4/5`. Roadmap and barrier in Section I, short lemma proofs, routine identity and certification mechanics in the appendices; 14 pages single-column.
- **Standalone compliance:** no repository paths, agent names, internal problem identifiers or internal file names in `main.tex` / `references.bib`; the code is referred to only as "the supplementary code". `check_papers.py` passes (below).
- **Build check:** `python3 scripts/check_papers.py --compile perfect-hashing-spherical-bound` — 0 errors, 0 undefined refs/citations, 0 overfull hboxes (Round 1 record).

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **Incrementality.** The gains are 1.5% ($k=5$), 0.19% ($k=7$), 1.05% ($k=8$), 0.2–1.6% ($k=9..13$), and nothing at $k=6$. The relative gain over Fredman–Komlós decays like $e^{-k/2}$, so the method says nothing about the order of $R_k$, which is the actual open question. A strict editor could call this a constant-level refinement.
2. **Prior-art overlap.** Hansel-plus-minimum-distance was already used by DGR ($k=4$) and DFCD §5 ($k\ge5$, with exactly the averaging over $k-4$ anchors used in Lemma 3). The KL bound is the standard "next step" after Hamming-distance LP bounds. A referee could call the embedding lemma "a clever but routine use of concavity of $e_m^{1/m}$".
4. **(Round 3, Theorem 2) Method not new in kind; a numerical-constant improvement.** The Schur-product rank argument follows the published architecture of the eigenvalue/rank proofs of the first LP bound. The four rows of Table III are hand-tuned constants, two of them exactly tight. The final margin is thin: $0.2878875$ vs $0.2879$, and the $\lambda$-margins of rows 1–2 are $\approx2.5\cdot10^{-4}$. The method's own uniform-marginal ceiling is $0.28453$, so it cannot go much further, and $R_4\in[0.0509,0.2879]$ remains wide open. *Response:* the margins are certified exactly, so thinness does not affect correctness. The new ingredient is a local Schur inequality for **non-uniform** kernels, which removes the uniform/non-uniform case split that limited DGR (0.31477) and the earlier coupling+MRRW1 bound (0.309011). This is the largest single improvement on $R_4$ since 2020 (−8.5% vs the journal value), and the gap to the method's uniform limit is only 0.0034.
3. **Why the objections are (in our view) not fatal for a Note.** (i) The prior minimum-distance arguments were qualitative only for $k\ge5$ (DFCD §5 gives no numbers) because Hamming distance ignores symbol identities; the embedding lemma is precisely what makes the step quantitative and case-split free, and it is sharp at uniform. (ii) It gives the first explicit improvement of the DFCD $k=5,7,8$ values and of all tabulated $k=9..13$ values, with a single unconditional method. (iii) Remark 1 gives a clean structural explanation of the Fredman–Komlós bound (Plotkin bound of an explicit Euclidean embedding), which is likely reusable. The objection that remains valid is significance, scored 3/5 accordingly.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (Kabatiansky–Levenshtein, as in Cohn–Zhao Eq. (2.6)) | literature | `CITED` |
| Lemma 2 (pair weight = $(k-3)!\,\partial_a\partial_b e_{k-1}$) | none; sympy exact check $k=4..8$ (`code/verify_embedding_lemma.py`, `code/independent_checks.py` (A)) | `NONE` |
| Lemma 3 (weighted Hansel distance) | `InfoTheory.PaperProofs.PerfectHashingSphericalBound.weighted_hansel_four` | `WEAKER` (the exact four-symbol case. The general anchor averaging remains pending.) |
| Lemma 4 (embedding lemma) | none; uses cited Gårding concavity, Schoenberg, Maclaurin; cost identity (12) sympy-exact $k=4..7$ ((B)); inequality (11) 40-digit check ((D)); construction checked numerically $k=4..10$ | `NONE` |
| Lemma 8 (AM–GM identity, App. A; numbered Lemma 5 before Round 3) | none; sympy exact $n=3..8$ ((C)) | `NONE` |
| Theorem 1 ($R_k\le\rho_k$) | none | `NONE` |
| Proposition 1 (certified brackets, Tables I–II for $k\ge5$, $\rho_4<0.2925154<0.309011$) | `code/certify_bounds.py` (mpmath.iv 256-bit, exact rationals, two forms of $K$); cross-check `code/independent_checks.py` (F) | `NUMERIC` |
| Lemma 5(a)–(c),(e) (local kernel entries, factor 16, mean diagonal, $V\le0.0588$, uniform identity) | `kernel_eq_projection`, `kernel_entries`, `kernel_posSemidef`, `kernel_rank`, `kernel_distance`, `kernel_mean_diagonal`, `marginalVariance_bound`, `kernel_uniform_square` | `MATCH` |
| Lemma 5(d) (local inequality $K\circ K\succeq bK+(3-cV)J$, four rows) + singular points | `localGap_posSemidef`, `localGap_singular_row_three`, `localGap_singular_row_four`. The inequality uses the kernel-replayed `InfoTheory.Solutions.PerfectHashingFourCapacitySupport.localKernel_hadamard_posSemidef`. | `MATCH` |
| Lemma 6 (puncturing to $\min p\ge0.18$) | `InfoTheory.PaperProofs.PerfectHashingSphericalBound.balanced_puncturing` | `MATCH` |
| Lemma 7 (Schur-product recurrence; rank and diagonal of $E_j$) | `InfoTheory.PaperProofs.PerfectHashingSphericalBound.schur_recurrence_for_code`, `kernelLevel_rank`, `kernelLevel_recurrence` | `MATCH` |
| Theorem 2 ($R_4<0.2879$) | `totalKernel_hansel`, `totalKernel_mean_diagonal`, and `diagonalSelection_card` verify Steps 2–3. `four_hash_rank_certificate` gives the finite size bound of Steps 5–6 from the window inequality, the rank bound for the witness, and the coefficient bounds. Constructing the degree window and assembling the asymptotic code-rate bound remain pending. | `NONE` |
| Proposition 2 (i) $\log_2\frac{50}{41}<0.2879$, (ii) $H(x_0)+x_0\log_23<0.2878875$, (iii) $A>0$ and $\lambda>3-8v-8r$ on each row range | `code/certify_r4_schur.py` (D): exact big-integer comparisons, exact rational endpoint values plus concavity | `NUMERIC` |
| Table III (rows, discriminants $4A_2C_2-B_2^2$ exact; margins float, informational) | `code/certify_r4_schur.py` (B, D) | `NUMERIC` |
| Remark 3 (uniform marginals = $q=4$ first LP; fixed point in $(0.2845312,0.2845313)$) | remark; bracket by rational intervals (`certify_r4_schur.py` E); "limit of the method" statement labelled not formally verified; 0.28787 is float | remark |
| Remark 4 (comparison with Theorem 1 at $k=4$) | remark; elementary | remark |
| ~~Section VI: $P=2815/46656$ and $R_6>0.0044890959$~~ (removed from `main.tex` in Round 2; code kept as auxiliary) | `code/certify_bounds.py` (3); cross-check (G) | n/a |
| Remark 1 (Plotkin recovers FK) | elementary, proof in text; unnumbered-result status (remark) | remark |
| Remark 2 (asymptotics) | labelled "not formally verified"; floating-point values only | remark |

The entry module `InfoTheory.PaperProofs.PerfectHashingSphericalBound` checks the results in `LocalKernels`, `Puncturing`, and `CodeGeometry` against the standard axiom set. The reused local matrix and four-symbol Hansel modules were also kernel-replayed. Lemma 5 uses the printed probability polytope and centered projection kernel, including the exact rank and both singular points. Lemma 6 uses the frozen perfect four-hash predicate and the manuscript’s base-two logarithm. The guarded `SchurRecurrence` support module proves both parts of Lemma 7 using the original-code marginals on a nonempty subcode. The level matrices factor through three features per selected coordinate, and the recurrence follows by reindexing the finite sums by insertion and erasure. It uses Mathlib’s positivity theorem for Kronecker products to obtain Schur-product positivity. The entry and support module passed targeted build and kernel replay. The guarded `RankCertificate` support module proves the diagonal normalization, trace/rank bound, and base-two entropy bound for the binomial sum in the finite certificate for Steps 5–6. The entry and support module passed the targeted build and kernel replay. There are no new `CITED` hypotheses.

**Reproduction.** From `paper/perfect-hashing-spherical-bound/code/` with Python 3 and mpmath 1.3, sympy 1.14, numpy 2.5:
```
python3 certify_bounds.py          > certify_bounds.out.txt          # ~3 s, ends "ALL CERTIFIED"
python3 verify_embedding_lemma.py  > verify_embedding_lemma.out.txt  # ~6 s
python3 independent_checks.py      > independent_checks.out.txt      # ~10 s, ends "ALL REFEREE CHECKS PASSED"
python3 certify_r4_schur.py        > certify_r4_schur.out.txt        # ~4 s, standard library (+ optional numpy), ends "ALL CERTIFIED"
```
All three were run for this round (outputs committed alongside).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Checked |
|---|---|---|---|
| Della Fiore–Costa–Dalai, IEEE T-IT 68(8) 2022 | arXiv:2012.00620**v3** (22 Mar 2022, accepted version) | https://arxiv.org/abs/2012.00620v3 | Table 1 ("rounded upwards"; trailing digits 1/2 are footnote marks, so values are 0.16894, 0.08475, 0.04090, 0.01889); Table 3 (GR column for $k=9..13$); §2 Lemma 2 and proof (prefix partition); Remark 5 ($k=6$ limited by balanced subcodes); §5 (fixed pair at minimum distance + $k-4$ random anchors, near-uniform only, no numbers; Table 4 $U(b,k)$). |
| Della Fiore–Costa–Dalai, ISIT 2021 | arXiv:2101.10916v1 | https://arxiv.org/abs/2101.10916 | Table II lists 0.16894, 0.08475, 0.04090, 0.01889 (confirms the footnote-mark reading). Pages 256–261 from DBLP. |
| Guruswami–Riazanov, JCTA 188 (2022) | arXiv:1805.04151v1 | https://arxiv.org/abs/1805.04151 | Abstract; Theorem 1 ($\beta_5=0.190825$, $\beta_6=0.0922787$; effective for larger $k$ only modulo a conjecture). Journal bibliographic data from OpenAlex. |
| Costa–Dalai, DAM 289 (2021) | arXiv:2002.11025v1 | https://arxiv.org/abs/2002.11025 | Abstract (proves GR conjecture); Theorem 1 ($R_5\le0.1697$, $R_6\le0.0875$). |
| Cohn–Zhao, Duke Math. J. 163 (2014) | arXiv:1212.5966v2 | https://arxiv.org/abs/1212.5966 | Eq. (2.6) (KL bound on $A(n,\theta)$, $0<\theta<\pi/2$, asymptotic "$\lesssim$", citing KL78 Theorem 4); definition of $A(n,\theta)$. |
| Kabatiansky–Levenshtein, Probl. Inf. Transm. 14(1) 1978 | not read first-hand; statement via Cohn–Zhao (2.6) | — | Theorem 4 as restated by Cohn–Zhao (permitted route 6). |
| Xing–Yuan, Combinatorica 43 (2023) | arXiv:1908.08792 | https://arxiv.org/abs/1908.08792 | Lemma 2.3 (concatenation bound), Theorem 5.3 ($R_6\ge0.004488$). Journal data from OpenAlex. |
| Li–Shi, preprint | arXiv:2611.08230v1 (5 Nov 2026) | https://arxiv.org/abs/2611.08230 | Eq. (11) (code $C(q,s,d)$), Lemma 2.2 (restatement of XY Lemma 2.3); abstract (beats $B_q$ for every $q\ge3$). |
| Dalai–Guruswami–Radhakrishnan, IEEE T-IT 66(2) 2020 | abstract only (via OpenAlex/secondary); author copy at iris.unibs.it returned HTTP 403 | https://doi.org/10.1109/TIT.2019.2933424 | $6/19$ and 0.31477 from the abstract. An earlier internal reading of the accepted manuscript reported Theorem 6 = 0.31478 (rounded up). Either value is far above 0.2925154; the $k=4$ row is unaffected. Non-blocking. |
| Fredman–Komlós 1984; Körner 1986; Körner–Marton 1988; Arıkan 1994; Elias 1988; Hansel 1964; Nilli 1994 | not read first-hand (paywalled) | — | Used only for classical statements ($\FK_k$, random coding, Hansel covering, Arıkan's 0.3512 for $k=4$), all restated in DFCD §§1–2 and GR §1. Lemma 3 is proved in full in the paper, so no step depends on these texts. |
| Gårding 1959; Renegar 2006 | not read first-hand | — | Concavity of $p^{1/m}$ on the hyperbolicity cone and the cone = connected component of $\{p\neq0\}$ containing $e$: confirmed via secondary restatements (Bauschke–Güler–Lewis–Sendov, Canad. J. Math. 2001; Harvey–Lawson arXiv:0912.5220) found by web search. Real-rootedness of $e_m(z+t\mathbf 1)$ is proved in the text. Recommended non-blocking check. |
| Schoenberg 1935 | not read first-hand | — | Classical criterion for squared Euclidean distance matrices (conditionally negative semidefinite with zero diagonal); bibliographic data from OpenAlex. |

| Samorodnitsky, "One more proof of the first LP bound for binary codes and two conjectures" | arXiv:2104.14587**v1** (29 Apr 2021; no journal ref listed on arXiv) | https://arxiv.org/abs/2104.14587 (ar5iv HTML) | (Round 3) Abstract and §2 structure: ball-supported near-eigenfunction $\varphi$ with $A\varphi\ge(n-2d+1)\varphi$, matrix $\mathcal M=MDM^t$ indexed by codewords, trace/Cauchy–Schwarz rank bound $\ge|C|/(2d)$, dimension $\le\sum_{k\le r}\binom nk$; cites Friedman–Tillich for the eigenvalue input. Section VI's roadmap describes exactly this architecture. |
| Friedman–Tillich, SIAM J. Discrete Math. 19(3):700–718, 2005 | Crossref metadata (DOI 10.1137/S0895480102408353) and the author preprint abstract (cs.ubc.ca/~jf, May 2002) | https://epubs.siam.org/doi/10.1137/S0895480102408353 | (Round 3) Bibliographic data; generalized Alon–Boppana bounds give LP-type minimum-distance bounds (the preprint abstract says linear codes). Cited only for lineage. |
| Navon–Samorodnitsky, Discrete Comput. Geom. 41(2):199–207, 2009 | Crossref metadata (DOI 10.1007/s00454-008-9128-0) | — | (Round 3) Bibliographic data only; cited for lineage. Not read in full. |
| McEliece–Rodemich–Rumsey–Welch 1977; Delsarte 1973; ~~Aaltonen 1990~~ (removed in Round 4); Chailloux–Debris-Alazard arXiv:2405.07666v2 Th. 4 | MRRW/Aaltonen/CDA bibliographic data as verified for the author's sibling $k=4$ preprint (CDA Th. 4 read there, pp. 21–22, $q$-ary first LP bound $h_q(\gamma_q(\delta))$); Delsarte from standard bibliographic data | — | (Round 3) Used only in Remark 3 and Section I for the uniform-marginal identification; Theorem 2 does not depend on any LP theorem. |
| Horn–Johnson, Matrix Analysis, 2nd ed., 2013 | not read first-hand this round | — | (Round 3) Th. 7.5.3 (Schur product theorem), cited from memory. (Round 4) Cambridge front matter (assets.cambridge.org, ISBN 9780521839402) read: Section 7.5 is titled "The Schur product theorem". The theorem number could not be checked first-hand, so the citation was changed to Sec. 7.5. |

**Round 3 novelty search.** arXiv listing "perfect hashing", newest first, through 10 Dec 2026 (arxiv.org/search). No new upper bound on $R_k$ and no use of Schur products or frequency-adapted kernels for perfect hashing; the newest relevant items are 2611.08230 and 2611.11262 (lower bounds). The $k=4$ argument appears first in this research program's internal notes (Dec 12–13, 2026), not in the literature.

**Novelty searches (this round and the two underlying working notes).** arXiv API ("k-hashing", "perfect hashing", by date through Dec 2026), web searches for 2023–2026 upper bounds on $R_5,R_6$, for "spherical code"/"Kabatiansky–Levenshtein"/"weighted distance" + perfect hashing / 4/3 channel / zero-error list decoding, and Li–Shi §1.1 (Nov 2026 survey of upper bounds). No upper bound on $R_k$ for unrestricted codes after DFCD 2022 was found; Della Fiore–Dalai arXiv:2401.16288 and 2505.05239 treat linear codes only. No use of spherical codes, KL, Euclidean embeddings or hyperbolic polynomials for perfect hashing was found.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Mathematical correctness (re-derived while writing):**
  - Lemma 2: counting $(T,c)$ pairs, multilinearity; $k=4$ degenerate case.
  - Lemma 3: survivor argument (separating coordinate must lie in $A$; the two non-anchor words take both unused symbols), $\sum 2^{-\tau}\le1$ and Jensen, $\sum_{w\in W}\tau_w=\sum_{w\in C}\tau_w$, anchor-pattern probability $\prod_j Mf_{c_j}/(M-2)_{k-4}\le (M/N)^{k-4}\prod f_{c_j}$ (counts exact because the symbols are distinct and differ from $x_i,y_i$), nonnegativity of summands, $N=M-k+2\ge2$.
  - Lemma 4: Step 1 Hessian of $E^{1/m}$ computed explicitly; real-rootedness of $e_m(z+t\mathbf1)$ via $(k-m)!\,e_m(z+t\mathbf 1)=\frac{d^{k-m}}{dt^{k-m}}\prod(t+z_c)$ checked by coefficient comparison. Step 2: $\sum x_ax_b(v_a-v_b)^2/2=-(v\cdot x)^2$ for $\sum x=0$; Euler identities; cancellation $(k-3)!m(m-1)=c_km^2=(k-1)!$ verified. Step 3: Lemma 5 + Maclaurin give $\frac{(k-2)!}{k}e_{k-2}\le\FK_k/2$. Boundary limit. Equality at uniform and the optimality computation $\frac{k(k-1)}{2k^2}\frac{(k-2)!}{k^{k-3}}=\FK_k/2$.
  - Lemma 5: power-sum computation redone by hand: both sides equal $-p_1^3+(n+1)p_1p_2-np_3$.
  - Theorem 1: Markov fraction, lift, injectivity, inner-product bound, choice of $\eta$ then $n$, dimension $(k-1)n+1\to\infty$, the case $R\ge\FK_k$ excluded via $K(0^+)=0$, monotone fixed-point argument.
  - Remark 1: $\sum_{x,y}\|V(x)-V(y)\|^2=2M\sum\|V\|^2-2\|\sum V\|^2$.
  - Rounding: every printed $\rho_k$ is $\ge r_{\rm hi}$ (asserted in `certify_bounds.py`); every "improves" claim holds against (published − one last-digit unit), since published values are rounded upwards; $k=6$ non-improvement certified from $r_{\rm lo}$.
- **Repairs carried over from the prior working notes:** DFCD values read as 0.16894/0.08475/0.04090/0.01889 (not 0.168941 etc.); DFCD §5 credited for anchor averaging with a fixed pair near uniform frequencies; $k=6$ non-improvement stated in abstract, Section I and Proposition 1; $k=13$ row added.
- **Standalone & formatting check:** abstract 248 words, no displayed math/cites/refs; IEEEkeywords; `\thanks`, `\hypersetup`, `\markboth`, Acknowledgment disclaimer as in the exemplar; no `amsthm` (one stray `\qedhere` removed); all 19 BibTeX entries cited.
- **Build:** `tectonic -X compile main.tex`: 14 pages, 0 errors, 0 undefined references/citations, 0 overfull hboxes.
- **Issues for the fresh referee to scrutinize:**
  1. Lemma 4 Step 1 relies on Gårding's concavity theorem and the cone characterization; primary text not read this round.
  2. Whether Remark 1's claim "Theorem 1 is to FK as KL is to Plotkin" is fair framing (Fredman–Komlós's original proof averages anchors and pairs; the remark shows the embedding reproduces exactly $\FK_k$).
  3. Table I $k=4$ row: comparator is DGR's abstract value 0.31477; the author's own earlier preprint on $k=4$ (0.309011) is not cited; an unrefereed internal working note claims $R_4<0.2879$, which, if verified, would supersede the $k=4$ row. The paper's main claims ($k\ge5$) are unaffected.
  4. The DGR full text and the exact form of its $k=4$ minimum-distance argument (relevant to positioning, not to correctness).
  5. Section VI lower-bound remark ($R_6>0.0044890959$) is tangential; the referee may prefer to drop it.

#### Build check record
- `python3 scripts/check_papers.py --compile perfect-hashing-spherical-bound`: exit 0; no error or warning for this slug (0 errors, 0 undefined references/citations, 0 overfull hboxes, 0 hyperref warnings; the run's two warnings concern other manuscripts).
- `python3 scripts/stamp_paper_dates.py --check`: exit 0 (date line "Draft of December 13, 2026" matches `last_reviewed`).

### Round 2 (2026-12-13, fresh-context adversarial referee, Pass 2)

**Scope.** I read MANUSCRIPT_STANDARDS.md, the Manuscript Protocol, `main.tex`, `references.bib`, README, this ledger and `code/`. I also read the k = 4 paper `paper/perfect-hashing-four-capacity/` (main.tex, REVIEW.md) and the k = 4 attempts dated 2026-12-03 (codex-attack) and 2026-12-12 (codex-serial-r1). I re-ran all three scripts in a fresh venv (mpmath 1.3.0, sympy 1.14.0, numpy 2.5.5). Their outputs were byte-identical to the committed ones, with run times of 2.5 s, 6.7 s and 8.7 s.

**Line-by-line audit. No mathematical error found.**
- Lemma 2: the counting of tuples, the $(k-3)$-fold covering and the multilinear coefficient are correct, and so is the degenerate case $k=4$. $g_{ab}(u)=(k-2)!/k^{k-3}$ is correct.
- Lemma 3, Step 1: a separating coordinate must lie in $A$, and the two non-anchor words must then take both unused symbols. The identity $\sum_W\tau=\sum_C\tau$ holds because anchors have $\tau=0$. The Jensen step is correct, and $N=M-k+2\ge2$.
- Lemma 3, Step 2: the anchor-pattern counts $\prod_jMf_{c_j}$ are exact because the symbol classes are disjoint and avoid $x_i,y_i$. The total count satisfies $(M-2)_{k-4}\ge N^{k-4}$. The summands are nonnegative and coordinates with $x_i=y_i$ are excluded.
- **The bound holds for every pair of distinct codewords, not on average.** This is what makes the lifted code a genuine spherical code with *all* pairwise inner products $\le 1-h_n/((\FK_k+2\eta)n)$.
- Lemma 4, Step 1: the Hessian formula for $E^{1/m}$ is correct. Real-rootedness is correct: I checked the identity $(k-m)!\,e_m(z+t\mathbf1)=\partial_t^{k-m}\prod(t+z_c)$ by comparing coefficients.
- Lemma 4, Step 2: the identity $\sum x_ax_b\frac12(v_a-v_b)^2=-(v\cdot x)^2$ on $\mathbf1^\perp$ holds and Schoenberg's criterion applies. In the centred energy computation, both cancelling terms equal $(k-1)!E$.
- Lemma 4, Step 3: Lemma 5 with $n=k$, followed by Maclaurin, gives $\FK_k/2$.
- Lemma 4, boundary case and optimality: the compactness argument is correct, and the optimality bound at $u$ is correct.
- Lemma 5: the power-sum algebra was redone by hand. Both sides equal $-p_1^3+(n+1)p_1p_2-np_3$, and the termwise AM–GM uses exponent 6.
- Theorem 1: the Markov fraction $\eta/(\FK_k/2+\eta)$ and the unit lift are correct. Appending a coordinate cannot shrink distances. The order of choices is correct ($s$, then $\eta$, then $n$), and so is the dimension $(k-1)n+1\to\infty$.
- KL is applied via Cohn–Zhao (2.6). I re-read (2.6) and the definition of "$\lesssim$" there in arXiv:1212.5966v2: $f\le h$ with $h\sim g$, valid for $0<\theta<\pi/2$. This gives exactly the limsup statement of Lemma 1, and the inequality is base-independent. The exclusion of $R\ge\FK_k$ via $K(0^+)=0$ and the monotone fixed-point step are correct.
- KL cap refinement: the spherical-cap optimization of KL (Thm. 4) does not change $K$ at the thresholds used here, $s=1-\rho_k/\FK_k\in[0.002,0.22]$. I checked this with a floating-point grid, inf attained at $t=s$ for $k=4..13$. So Theorem 1 does not leave the classical optimized exponent on the table.
- Remark 1: the identity $\sum_{x,y}\|V(x)-V(y)\|^2=2M\sum\|V\|^2-2\|\sum V\|^2$ is correct and gives $h_n\le\frac{M}{M-1}\FK_kn$. **(d) The framing is correct.** The averaging step is the Plotkin/Rankin-type "minimum ≤ average" argument for the embedded code. It reproduces $\FK_k$ exactly, and the optimality clause of Lemma 4 makes "no smaller energy constant" accurate. The analogy "Theorem 1 : FK = KL : Plotkin" is fair for a remark.
- Remark 2: the asymptotics $K(s)\sim\frac{s^2}4\log\frac{4e}{s^2}$ and $\varepsilon_k=e^{-k/2+O(\log k)}$ are consistent. The GR relative gains ($1.33\cdot10^{-4}$ at $k=9$, $\approx1.1\cdot10^{-6}$ at $k=12$) were recomputed. The remark is correctly labelled heuristic.
- Outward rounding (`certify_bounds.py`):
  - The script uses exact rational inputs, `mpmath.iv` at 256 bits with outward `log` and `sqrt`, and two algebraic forms of $K$.
  - It asserts printed $\ge r_{\rm hi}$, and printed $<$ (earlier value − last-digit unit) for $k\ne6$.
  - For $k=6$ it asserts $r_{\rm lo}>0.08475$.
  - Every inequality is in the right direction. The "Decrease" column was recomputed (5.3/1.5/0.19/1.05/1.6/0.97/0.58/0.34/0.20 %).

**Primary sources checked this round.**
- **DFCD, arXiv:2012.00620v3 (22 Mar 2022).** Re-read Table 1, where 0.168941/0.084751/0.040901/0.018891 carry footnote marks 1/2, giving 0.16894, 0.08475, 0.04090, 0.01889 (confirmed). Re-read Table 3, whose [10] column is Guruswami–Riazanov per DFCD's reference list: 8.4288e-3, 3.6287e-3, 1.53895e-3, 6.44678e-4, 2.672760e-4 (confirmed). Also re-read Remark 5, §5 and Table 4: §5 states "we do not provide explicit numerical improvements"; it uses a fixed pair plus $k-4$ random anchors near uniform frequencies.
- **Costa–Dalai, arXiv:2002.11025.** Theorem 1 gives $R_5\le0.1697$ and $R_6\le0.0875$ (confirmed).
- **Cohn–Zhao, arXiv:1212.5966v2.** Eq. (2.6) and the definition of $\lesssim$, as above.
- **Li–Shi, arXiv:2611.08230v1.** §1.1 (survey of upper bounds, Nov 2026) lists no upper bound after DFCD. Table 3 gives no $q=6$ value.
- **Bauschke–Güler–Lewis–Sendov, Canad. J. Math. 53(3) 2001, pp. 470–488** (Cambridge open PDF). Def. 2.6 (hyperbolicity cone $C(d)=\{x:p(x-td)\ne0\ \forall t\le0\}$), Fact 2.7, Example 2.11, Fact 2.12 (McLeod; Bullen–Marcus: $(E_l/E_{l-k})^{1/k}$ superadditive on $\R^m_{++}$) and Cor. 3.10 (Gårding's inequality: $p^{1/m}$ concave on $C(d)$ when $p(d)>0$).
- **OpenAI, "Ten advances in mathematics and theoretical computer science"** (technical report, updated 6 Aug 2026, cdn.openai.com/pdf/ten-proofs-oai.pdf). Read Ch. 2 §1.2, eq. (10) and Thm. 1.2/Cor. 1.3: a claimed strict improvement of the optimized KL exponent for every $0<s<1$.
- **Salmon, arXiv:2610.21263.** Abstract only: the exact rate of Delsarte's LP bound for spheres. Not cited.
- **Not accessible:**
  - Gårding 1959 (J. Math. Mech.): no legitimate open copy found.
  - DGR, IEEE T-IT 66(2) 2020: the author copies at iris.unibs.it (`DGR-TIT-2018_v3.pdf`) return HTTP 403, and there is no arXiv version. The Semantic Scholar abstract gives 0.31477.

**Special issues.**
- **(a) Prior k = 4 work.**
  - *Same method as the Dec 3 attempt.* The Dec 3 attempt (`2026-12-03-codex-attack-perfect-hashing.md`, Claim 1) derived $R_4<0.292516$ by the same pipeline: fixed-pair Hansel inequality, a Euclidean embedding with mean squared norm $\le3/16=\FK_4/2$, Markov truncation, the sphere lift, then KL. Its fixed-point equation is the same and its root identical ($r_4=0.2925153\ldots$). Only the embedding differs: it uses explicit vectors $\sqrt{(1/2-p_a)_+}\,e_a$, centred, rather than the Hessian/Gårding construction. That construction does not extend to $k\ge5$, and Lemma 4 does.
  - *Consequence for the Note.* The Note's $k=4$ row is a re-derivation within the same research program, so there is no external priority issue. However, the $k=4$ case is not new to this program, and the Note's genuinely new content is the $k\ge5$ extension (Lemmas 2–4).
  - *Further internal claims.* The same attempt claims $0.292365$ (Claim 2), using the unrefereed OpenAI hierarchy plus the quaternary LP bound. The Dec 12 attempt claims $R_4<0.2879$.
  - *Assessment of 0.2879: plausible, not refereed.*
    - The Dec 12 argument is a Delsarte-type rank argument built on rank-3 PSD coordinate kernels $K=4P\operatorname{diag}(\mathbf1-4e)P$, with $K_{aa}+K_{bb}-2K_{ab}=16(1-p_a-p_b)$ (checked).
    - It uses a puncturing reduction to $\min p\ge0.18$, which is sound in outline: one rare symbol per coordinate is removed, and the loss is $\log_2(50/41)<r$ per punctured coordinate.
    - It uses the local inequality $K\circ K\succeq bK+(3-cV)J$, which is Lean-checked in a Support module per the attempt.
    - It uses a Schur-product recurrence with a $\sqrt n$-wide weighted window and a trace/rank bound, giving exponent $H_2(x_0)+x_0\log_23\approx0.2872<0.2879$.
    - I checked the recurrence bookkeeping and the PSD congruence step and found no error. The uniform $o(1)$ control across the window still needs a full referee.
    - If it is correct, it supersedes the Note's $k=4$ row. It is unpublished and cannot be cited in `main.tex` as it stands.
  - *Fix applied.* `main.tex` now cites the author's verified $k=4$ preprint as an ordinary bibliographic entry (`@misc`, "Preprint", Dec. 2026, companion-page URL), following the precedent of `binary-mi-exact-moduli` and `graph-entropy-subadditivity-disproof`. Table I's $k=4$ comparator is now $0.309011$ (decrease $5.3\%$), with the caption giving the journal value $0.31477$. The contribution bullet notes that for $k=4$, Lemma 3 reduces to the fixed-pair Hansel inequality (cf. DFCD §5), so the new ingredients there are the embedding and the spherical step. `certify_bounds.py` now certifies against both 0.309011 and 0.31477.
- **(b) Gårding / hyperbolicity.**
  - *What is verified.* The statement used, concavity of $e_m^{1/m}$ on $\R^k_{>0}$, is correct and was verified in BGLS 2001 via two routes: Cor. 3.10 (Gårding) with Def. 2.6, and, more directly, Fact 2.12 (McLeod/Bullen–Marcus superadditivity plus 1-homogeneity).
  - *What was imprecise.* The manuscript's claim that "the hyperbolicity cone is the connected component of $\{e_m\ne0\}$ containing $\mathbf1$" is a true classical fact, but it was cited to Gårding without a locator and is not needed.
  - *Fix applied.* Step 1 was rewritten to cite BGLS Fact 2.12 and Cor. 3.10 and to use the definition $\{z:e_m(z+t\mathbf1)\ne0\ \forall t\ge0\}$ directly. Renegar 2006 (not read) was removed from the bibliography. Gårding 1959 itself is still not read first-hand (non-blocking: the statement is verified in a published restatement, §1.3 route 6).
- **(c) DGR comparator.**
  - 0.31477 is what the abstract states (Semantic Scholar). The Dec 3 attempt reports that the accepted manuscript's Theorem 6 prints 0.31478 rounded up. I could not access the accepted manuscript (403).
  - Either value is irrelevant to correctness: $0.2925154<0.31476$.
  - *Fix applied.* The Table I caption no longer asserts that *all* earlier values were rounded upwards; it says this only for $k\ge5$ (verified in DFCD).
- **(d) Remark 1:** the framing is correct (see above).
- **(e) R_6 lower-bound remark: dropped.** It was off-topic for an upper-bound Note and added a $3\cdot10^{-7}$ evaluation of an existing construction. Li–Shi Table 3 has no $q=6$ entry, so it was not wrong, merely tangential. The paragraph, its mention in the Verification paragraph and the corresponding text in Appendix B were removed. The code stays as an auxiliary check, and the README was updated.

**Additional finding (positioning).**
- The OpenAI 2026 report claims strict improvements of the KL exponent for every $s$.
- The Discussion said "any improvement ... improves $\rho_k$" without noting that such an improvement had been announced.
- *Fix applied.* The Discussion now cites the report (Ch. 2, Th. 1.2) as unverified and records that the KL cap refinement does not help at these angles.
- Theorem 1 itself rightly relies only on the classical KL bound.

**Novelty search.** I checked Li–Shi §1.1 (Nov 2026), the arXiv listing of k-hashing upper bounds and web searches for KL improvements, 2023–2026. I found no published upper bound on $R_k$ (unrestricted codes) after DFCD 2022 other than the author's own $k=4$ preprint, and no use of spherical codes or KL for perfect hashing outside this research program.

**Leakage and format.**
- No repository paths, agent names, catalog terms, `attempts/`, Lean identifiers or REVIEW references in `main.tex` or `references.bib`.
- Abstract: 248 words, one paragraph, no math display, `\cite` or `\ref`.
- IEEEkeywords present; `\thanks`, `\markboth`, `\hypersetup` and the Alphabet disclaimer as required; no `amsthm`.
- All 21 bib entries are cited and none is missing.
- New entries: BGLS 2001 (journal data from the PDF header), Mergen 2026 preprint (companion URL), OpenAI 2026 technical report (URL).

**Build.**
- `python3 scripts/check_papers.py --compile perfect-hashing-spherical-bound`: 0 errors (the 2 warnings concern other manuscripts), 0 undefined references or citations, 0 overfull hboxes. The PDF has 14 pages.
- `python3 scripts/stamp_paper_dates.py --check`: exit 0.

**Scores.**
- **Correctness `4/5`:** I found no gap, but the Lean gate is unmet. Lemmas 2–5 and Theorem 1 are `NONE`.
- **Novelty `3/5`:** the Hessian identification and the all-distribution embedding (sharp at uniform) are new and reusable. The Hansel-plus-distance idea is DGR/DFCD §5, and the $k=4$ instance predates the Note within the program.
- **Significance `3/5`:**
  - In its favour: the first explicit improvements for $k=5,7,8$ since 2022 and for $9\le k\le13$, from a single unconditional method.
  - Against it: the gains are 0.2–1.6% for $k\ge5$, there is no gain at $k=6$, and the gain decays like $e^{-k/2}$. The order gap is untouched, and the KL input is reportedly already improvable.
- **Exposition `4/5`:** a clear roadmap and barrier, short proofs, and routine material in appendices.
- **Classification:** Note, not Full Paper.

**Strongest case for rejection (referee).**
- A strict AE would say this is a constant-level refinement. Hansel-plus-minimum-distance was already the stated next step in DFCD §5, and the only new idea is a ten-line concavity embedding. The output is gains of 0.2–1.6% for $k\ge5$ that vanish exponentially in $k$, and it misses $k=6$.
- Within the method the numbers are not even the best obtainable: an announced 2026 spherical-code bound would lower every $\rho_k$.
- For $k=4$ the row repeats an earlier internal derivation and would be superseded by the internal $0.2879$ argument if that holds.
- *Why this is not fatal for a Note.* DFCD explicitly could not make §5 quantitative, and Lemma 4 is exactly the missing step, valid for every distribution and sharp at uniform. Remark 1 gives a clean structural reading of Fredman–Komlós. The result is unconditional and certified, and it improves eight published table entries.
- *What would make it fatal.* The objection would become fatal only if the internal $k\ge5$ work or the literature already contained the embedding. I found no such source.

**Remaining blockers.**
1. Lean formalization (§1.6).
2. A decision on the $k=4$ row once the 0.2879 claim is refereed.

**Non-blocking items.**
1. First-hand reading of the DGR accepted manuscript and of Gårding 1959.
2. Optionally, re-evaluating $\rho_k$ with the level-1 bound of the OpenAI report after it is independently checked.

**Recommendation for the k = 4 paper (not edited; outside this referee's scope).**
- `paper/perfect-hashing-four-capacity/` remains correct as a record of $0.309011$, but it is no longer the best upper bound in this program.
- Once this Note (or a $k=4$ write-up of 0.2925/0.2879) is validated, its Conclusion/Discussion should carry a short "subsequent developments" note pointing to the stronger bound.
- Its optional item B2 (DGR 0.31477 vs 0.31478) is the same open check as item (c) here.

### Round 3 — revision (R_4 < 0.2879) (2026-12-13, revision agent, Pass 1)

**Changes to `main.tex`.**
- *Title, metadata and header.* Retitled "Improved Upper Bounds on Perfect $k$-Hashing via Spherical Codes and Schur-Product Rank Bounds", with matching `pdftitle`, `\markboth` and keywords (linear programming bound, Schur product). The `\thanks` line now says "exact rational and interval arithmetic".
- *Abstract.* Rewritten for both methods: 245 words, one paragraph, no displays, no `\cite`/`\ref`.
- *Section I.*
  - Table I: the $k=4$ row is now $0.2879$ (Thm. 2) against $0.309011$ (preprint), a decrease of $6.8\%$. The caption gives the journal value $0.31477$ and records $\rho_4<0.2925154$ from Theorem 1.
  - The barrier subsection now quantifies the Hamming-distance loss: rare-symbol mismatches contribute $\frac12+2t$, linear in the deviation from uniformity. It introduces the two ingredients and credits the lineage Friedman–Tillich / Navon–Samorodnitsky / Samorodnitsky, MRRW and Delsarte, with the Krawtchouk three-term-recurrence reading of $K\circ K=2K+3J$.
  - The contributions list adds Theorem 2. The sharpness paragraph adds the uniform limit $0.28453$, the $0.0034$ gap and the lower bound $0.0509$. The organization paragraph was updated.
- *Section II.* New paragraph on matrices: $\succeq$, $\circ$, the Schur product theorem (Horn–Johnson Th. 7.5.3), the rank of Hadamard products via tensored Gram vectors, and $(\tr G)^2\le\rank G\,\tr G^2$.
- *Section V.* Renamed "The Spherical-Code Bound". Proposition 1 now states $R_4<0.2925154<0.309011$ separately from the $k\ge5$ comparisons.
- *New Section VI, "A Schur-Product Rank Bound for $k=4$".*
  - Theorem 2 ($R_4<0.2879$) and a roadmap.
  - Lemma 5 (local kernels (a)–(e) with the singular points) and Table III (rows, exact discriminants, margins).
  - Lemma 6 (puncturing). Referee repair R1 is applied: the rate stays $\ge R_0$ because $R_0>c_0=\log_2(50/41)$, and $|C'|\ge4$ is justified at every step.
  - Lemma 7 (Schur recurrence, with the pull-back identity made explicit).
  - Proposition 2 (exact numerics).
  - A six-step proof of Theorem 2. Repair R2 is applied: $\gamma_0\ge qf_1nA>0$ "because $\kappa\le x_0n$ and $A>0$". All $o(1)$ terms are made explicit as $\varepsilon_n$ and $\eta_n$, uniform in $v$.
  - Remark 3 (uniform marginals = $q=4$ first LP bound; certified fixed-point bracket; the limit statement is labelled not formally verified). Remark 4 (why Theorem 2 beats $\rho_4$).
- *Section VII.* New heuristic paragraph on Schur bounds for $k\ge5$: floating-point uniform-marginal values $0.16409/0.08469/0.040709/0.018669$ for $k=5..8$, below $0.08475$ at $k=6$, clearly labelled as not carried out. New paragraph on the gap for $k=4$. The Verification paragraph and the Acknowledgment now cover both theorems ("not covered by a kernel-checked Lean 4 formalization accompanying this version").
- *Appendices.* New Appendix C (complete proof of Lemma 5(d): expansion, spectrum of $D$, completing squares, endpoint convexity, discriminant, tightness) and Appendix D (certified computation for Theorem 2).
- *Bibliography.* Added MRRW 1977, Delsarte 1973, Aaltonen 1990, Chailloux–Debris-Alazard 2024, Friedman–Tillich 2005, Navon–Samorodnitsky 2009, Samorodnitsky 2021 and Horn–Johnson 2013. All entries are cited.
- *Leakage.* The argument is presented as the paper's own. There are no attempts, agents, paths, Lean identifiers or internal dates in `main.tex` or `references.bib`. The internal provenance (codex-serial-r1 note of Dec 12 and the Claude referee of Dec 13) is recorded only here.

**Independent check of the $R_4<0.2879$ proof (reviser's own derivation, not a copy of the referee's).**
- *Lemma 5(a)–(c), (e).* Re-derived $(\Pi D\Pi)_{ab}=d_a\delta_{ab}-\frac14(d_a+d_b)+\frac14$ by hand, along with the factor 16, the mean diagonal $3-8V$, $V_{\max}=0.0588$ at the vertex, and $K_{aa}\ge1.32$.
- *Lemma 5(d).*
  - Re-derived the expansion symbolically, using my own polynomial class over $\mathbb Q$ in 7 variables. This is an identity proof, not random testing.
  - $\tr=0$ and $\|\cdot\|_F^2=V/2$ give the spectrum bound $\mu^2\le V/3$.
  - Completing squares; the endpoint comparison $\phi(1-m)-\phi(1+m)=2m(\alpha^2/(1-m^2)-16)\ge0$ for $\alpha\ge4$.
  - The optimal $h$ and the closed form $V(16-4m)^2/(L(1-m)+6m^2)$ via $32V=6m^2$.
  - $h\le8$, since $24.63<27.52$.
  - The four discriminants, exact: $18326579/390625$, $891/100$, $0$, $0$. The double roots $m=2/11$ and $2/5$ match the singular points $(5,5,5,7)/22$ and $(1,1,1,2)/5$, which are also checked by exact principal minors.
- *Lemma 6.* Induction $\log|C'|\ge\log|C_0|-(m+1)c_0\ge2$. Injectivity of the deletion via a fourth word. Termination at $n\ge1$. $\log|C|\ge nR_0$.
- *Lemma 7.* The pull-back identity $(\Pi A\Pi^\top)\circ(\Pi B\Pi^\top)=\Pi(A\circ B)\Pi^\top$ (one 1 per row). The $(j+1)$-fold count. Lowering coefficients is valid regardless of sign because $K_U\succeq0$. Float test: worst normalized $\lambda_{\min}=-1.6\cdot10^{-15}$ on 30 instances.
- *Theorem 2.*
  - The Markov fraction $\ge1/(3\sqrt n+1)$.
  - Re-derived $\gamma_t=q^{t-1}f_{t-1}j_t+q^tf_tbj_t+q^{t+1}f_{t+1}[3(n-j_t)-cnv]$.
  - The bounds $x_0n-w\le j_t\le x_0n$; the explicit $\eta_n=2\sqrt{3x_0}/(w-1)+(2\sqrt{3/x_0}+2)/\sqrt n$, uniform in $v$ (uses $A\le3$ and $0\le b\le2$).
  - The outer levels: $\gamma_0\ge qf_1nA$ (exact, no $o(1)$) and $\gamma_w>0$.
  - The diagonal congruence, and the trace coefficients $\le4n$ on the diagonal and $\le-n\delta/2$ off it.
  - The rank bound $\tau^{-x_0n}(1+3\tau)^n=2^{n[H(x_0)+x_0\log3]}$.
  - I found no gap.
- *Proposition 2.* Exact big integers: $50^{10000}<41^{10000}2^{2879}$; $n^n3^k<k^k(n-k)^{n-k}2^{14395}$; and the 8th-power form for $0.2878875$ ($115155$). Exact endpoint values of $A$ and $g$; $g''=-128$. Float $\lambda$-margins $0.00028/0.00025/0.00261/0.05136$, which agree with the Dec 13 referee.
- *Remark 3.* The identity $\lambda(\gamma_4(\delta))=3-4\delta$ was checked by hand, and the uniform recurrence is exactly the Krawtchouk three-term recurrence (checked by hand for $q=4$). The rational-interval bracket $(0.2845312,0.2845313)$ is certified.
- *Script.* New `code/certify_r4_schur.py` (standard library; numpy optional for section F). `python3 certify_r4_schur.py > certify_r4_schur.out.txt` runs in about 4 s and ends with "ALL CERTIFIED". It was run with the repo `.venv` Python (numpy 2.5.1).

**Primary sources this round.** See the log above: Samorodnitsky arXiv v1 (structure read via ar5iv); Friedman–Tillich and Navon–Samorodnitsky metadata via Crossref; arXiv listing for novelty. DGR remains inaccessible (403), and the $0.2845$-under-uniformity figure attributed to DGR in internal notes is **not** used in the paper. The paper derives $0.28453$ itself.

**Ledger rows added (see map).** Lemma 5 `NONE` (identities exact; (d) has a reported Lean proof in the sibling problem's support module, unmatched by me). Lemmas 6–7 and Theorem 2 `NONE` (Lean queue). Proposition 2 and Table III `NUMERIC` (`code/certify_r4_schur.py`). Remarks 3–4 are remarks.

**Full Paper vs Note (decided by contribution depth).** I propose **Full Paper**, for three reasons:
1. The paper now contains two independent, reusable techniques, the all-distribution Euclidean embedding and the frequency-adapted Schur/rank LP argument. Both address the same documented barrier (non-uniform marginals blocking minimum-distance arguments, DGR and DFCD §5).
2. Each technique sets new records. Together they improve 9 of the 10 tabulated entries. The $k=4$ record ($0.31477\to0.2879$) is the largest improvement on $R_4$ since 2020, and is within $0.0034$ of the method's uniform limit.
3. The two methods are compared structurally (Remark 4), and the Schur method points to a concrete route for $k\ge5$, including $k=6$ (Section VII, heuristic).

Against this: both results are constant improvements, the order of $R_k$ is untouched, and the $k=4$ gap $[0.0509,0.2879]$ remains wide. Significance is therefore borderline between 3 and 4. If the fresh referee scores it 3, the classification reverts to Note; the length (25 pp.) is not an argument either way.

**Scores (self, pending referee).** Correctness `4/5` (no Lean; every step re-derived, all numerics exact). Novelty `4/5`. Significance `4/5` (borderline). Exposition `4/5` (roadmaps for both methods; Lemma 5(d) and the certification are in appendices; Section VI's proof is long but each step is a single idea).

**Build.**
- `python3 scripts/check_papers.py --compile perfect-hashing-spherical-bound`: 0 errors. The 2 warnings concern other manuscripts (missing Lean modules for fix-free-kraft-extensions and strict-linear-iip-undecidability).
- `tectonic -X compile --keep-logs`: 0 overfull hboxes, 0 undefined references or citations, 25 pages. The only warnings are the template's newtxtext font-shape substitutions, which are unchanged from earlier rounds.
- `python3 scripts/stamp_paper_dates.py --check`: exit 0, no complaint for this slug (date line "Draft of December~13, 2026" matches `last_reviewed`).

## Known Limitations / Fatal Weaknesses (if any)

- No Lean formalization of any analytic result (blocking under §1.6), including the new Theorem 2 and Lemmas 5–7.
- Theorem 2's margin is thin ($0.2878875$ vs $0.2879$; row $\lambda$-margins $\approx2.5\cdot10^{-4}$), though it is exactly certified; its method cannot go below $\approx0.28453$ (Remark 3), and the $k=4$ gap to the lower bound $0.0509$ remains wide.
- Section VI is not yet refereed in fresh context (its mathematics was refereed once, in an internal note, before being written up here).
- (Resolved in Round 3) The $k=4$ row is now Theorem 2 ($0.2879$); $\rho_4$ is kept as a comparison.
- Theorem 1 uses the classical KL exponent; a 2026 technical report announces strict improvements (cited as unverified in Section VI).
- Gains are small and decay exponentially in $k$; the $k=6$ case is not improved; the order of $R_k$ is untouched.
- Comparison with published values is carried out only for $k\le13$; for $k\ge14$ improvement over Guruswami–Riazanov is expected (Remark 2) but not checked.
- $(b,k)$-hashing with $b>k$ is not treated.

## Concrete Next Steps

**Current (Round 3):** see `next_steps` in the frontmatter. Fresh-context referee of Section VI and Appendices C–D (blocking), Lean formalization (blocking), coordinator checks. The list below is the Round 2 list, kept for the record.

1. Lean 4 formalization of Lemmas 2–5 and Theorem 1 (planned PaperProofs module `PerfectHashingSpherical`), with Gårding concavity of $e_m^{1/m}$, Schoenberg's criterion, Maclaurin and the KL bound as explicit cited hypotheses if not available in Mathlib.
2. ~~Fresh-context adversarial referee pass (Pass 2)~~ done (Round 2). New blocking item: referee the internal $R_4<0.2879$ claim and settle the $k=4$ row (cite a write-up if it is published first).
3. Optional: read Gårding 1959 / Renegar 2006 and the DGR accepted manuscript first-hand.
4. Optional mathematical extensions that would move this toward a Full Paper: combine the embedding with prefix conditioning (target: beat 0.08475 at $k=6$); a stability version of Lemma 4; the $(b,k)$ case.
5. Coordinator re-verification (`stamp_paper_dates --check`, `check_papers --compile`, slug registration, site rebuild) before any validation.

### Round 4 — fresh-context referee (Section VI) (2026-12-13, independent referee agent, Pass 2)

Scope: Section VI (Theorem 2, Lemmas 5–7, Proposition 2, Remarks 3–4), Appendices C–D, their interaction with Sections I–II, Table I/abstract/README consistency, new references, format. Sections III–V were refereed in Round 2 and were only re-read for consistency. I did not read the attempt files behind Section VI before finishing my own audit; I read only the Lean statement of `LocalMatrix.lean`, after the audit.

**Line-by-line audit (all verified unless noted).**
- *Kernel (6), Lemma 5(a)–(c),(e).* $(\Pi D\Pi)_{ab}=d_a\delta_{ab}-\frac14(d_a+d_b)+\frac1{16}\sum d$ with $\sum d=4$ gives $K_{aa}=3-8e_a$ and $K_{ab}=-1+4(e_a+e_b)$. $d_a=2-4p_a\ge0.16>0$, so $\rank K=\rank\Pi=3$. $K_{aa}\ge3-8\cdot0.21=1.32$. (b): $8-16(e_a+e_b)=16(1-p_a-p_b)$. (c): $\sum p_aK_{aa}=3-8\sum(e_a+\frac14)e_a=3-8V$; $\cP$ is a simplex with vertices that are permutations of $(0.46,0.18,0.18,0.18)$, giving $V_{\max}=0.0441+3\cdot0.0049=0.0588$. (e): $K=4I-J$, $K\circ K=8I+J=2K+3J$.
- *Schur product and rank facts (Sec. II).* $A\circ C-B\circ C=(A-B)\circ C\succeq0$; tensored Gram vectors give $\rank(A\circ B)\le\rank A\rank B$; Cauchy–Schwarz on nonzero eigenvalues gives $(\tr G)^2\le\rank G\,\tr G^2$. All correct.
- *Appendix C.* Expansion identity (14), uniform identity, trace $0$ and Frobenius norm $V/2$ of $\Pi\operatorname{diag}(e)\Pi$ re-verified by my own sympy script (independent of the supplied one). Bound $\mu_1^2\le V/3$, so $m=4\sqrt{V/3}\le0.56$ and $32V=6m^2$. Completing squares: $32t^2-2ht\ge-h^2/32$, and the $D^{-1}$-weighted bound on $\one^\perp$ is valid because $D\succ0$ there ($s\ge0.44$) and $N$ commutes with $D$. Convexity in $\mu$ and the endpoint comparison $2m(\alpha^2/(1-m^2)-16)\ge0$ need $\alpha=12-h\ge4$; $h\le8\iff32V(4+4/s)\le8L$, worst case $24.63<27.52$. The optimum over $h$ is $-V(12+4s)^2/(Ls+32V)$, as claimed. **Wording error fixed:** "the chosen $h$ minimizes this expression" → "maximizes this lower bound". Discriminant quadratic: my own exact values are $4A_2C_2-B_2^2=18326579/390625$, $891/100$, $0$, $0$, with $A_2>0$ and double roots $m=2/11$ and $2/5$ for rows 3–4. Singular points re-checked exactly: at $(5,5,5,7)/22$ the eigenvalues of $M$ are $\{3108/605,48/11,0,\cdot\}$ and at $(1,1,1,2)/5$ they are $\{252/25,48/5,0,\cdot\}$, with determinant $0$ in both cases. As an independent float check, 50k random points of $\cP$ per row (Dirichlet with varied concentration) give a minimum eigenvalue $\ge1.5\cdot10^{-5}$.
- *Lemma 6 (puncturing).* Removal leaves $>\frac{41}{50}|C_m|$. $|C'|\ge4$ follows from $\log|C_0|\ge n_0c_0+2$ and $m+1\le n_0$. The deleted coordinate takes at most 3 values on $C'$, which gives hashing and injectivity. Termination at $n\ge1$, and $\log|C|\ge nR_0$ because $c_0<R_0$. Correct. The frequencies are those of the current code, and the final code has all frequencies in $\cP$.
- *Lemma 7.* Pull-back identity $(\Pi_iA\Pi_i^\top)\circ(\Pi_iB\Pi_i^\top)=\Pi_i(A\circ B)\Pi_i^\top$; combinatorics of $T\circ E_j$ ($j+1$ pairs per $(j+1)$-set; $j$ choices of $i\in S$; each $(j-1)$-set $U$ receives $\sum_{i\notin U}(3-cV_i)\ge3(n-j+1)-cnv$). The lowering to a common coefficient is valid because $K_U\succeq0$, whatever the signs.
- *Theorem 2.* Step 1: $R_0\to R_4\ge r>c_0$ (Prop. 2(i)); $n\ge\frac12\log M$. Step 2: Hansel with $k=4$, $h_M=(1-2/M)\log(M-2)$; the mean of $T_{xx}$ is $n(3-8v)$. Step 3: Markov applies ($T_{xx}\ge0$), giving $N\ge M/(3\sqrt n+1)$, and $\varepsilon_n\to0$. Step 4: I recomputed all three coefficients of $\gamma_t$ (shift $j_{t\pm1}=j_t\pm1$). $\gamma_0\ge qf_1nA>0$ and $\gamma_w>0$. Also re-derived: $j_t\in[x_0n-w,x_0n]$, $f_{t-1}\le2f_t$, $f_{t-1}+f_{t+1}=2f_t-2$, $f_t\ge w-1$, $A\le3$, $1/q\le\sqrt{3/x_0}$, $b\le2$. The bound $\gamma_t\ge nq^tf_t(\lambda-\eta_n)$ holds uniformly in $v$. Step 5: $\tr[(T\circ G-cG)G]\ge0$, and the diagonal coefficient is $\le4n$ (uses $\lambda\ge0$). The off-diagonal coefficient is $\le-n\delta/2$, with $\delta$ uniform over the finitely many rows. Step 6: $\rank F\le\sum_{j\le\kappa}\binom nj3^j\le\tau^{-x_0n}(1+3\tau)^n=2^{n[H(x_0)+x_0\log3]}$ with $\tau=x_0/(3(1-x_0))$. Contradiction. No gap.
- *Proposition 2 (independent 50-digit mpmath).* $\log_2\frac{50}{41}=0.286304$. $H(x_0)+x_0\log_23=0.28788741<0.2878875$, a margin of $9\cdot10^{-8}$ that is exactly certified by the integer comparison ($8\cdot50000\cdot0.2878875=115155$ exactly). Row margins $0.000279,0.000248,0.00261,0.0514$ match Table III. $g$ has leading coefficient $-64$, so the endpoint-plus-concavity argument is valid. The ranges cover $[0,0.0588]$.
- *Remarks 3–4.* $\gamma_4(\delta)$ and the equivalence with $2x+2\sqrt{3x(1-x)}>3-4\delta$ were checked numerically at the fixed point. Remark 4: $\|\varphi(a)-\varphi(b)\|^2=g_{ab}$ and energy $(3-8V)/16\le3/16=\FK_4/2$. **Hedge added** in Remark 3: "we expect this to be the limit…; if so, refining … could lower 0.2879 by at most 0.0034".
- *Discussion heuristic* ($k\ge5$ Schur extension) is labelled "(heuristic)", says "We have not carried this out", and is not claimed. OK.

**Scripts.** In a private venv (sympy/mpmath/numpy are not installed system-wide), all four scripts ran with exit 0, and their output is byte-identical to the shipped `.out.txt` files (`certify_r4_schur.py` 3 s).

**Sources (Round 4).**
- Samorodnitsky arXiv:2104.14587v1, proof of Th. 1.1 (pp. 10–12) read. $\varphi$ is supported on $B_r$ with $A\varphi\ge(n-2d+1)\varphi$, $\mathcal M=MDM^t$ is indexed by codewords with rank $\le|B_r|$, and the bound uses Cauchy–Schwarz on eigenvalues. The Section VI roadmap is faithful.
- Chailloux–Debris-Alazard arXiv:2405.07666v2, Th. 4 (pp. 21–22) read: $R^{(q)}(\delta)\le h_q(\gamma_q(\delta))$, $\gamma_q=\frac1q(q-1-(q-2)\delta-2\sqrt{(q-1)\delta(1-\delta)})$. This matches Remark 3.
- **Aaltonen 1990** (Discrete Math. 83) derives an LP bound in the nonbinary *Johnson* scheme and is cited in the literature as the source of the $q$-ary *second* MRRW bound. Citing it for the $q$-ary first LP bound was at best imprecise and was not checked first-hand. Removed from Remark 3 and from `references.bib`.
- Horn–Johnson: Sec. 7.5 = "The Schur product theorem" (Cambridge front matter). Locator changed from Th. 7.5.3 to Sec. 7.5.
- Navon–Samorodnitsky: DCG 41 (2009) and DOI confirmed (MaRDI/DBLP).
- Friedman–Tillich: title and author preprint confirmed. The SIAM volume and pages were already recorded from Crossref.
- The DGR author copy again returned HTTP 403.
- A novelty web search for 2025–2026 bounds on $R_4$ found nothing newer than DGR in the literature, apart from the author's own preprint.

**Consistency and format.**
- The abstract (245 words, no math displays or cites), Table I ($0.2879$, $6.8\%=1-0.2879/0.309011$), contributions list, README summary and Remark 3 agree.
- No repository leakage.
- 0 uncited and 0 missing bib keys after removing Aaltonen1990.
- IEEEtran 12pt onecolumn, `\thispagestyle{plain}`, `\markboth` short title, `\thanks` metadata and the Alphabet disclaimer are present.
- 25 pages. That length is justified by two methods plus four appendices; I see no padding, but Section VI Step 4 is dense.
- `python3 scripts/check_papers.py --compile perfect-hashing-spherical-bound`: exit 0, nothing flagged for this slug. The only warnings in the run concern two other manuscripts.
- `python3 scripts/stamp_paper_dates.py --check`: exit 0.

**Scores (binding).**
- Correctness `4/5`. The mathematics is complete and I found no gap. `5/5` is barred by §1.6: Lemmas 2–7 and Theorems 1–2 have no matched kernel-checked Lean declaration.
- Novelty `4/5`. The frequency-adapted kernels with exact Hansel geometry, the local Schur inequality for *non-uniform* kernels, and the Schur-product rank replacement of Fourier analysis on a non-homogeneous product space are new as far as my searches and the Round 3 searches show. The architecture itself is Samorodnitsky's.
- Significance `4/5`. $R_4$ is a classical problem (Fredman–Komlós, Arıkan, DGR). $0.31477\to0.2879$ is an 8.5% drop against the journal value, the largest since 2020, and it is within $0.0034$ of the method's uniform ceiling. Combined with Theorem 1 ($k=5,7$–$13$), the paper supplies a reusable bridge from Hansel-type inequalities to distance-type bounds.
- Exposition `4/5`. There are clear roadmaps, and the mechanics sit in Appendices C–D. Step 4 of the proof of Theorem 2 is dense but checkable.

**Classification: Full Paper.** It synthesizes two cohesive analytical advances with a reusable proof architecture (§2 "Full paper or note"). The classification rests on the contribution, not on the 25 pages.

**Strongest Case for Rejection.**
1. Theorem 2 is "the first LP bound in disguise". Its uniform-marginal limit is exactly the quaternary MRRW1 fixed point $0.28453$, so the paper cannot move past a 1977-era barrier. The real gap $[0.0509,0.2879]$ is untouched.
2. The improvement is constant-level and rests on four hand-tuned $(b,c)$ rows with exactly tight discriminants and a $9\cdot10^{-8}$ margin in Prop. 2(ii). The digit "0.2879" reflects the tuning, not structure.
3. The "best earlier" $k=4$ value ($0.309011$) is the author's own unrefereed preprint.
4. For $k\ge5$ the gains are 0.2–1.6% and decay like $e^{-k/2}$; $k=6$ is not improved.
5. No analytic result is machine-checked.

*Response:* (1) and (4) are honestly stated in the paper and bound Significance at 4, not 5. (2) Correctness does not depend on the margins, which are exact. (3) Table I and the abstract also compare with the journal value $0.31477$. (5) is the blocking item.

**Disposition.** `major-update`; target Full-Paper Preprint. The only blocking item is the Lean gate (§1.6). `LocalMatrix.lean` already states Lemma 5(d) verbatim and needs a coordinator kernel replay. Section VI should **not** be removed: there is no mathematical gap.

**Fixes applied in Round 4.**
- `main.tex`: Horn–Johnson locator changed to Sec. 7.5; Remark 3 citation changed to CDA Th. 4 only, with the Aaltonen citation removed; App. C "minimizes" → "maximizes this lower bound"; Remark 3 hedge added.
- `references.bib`: Aaltonen1990 entry removed.
- Recompiled; `main.pdf` refreshed.

