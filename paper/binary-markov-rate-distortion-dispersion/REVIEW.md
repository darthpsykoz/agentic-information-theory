---
paper: binary-markov-rate-distortion-dispersion
editorial_status: major-update
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Exact third-order expansion ln M* = n[h(p)-h(D)] + sqrt(nV) Q^{-1}(eps) + (1/2) ln n + O(1) for the binary symmetric Markov source under Hamming distortion, uniformly for D in [d0, D_c]. This settles the open achievability half of Krishnamachari's dispersion conjecture on (0, D_c]. Also proved: the converse uniformly on compacts of (0,1/2), achievability in an O(n^{-1/2}) window above D_c, and R(D) <= SLB + C_p (D-D_c)^2. Pass 2 (fresh-context adversarial referee) re-derived every proof line by line and found no mathematical error; fixed citation/positioning defects (Tan's distortion range and proof method, Gray's 1969 cone argument now cited for Lemma 1, Kontoyiannis 2000 added, Kostina-Verdu numbering version stated). Referee scores C4/N3/S3/E3: a borderline Note pending Lean."
next_steps: "(1) Blocking: Lean 4 formalization of every NONE row, starting with Lemma 1 (finite algebra), Lemma 2 and the finite-n Shannon lower bound. (2) Optional: read Gray 1970/1971 (IEEE versions) and Berger 1977 if legitimate access appears; the 1969 USC report (Gray's thesis) was read in Pass 2 and is cited. (3) Optional: confirm Kostina-Verdu theorem numbering against the IEEE version (arXiv v2 of Jan 2012 and v3 agree on every number cited)."
tags: [lossy-compression, finite-blocklength, dispersion, third-order-asymptotics, binary-markov-source, hamming-distortion, rate-distortion, hidden-markov]
---

# Peer Review & Editorial Ledger: `binary-markov-rate-distortion-dispersion`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Two review passes done (drafting + fresh-context adversarial referee). No mathematical error was found in Pass 2. Lean is pending; Gray 1970/1971 (IEEE versions) and Berger 1977 remain unread, but Gray's 1969 report (the source of the 1970 result) was read and is now cited for Lemma 1.
- **Preprint category:** Note Preprint. Justification by contribution depth: the paper gives one focused, tight special-regime result. It is the exact third-order term, hence also the dispersion, for one canonical source with memory on the range where the first-order answer is known. It adds a converse, a shrinking window above the threshold and one reusable lemma. It is not a general theory, and it says nothing about the open first-order problem above $D_c$.
- **Pass-2 referee scores (independent, fresh context; these supersede the drafter's self-scores below):**
  - **Correctness & Rigor:** `4/5`. Every theorem, lemma and constant was re-derived line by line (see the Pass 2 log). No gap found; capped at 4 because nothing is Lean-verified.
  - **Originality & Technical Novelty:** `3/5`. As far as the referee could find, this is the first exact second- and third-order characterization of fixed-length excess-distortion lossy compression for a discrete source with memory. The novelty of Lemma 1 is weaker than the draft suggested: Gray's 1969 proof is an invariant-cone argument for 2×2 signed matrices, which implicitly gives a nonnegative two-state representation. Lemma 1 is the explicit probabilistic version, and the posterior-shell technique built on it is new.
  - **Significance & Scope:** `3/5`. The result closes an explicitly open conjecture on (0, D_c], with an O(1) remainder. It is confined to the regime where the Shannon lower bound is tight and the backward channel is a BSC, so in effect the memoryless proof architecture survives. Nothing is said at fixed D > D_c.
  - **Clarity, Conciseness & Exposition:** `3/5`. It is clear and complete, with good barrier/ingredient framing. It is dense and long for a Note (18 pp. in 12pt one-column), and the constants bookkeeping in Section VI is heavy.
- **Drafter self-scores (Pass-1 drafter, NOT an independent referee pass):**
  - **Correctness & Rigor:** `4/5`. Every step is written out and re-derived, including the steps the source attempt left at sketch level: the Fourier atom bound with an explicit constant, the binomial local lower bound via Robbins and kl ≤ χ², and the explicit choices of τ, δ0, C7 and c5, with the 1 ≤ j ≤ N−1 check. The exact identities of Lemma 1 are machine-checked for five rational parameter sets. Capped at 4 because nothing is Lean-verified.
  - **Originality & Technical Novelty:** `3/5`. This is the first lossy third-order expansion for a source with memory that we could find; the earlier entries are second-order or converse-only. It settles the achievability left open by Krishnamachari v4. The random-coding framework is standard (Kostina–Verdú Thm. 10 / Cor. 11). What is new is the hidden-Markov backward representation, together with the posterior-shell technique carried out at each transition count. Lemma 1's novelty is uncertain until Gray (1970/1971) is read.
  - **Significance & Scope:** `3/5`. The source is the canonical test case and the expansion is sharp to O(1). However, the result lives where R(D) was known since 1970. Above D_c it is valid only in an O(n^{-1/2}) window, where R − SLB is O(1/n) anyway.
  - **Clarity, Conciseness & Exposition:** `3/5`. It has a roadmap, a barrier/ingredient subsection, a quantitative table, and routine lemmas moved to the Appendix. It is 18 pages in the 12pt one-column format, which is dense and somewhat long for a Note. A Pass-2 referee may raise this to 4.
- **Standalone compliance:** grep-checked: `main.tex` and `references.bib` contain no repository paths, agent names or catalog vocabulary. The repository is mentioned only in `\thanks` and in one closing remark on supplementary verification code.
- **Build check:** `python3 scripts/check_papers.py --compile binary-markov-rate-distortion-dispersion --strict-bib` reports no error or warning for this slug: 0 undefined references or citations, 0 overfull hboxes. The run's global error count (5 at the last run) comes entirely from other, in-progress paper directories (missing files). `stamp_paper_dates.py --check` exits 0.

## Strongest Case for Rejection (Mandatory Adversarial Check)

**Pass-2 referee's own case.** On [0, D_c] Gray's backward channel is an exact BSC(D), the d-tilted information collapses to the source self-information minus nh(D), and the converse is a direct change of measure to a BSC around each codeword. Both halves therefore follow the memoryless template: Kostina–Verdú random coding plus an n^{-1/2} local bound on ball probabilities, and a two-dimensional lattice local limit bound for the converse. The only source-specific work is the lower bound on Q(B_k(x)). There the key structural fact, a nonnegative two-state realization of the reconstruction law, is already implicit in Gray's 1969 invariant-cone proof (read in Pass 2). A strict editor could therefore call the paper "Tan's theorem along one Markov path, made possible by a reformulation of Gray's 1969 argument", and note that the result is silent exactly where the problem is hard (fixed D > D_c). The window result above D_c is cosmetic, because n(D − D_c)^2 = O(1) there. The quadratic excess bound is crude.

**Why the referee still keeps it as a Note (N3/S3, not archive).** The conjecture was explicitly open in the most recent primary source (Krishnamachari v4, Nov 2026, "Matching achievability remains open"). The O(1) remainder is sharper than the conjectured o(n^{-1/2}). The proof is self-contained and checked. The explicit fair-flip structure, not merely the existence of a cone, is what makes the posterior-shell lemma work, and that technique is new. A score of 2 on Novelty or Significance would require a prior proof of the dispersion achievability for this source, and the referee found none (search log below).

**Pass-1 drafter's case (kept for the record).**

The theorem lives on the distortion range where the first-order problem was solved in 1970. In effect it is "Tan's third-order theorem for one Markov path". A strict editor may call it incremental: the outer structure is a textbook application of the Kostina–Verdú random-coding bound and a change-of-measure converse. The only genuinely new object is the two-state backward representation (Lemma 1), and it may already be implicit in Gray (1970/1971) or Berger (1977), which the drafter could not read. The construction is specific to the binary symmetric chain. The window result above D_c is weak, because n(D − D_c)^2 = O(1) there. The quadratic bound R ≤ SLB + C_p(D − D_c)^2 is crude, and the true excess is believed to be far smaller. The memoryless comparison point (Tan 2026) is itself an unrefereed preprint one month old.

**Why it is not fatal (for a Note).** The question is explicitly open in the most recent primary source: Krishnamachari v4, Nov 2026, writes "Matching achievability remains open". The result is sharp to O(1), which is stronger than the conjectured o(n^{-1/2}) rate statement. The proof does not rely on Tan's preprint: it is self-contained apart from classical inequalities and Kostina–Verdú Thm. 10. The barrier is real. The optimal codebook law is neither product nor Markov, so the type-class method of the memoryless proofs does not apply. Lemma 1 converts the problem into a local limit problem for a posterior error count. Even if Lemma 1 turns out to be in Gray's work, the dispersion/third-order theorem stays new, with Lemma 1 cited instead of claimed. The residual risk is Novelty/Significance at 3, which is the Note threshold. A score of 2 on either axis would mean archive.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Numbers are as printed in `main.pdf` (see `labels.json`). No Lean module exists yet.

| Stated result in `main.tex` | Backing proof / certified script | Verdict |
|---|---|---|
| Theorem 1 (third-order expansion on [d0, D_c]) | Theorems 2 + 3 | `NONE` (pending Lean) |
| Theorem 2 (converse, compacts of (0,1/2)) | Sec. V | `NONE` (pending Lean) |
| Theorem 3 (achievability on [d0, D_c+δ0]) | Sec. VI | `NONE` (pending Lean) |
| Proposition 1 (R = SLB on [0,D_c]; R ≤ SLB + C_p(D−D_c)^2) | Secs. IV, VII; first part is Gray's theorem (`CITED`), reproved | `NONE` (pending Lean) + `CITED` |
| Corollary 1 (window expansion centred at nR(D)) | Sec. VII | `NONE` (pending Lean) |
| Lemma 1 (two-state backward representation) | Sec. IV. Exact rational spot-checks: `code/verify_two_state_exact.py` (√ρ ∈ {1/3,1/2,3/5,2/3,4/5}, d ∈ {D_c/2, D_c}, n ≤ 8) and, written independently in Pass 2, `code/referee_independent_checks.py` Part 1 (√ρ ∈ {1/4,2/5,3/4,5/7,7/8}, d ∈ {D_c/3, 2D_c/3, D_c}, n ≤ 6; parts (a)–(d) including the conditional-independence claims, lag-j correlations, threshold) | `NONE` (pending Lean); identities spot-checked exactly (not a proof of the general statement) |
| Lemma 2 (binomial atoms: Fourier upper bound, local lower bound) | Appendix; float spot check `code/referee_independent_checks.py` Part 3 (max atom/bound 0.634 for (a); bound/atom ≤ e^{-0.046} for (b), N ≤ 400) | `NONE` (pending Lean) |
| Lemma 3 (transition-count atom; joint atom of (F, d_H)) | Appendix | `NONE` (pending Lean) |
| Lemma 4 (score quantiles via Berry–Esseen) | Appendix; Berry–Esseen via Kostina–Verdú Thm. 13 / Feller XVI.5 | `NONE` + `CITED` |
| Lemma 5 (posterior shell bound) | Sec. VI | `NONE` (pending Lean) |
| Lemma 6 (random coding) | Kostina–Verdú Thm. 10 / Cor. 11; one-line proof in text | `CITED` + proved |
| Printed value D_c(1/4) ≈ 0.0286 | `code/verify_two_state_exact.py` and `code/referee_independent_checks.py` Part 2 (independent integer enclosure of √2 at scale 10^30; D_c ∈ [0.028595479209, 0.028595479209]) | `NUMERIC` |
| Table II (Monte Carlo) | `code/mc_random_coding.py`, output `code/mc_random_coding_output.txt`; three rows recomputed in Pass 2 with another seed and an algorithm that does not use the sphere identity (`code/referee_independent_checks.py` Part 4: −1.287, −0.856, −1.440 for (D,n) = (0.02,100), (D_c,100), (0.02,400), each inside the printed batch range) | simulation, labelled as such in the text, not a result |

Remarks: Remark 1 (Krishnamachari's conjecture on (0,D_c]; differentiability of R at D_c) follows from Theorem 1 and Proposition 1 by a two-line squeeze argument written in the remark. Remark 2 (sign contrast with lossless; constants blow up as d0 → 0) is descriptive. Remark 3 (novelty caveat for Lemma 1). Remark 4 (crudeness of C_p). Remark 5 (exact spot-checks, supplementary code).

## Primary-Source Literature Verification Log (Mandatory per §1.3)

Checked 2026-12-14 by the Pass-1 drafter through arXiv abs/PDF/HTML pages, OpenAlex, an author-hosted proceedings PDF and the author's publication list. No shadow libraries were used.

| Reference | Version inspected | URL | Statements checked |
|---|---|---|---|
| Tan, arXiv:2611.13573 | v1 (10 Nov 2026; only version), abs page + HTML; full PDF text re-read in Pass 2 | https://arxiv.org/abs/2611.13573 | Title, sole author, date verified. Thm. 1: finite-alphabet DMS, bounded distortion, D_min < D < D_zr, ln M* = nR + √(nV)Q^{-1}(ε) + ½ ln n + O(1), natural logs; achievability uses Kostina–Verdú Thm. 10 with an i.i.d. codebook and type-class ball bounds. Memoryless only; no Markov sources. **Pass 2:** Thm. 1 (eq. (20)) holds for D_min(P) < D < D_zr(P) (zero-rate threshold), uniformly for ε in compacts; achievability uses i.i.d. codewords from q* and the Yang–Zhang product-ball estimate plus the Pinelis–Molzon delta method, not type counting. Table I range and Sec. I-B wording corrected accordingly |
| Kostina–Verdú, IEEE T-IT 58(6):3309–3338, 2012 | arXiv:1102.3944v3 (4 Feb 2014, post-publication), full PDF text | https://arxiv.org/abs/1102.3944 | Def. 2 and eq. (4) (M*); Thm. 7, Thm. 8 (converses); Thm. 9 (exact random coding); **Thm. 10** (ε ≤ inf_{P_Y} E[(1−P_Y(B_d(X)))^M], general source, "holds in full generality"); **Cor. 11** (exp form, used as Lemma 6); Thm. 12 (Gaussian approximation; restriction (i) stationary memoryless; remainder (84)–(85): −½ log n/n + O(1/n) ≤ θ ≤ C log n/n + log log n/n + O(1/n)); Thm. 13 (Berry–Esseen, citing Feller XVI.5 Thm. 2); **Thm. 23** (BMS, 0 < d < p: O(1/n) ≤ θ ≤ ½ log n/n + log log n/n + O(1/n), eqs. (150)–(151)); eq. (88) (lossless −½ log n). This is the mandated citation repair: KV do not prove the exact ½ log n term. The paper cites Tan for the memoryless exact term and frames Theorem 1 as the Markov analogue. The IEEE version was not seen; the Caltech author copy returned HTTP 403 to the earlier referee. Numbering is cited from arXiv v3. **Pass 2:** downloaded arXiv v2 (23 Jan 2012, pre-publication) and v3 (4 Feb 2014, journal-ref set). Both are 30 pages, the same length as the journal's pp. 3309–3338, and the numbers of Thm. 10, Cor. 11, Thm. 12, Thm. 13, Thm. 23, eqs. (88), (150), (151) agree. The bib entry now carries the note "Theorem and equation numbers as in arXiv:1102.3944v3" |
| Krishnamachari, arXiv:2603.07435 | v4 (19 Nov 2026), HTML (v1–v3 are a different shorter note) | https://arxiv.org/html/2603.07435v4 | Abstract ("We conjecture that the limit is the operational dispersion… Matching achievability remains open"); Prop. 10 (low-distortion converse: liminf √n(R*(n,D,ε)−R(D)) ≥ √ν Q^{-1}(ε) for 0 < D ≤ D_c, no stated remainder); Conj. 1 (R* = R + √(V_hier/n)Q^{-1} + o(n^{-1/2}) at differentiability points); V_hier = ν up to D_c; reconstruction law given only by the signed inversion formula q_D(y) = (1−u)^{-K} Σ (−u)^{d(x,y)} P_K(x), no hidden-Markov description; D_c formula; no third-order term |
| Tian–Kostina, IEEE T-IT 65(10):6355–6384, 2019 | arXiv:1804.09418v4 (24 Sep 2019), PDF | https://arxiv.org/abs/1804.09418 | Thm. 1, eq. (56): R(n,d,ε) = R_U(d) + √(V_U/n)Q^{-1}(ε) + o(1/√n) for d ∈ (0, d_max); Thm. 7, eq. (77): converse with −log n/(2n) + O(1/n) |
| Tasci–Kostina, arXiv:2602.09176 | v3 (25 Nov 2026), abs + HTML | https://arxiv.org/abs/2602.09176 | Thm. 1 (independent non-identically distributed, remainder O(log n/n)); Cor. 2 (Gaussian with memory); Cor. 3 (Gaussian AR, d ∈ (0, d_flat), O(log n/n)). No discrete or binary Markov sources |
| Jalali–Weissman, Proc. ISIT 2007, Nice, pp. 571–575 | published proceedings PDF (Stanford author page) | https://web.stanford.edu/~tsachy/pdf_files/New%20Bounds%20on%20the%20Rate-Distortion%20Function%20of%20a%20Binary%20Markov%20Source.pdf | Eq. (7): R(D) = H_b(q) − H_b(D) for 0 < D < D_c, attributed to Gray's "Information rates of autoregressive processes" (their ref. [4]); D_c formula. Pages from OpenAlex (doi:10.1109/ISIT.2007.4557286) |
| Ingber–Kochman, Proc. DCC 2011, pp. 53–62 | arXiv:1102.2598v1 abstract only; pages and DOI via OpenAlex | https://arxiv.org/abs/1102.2598 | Dispersion of lossy source coding for DMS (cited only for the second-order term, no theorem number) |
| Gray, USCEE Report 369, "Information rates of autoregressive sources", Univ. Southern California, Aug. 1969 (Gray's dissertation) | **Read in Pass 2**: full scanned PDF, legitimately hosted by USC SIPI, Ch. IV (report pp. 54–71) | https://sipi.usc.edu/reports/pdfs/Scanned/USC-EE-369.pdf | Source u_n = z_n ⊕ u_{n−1} with u_0 = 0 (not stationary start). Eqs. (4.7)–(4.12): Shannon lower bound R_u ≥ H(α) − H(D). Eqs. (4.13)–(4.20): backward-channel input weights via the signed inversion formula w = (1−e^{−ρ})^{−1}{(−e^{−ρ})^{W(k⊕j)}}Q. Eqs. (4.22)–(4.24): 2×2 signed recursion matrices M_0, M_1 = G M_0 G. Eqs. (4.25)–(4.47): nonnegativity holds iff an invariant cone exists, iff the eigenvalues of G M_0 are real. Eqs. (4.48)–(4.52): R_u = R_z on [0, D_c] and R_u > R_z above, with D_c = 1/10 at α = 3/8, which matches the paper's D_c at √ρ = 1/2. **No hidden-Markov / fair-flip description**, but the cone argument implicitly yields a nonnegative two-state representation. Now cited as [Gray69, Ch. IV] in Remark 3, and the priority disclaimer is strengthened |
| Gray, IEEE T-IT IT-16(4):412–421, Jul. 1970 | **NOT obtained** (closed access per OpenAlex; no author copy). Bibliographic data from Gray's own publication list (ee.stanford.edu/~gray/publications.pdf) | — | Cited for R = SLB on [0, D_c] via the attribution in Jalali–Weissman eq. (7). **Not checked for a hidden-Markov description of the backward-channel input (blocking for Lemma 1 novelty)** |
| Gray, IEEE T-IT IT-17(2):127–134, Mar. 1971 | **NOT obtained** (closed access; no legitimate copy found) | — | Cited as "see also" for the finite-state generalization (title and abstract-level descriptions only). Same blocking check |
| Berger, IEEE T-IT IT-23(1):52–59, Jan. 1977 | **NOT obtained** (closed; DOI 10.1109/TIT.1977.1055654 via OpenAlex) | — | Cited only for "explicit bounds above D_c" (title). Same blocking check |
| Kontoyiannis, IEEE T-IT 46(1):136–152, Jan. 2000 (added in Pass 2) | published version, author copy (dpmms.cam.ac.uk/~ik355/PAPERS/redJ.pdf) | https://www.dpmms.cam.ac.uk/~ik355/PAPERS/redJ.pdf | Abstract and Sec. II-D "Sources with Memory": general pointwise lower bound (lossy Barron's lemma, Thm. 6) and achievability (Thm. 8) for arbitrary sources, with variable-length codes at a fixed distortion level; remark that the optimal measures Q_n are "apparently hard to characterize" in general. No fixed-length excess-distortion dispersion for Markov sources. Bibliographic data via Crossref (doi:10.1109/18.817514) |
| Feller, vol. II, 2nd ed., 1971 | not read; Berry–Esseen used in the form restated by Kostina–Verdú Thm. 13 (which cites Feller XVI.5 Thm. 2) | — | Cited by section only |
| Hoeffding, JASA 58(301):13–30, 1963 | bibliographic data via OpenAlex; standard statements | — | Hoeffding's inequality and lemma (no theorem numbers cited) |
| Robbins, Amer. Math. Monthly 62(1):26–29, 1955 | bibliographic data via OpenAlex; standard statement 1/(12m+1) < θ_m < 1/(12m) | — | Only the upper bound θ_m < 1/(12m) and θ_m > 0 are used |

**Novelty search (2026-12-14).** Searches combined "binary symmetric Markov source", "lossy compression", "finite blocklength", "dispersion", "second-order/third-order" and "Hamming". Further queries targeted Watanabe and Kontoyiannis on lossy Markov second-order results. They found no single-path dispersion achievability or third-order term for this source. The nearest works are Krishnamachari v4 (converse only), Tian–Kostina and Tasci–Kostina (Gaussian sources), and Kontoyiannis 2000 (pointwise redundancy, mainly memoryless; not cited). No Watanabe paper on lossy Markov second-order coding was found. Avram–Berger, "On critical distortion for Markov sources" (IEEE T-IT 31(5), 1985), was found by title only and not read or cited. The overlap/gap results above D_c from the source attempts are deliberately excluded (the referee scored them N2/S2).

## Provenance (internal; names allowed here only)

- Main results: `attempts/binary-markov-rate-distortion/2026-12-13-codex-scheduled-dispersion.md` (Claims 1–2).
- Independent audit: `attempts/binary-markov-rate-distortion/2026-12-14-claude-opus-5-5-referee.md` and `code/referee_dispersion.py`. It found no mathematical error, scored the bundle C4/N3/S3/E3, recommended a Note, gave the allowed-content list (followed exactly) and the citation repair (applied).
- Drafter additions and completions (Pass 1):
  1. Lemma 2(a) with the explicit constant ½√(π/(ηm)); the attempt only sketched Fourier inversion.
  2. Lemma 2(b), the binomial local lower bound via Robbins and kl ≤ χ². The attempt said "Stirling + compact interval". The χ² bound removes the need for a compact interval, and 1 ≤ j ≤ N−1 is checked explicitly.
  3. Explicit τ, δ0 = min{pd0/8, (p−D_c)/2}, C7 = 6/(pd0(1−d0)), c5 = min{3/2, p²/(2τ)}. The attempt left δ, τ "sufficiently small".
  4. The tilt balance constant η1 = d0/e, derived via Lemma 1(d).
  5. Lemma 3, with the triple-reveal arguments written in full: equal and unequal probabilities in [2η(1−η), 1−2η(1−η)], and Hoeffding for both counts.
  6. The ln w_d(k) ≤ −nh(D) + s_{d0} bound above D_c via concavity of h. The attempt said "δ can be chosen so that…".
  7. Subadditivity of nR_n, so that the limit R(D) exists.
  8. An explicit constant C_p = 6/(pD_c(1−D_c)) in Proposition 1.
  9. D_c = (1−√ρ)²/(2(1+ρ)), which makes D_c rational for rational √ρ.
  10. Differentiability of R at D_c, in Remark 1.
  11. The Monte Carlo table, rerun with 16000 samples and a fixed seed.

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 drafting agent)

- **Mathematical correctness:** every step re-derived during drafting.
  - Converse lattice sums: the integrand is ≤ e^{−au−s_D t} with f0 the first lattice point above b.
  - Quantile choice: β_κ = √V(κ + B0√2)/φ_ε, and the two mean-value inequalities.
  - Tilted law: only Z changes; d_s ∈ [d0/e, 1 − 1/(1+e)].
  - Chernoff with s = ±2√(t/n), giving e^{−3t/2}.
  - Hoeffding bound for N_H < pn/2.
  - Chebyshev for W.
  - Range checks giving 1 ≤ j ≤ N−1.
  - Exponent constant C7.
  - Lattice sums in (12): at most n terms with t_f = τn.
  - ln⌈y⌉ ≤ ln y + ln 2 once y ≥ 1, which holds because D_c + δ0 < p.
  - The Proposition limit v/n → (D−D_c)².
  - The test-channel entropy bound.
  - The window corollary with d1 = D_c + δ0 < 1/2.
  - Lemma 1 algebra (rank-one G_x, u_x·u_{x'} = 2(1+ρxx'), fair flips), also checked exactly by script.
- **Issues found and fixed relative to the source attempt:**
  - The citation framing was repaired (see the log).
  - "Constants degenerate as d0 → 0, as they must" was removed as unjustified. Near D ≈ 1/(2n), L_n(D) and the lossless expansion can agree to O(1), so no necessity claim is made.
  - The "operational dispersion conjecture" statement is restricted to (0, D_c], with D_c included via the differentiability squeeze.
- **Not included (per referee):** the overlap bundle (O1–O3) and any claim about R(D) at fixed D > D_c beyond Proposition 1.
- **Formatting:**
  - IEEEtran 12pt one-column with `newtxtext`, no amsthm.
  - `\thispagestyle{plain}`, `\IEEEPARstart`, `\markboth` short title, hyperref metadata.
  - Abstract of 250 words, with no math displays, citations or refs.
  - IEEEkeywords present.
  - Acknowledgment: AI agents under human direction, cross-checked by independent AI referees, exact-arithmetic identities, Lean pending, no human review, verbatim Alphabet disclaimer.
  - 13 BibTeX entries, all cited.

### Round 2 — Pass 2 (fresh-context adversarial referee, 2026-12-14)

The referee did not write the paper. It re-derived every statement from `main.tex` alone before reading the drafter's scripts.

**Checks performed (all passed unless noted):**

- **Lemma 1.**
  - The nonnegativity threshold z ≥ 2r/(1+ρ) is equivalent to d ≤ D_c, and both closed forms of D_c agree.
  - A_{+1} + A_{−1} = T.
  - G_x = (1−d)A_x + dA_{−x} = ¼u_x u_xᵀ: the diagonal gives (1+ρ+2xr)/4, the off-diagonal (1−ρ)/4 = (1−xr)(1+xr)/4.
  - u_x·u_{x'} = 2(1+ρxx'), and the product telescopes to P_n with exact powers of 2.
  - (c): the posterior of (Y_i) given (h,x) is a product, and the flip-edge emission p/2 is symmetric, so Z_i ~ Bern(d).
  - (d): pairs (Y_i, X_i) are independent given H, with X_i = BSC(d')(Y_i).
  - Exact rational checks at five new √ρ values, three values of d and n ≤ 6 (`code/referee_independent_checks.py` Part 1). The lag-j correlation ρ^j/(1−2d)^2 used in Sec. I-B was also verified.
- **Converse (Theorem 2).** It does **not** use Kostina–Verdú's d-tilted-information converse, so no memorylessness assumption is imported. It is a self-contained change of measure.
  - Union bound over codeword balls.
  - Rewriting P_n on B_k(y) under W_y = BSC(D) around y, with w_D(j) = w_D(k)e^{s_D(k−j)}.
  - Integrand ≤ e^{−au−s_D t}, with i(x) affine increasing in F.
  - The joint atom bound of Lemma 3(b) with η = d0 needs D ∈ [d0, 1−d0], which holds because d1 < 1/2.
  - ln w_D(k) = −nh(D) + θs_D, and κ = 1 in Lemma 4.
  - All constants depend only on (p, ε, d0, d1), so the bound is uniform in D. (On [0, D_c] the bound coincides with the d-tilted-information converse, because R_n(D) attains the finite-n SLB with a BSC backward channel for every n, by Lemma 1.)
- **Lemma 2.**
  - (a): |φ_i|^2 = 1 − 4q(1−q)sin^2(u/2), with 4q(1−q) ≥ 2η and sin^2(u/2) ≥ u^2/π^2; the Gaussian integral gives ½√(π/(ηm)).
  - (b): Robbins gives N! ≥ √(2πN)(N/e)^N and j! ≤ √(2πj)(j/e)^j e^{1/12}. Also λ(1−λ) ≤ ¼, and Jensen gives kl ≤ ln(1+χ^2) ≤ χ^2.
  - Float spot checks (Part 3).
- **Lemma 3.**
  - m = ⌊n/3⌋ ≥ n/6 for n ≥ 4 (checked n = 4,…,8, general (n−2)/3 ≥ n/6).
  - The equal-triple probability lies in [2η(1−η), 1−2η(1−η)].
  - Hoeffding exponent mη^2/2.
  - Triple increments (1,0), (1,2), (0,2)+(1,−2), and the injectivity of (N0, N+) ↦ (N0+N+, 2N+) (and of the symmetric case with −2N−).
  - Product bound (π/(4η))(m^2η^2/8)^{−1/2}.
- **Lemma 4.**
  - The Berry–Esseen form for n−1 i.i.d. terms.
  - The mean-value step needs β_κ/σ_n ≤ 1, which n_κ ensures.
  - (κ + B0√2)/√(n−1) − B0√2/√n ≥ κ/√n.
  - |μ_n + σ_nQ^{−1} − nh(p) − √(nV)Q^{−1}| ≤ ln2 + √V|Q^{−1}|.
- **Lemma 5 (posterior shell).**
  - Step 1: the tilt by e^{sK} changes only the Z-law, to Bern(d_s). We have d_s ≥ d/e ≥ d0/e and 1 − d_s ≥ 1/(1+e) > d0/e. Hoeffding's lemma gives e^{ns^2/8}, and conditional Jensen applies because F is (H,X)-measurable.
  - Step 2: s = ±2√(t/n) with |s| ≤ 1 because t ≤ n/4, giving e^{−3t/2}. The N_H term goes by Hoeffding, e^{−p^2n/2} ≤ e^{−p^2t/(2τ)}. Then 1{x∈E} ≤ 2Pr(B|x), so C6 = 6C2. (Cosmetic: since τ ≤ p^2/64, c5 = 3/2 always.)
  - Step 3: |j − Nd| ≤ (pd0n/8 + 1) + pd0n/8 + √n, with Nd ≥ pd0n/2 and N(1−d) ≥ pn/4 ≥ pd0n/2, so 1 ≤ j ≤ N−1 for n ≥ n0. Also (a+b+c)^2 ≤ 3(a^2+b^2+c^2), Nd(1−d) ≥ (pn/2)d0(1−d0), and C7 = 6/(pd0(1−d0)). Finally c_* = (1/2)(3/4)e^{−1/6}√(2/π)e^{−C7}.
- **Lemma 6 (random coding).** Kostina–Verdú Thm. 10 is stated for an arbitrary source (eq. (70), the infimum over P_Y independent of X), so it is valid for P_n. The paper also proves the needed form in two lines.
- **Theorem 3.**
  - |k − nd| ≤ n(D−D_c)_+ + 1 and v ≤ 2n(D−D_c)_+^2 + 2/n.
  - M·Q(B_k(x)) ≥ c_* e^{g_f − C7 t_f} ≥ c_* e^{g_f/2}.
  - Lattice sums: the t_f = τn terms are at most n in number, and n e^{−c5τn} ≤ 1/(ec5τ).
  - P_n(F = f) ≤ √(π/(pn)) for n ≥ 2.
  - C9 is independent of b, D and n.
  - The concavity bound on ln w_{D_c}(k) + nh(D) holds above D_c.
  - U_n ≥ 0 because D_c + δ0 < p ≤ 1/2, and ln⌈y⌉ ≤ U_n + ln 2.
  - The final constant has the form K(1 + n(D−D_c)_+^2), with K depending only on (p, ε, d0).
- **Proposition 1.**
  - Subadditivity: I(X; Y, Y') ≤ I(X^n; Y) + I(X_{n+1}^{n+m}; Y') because H(Y'|X, Y) = H(Y'|X_{n+1}^{n+m}). Fekete then applies.
  - SLB via concavity and monotonicity of h.
  - First part: H(X^n|Y^n) = nh(D).
  - Second part, with b_n = μ_n + n^{2/3}:
    - Chebyshev gives Vn^{−1/3}.
    - The test-channel construction has d_H ≤ k always, and H(Ŷ) ≤ ln2 + ln M_n + ε'_n n ln2.
    - v/n → (D−D_c)^2.
    - C_p = 6/(pD_c(1−D_c)) is exactly C7 at d0 = D_c, and δ_c = δ0 at d0 = D_c.
- **Corollary 1 and Remark 1.**
  - The window needs An^{−1/2} ≤ min{δ0, δ_c}. The converse is applied with d1 = D_c + δ0 < 1/2.
  - The squeeze gives differentiability of R at D_c with R'(D_c) = −s_{D_c}.
  - Bits conversion ν = V/ln^2 2.
  - The conjecture statement matches Krishnamachari v4 (failure event "fraction of errors exceeds D", as in the paper's definition).
- **Monte Carlo.** Table II is labelled as a simulation, is not used in any proof, and its caption states the batch ranges. An independent recomputation of three rows (different seed, direct ball recursion) landed inside the printed batch ranges (see the map above). It drifted 0.15–0.2 below the pooled values, which is consistent with the stated Monte Carlo noise.
- **Printed numerics.** D_c(1/4) = (3−2√2)/6 ≈ 0.0286 was enclosed independently. No other numerical constant is printed.

**Defects found and fixed in Pass 2:**

1. Table I listed Tan's range as (D_min, d_max). Tan's Thm. 1 holds for D_min < D < D_zr (zero-rate distortion). Corrected, with D_zr defined in the caption and in the introduction.
2. Sec. I-B said Tan bounds ball probabilities "by type counting". Tan uses product-measure ball estimates (Yang–Zhang) with a delta-method normal approximation. The wording is corrected.
3. Remark 3 (novelty of Lemma 1) did not engage with Gray's actual proof. Gray's 1969 USC report (his dissertation; it contains the binary Markov result) was read. It proves nonnegativity of the backward-channel input via a signed inversion formula and an invariant cone for 2×2 signed matrices, which implicitly yields a nonnegative two-state representation. Remark 3 now cites [Gray69, Ch. IV], explains this, and strengthens the no-priority statement. New bib entry `Gray69`.
4. Prior-art positioning omitted results for sources with memory beyond the Gaussian ones. Kontoyiannis 2000, Sec. II-D (general pointwise bounds for arbitrary sources; the optimal measures are "hard to characterize") was added to Sec. I. New bib entry `Kontoyiannis00`.
5. Kostina–Verdú theorem numbering: the published IEEE version is inaccessible, but arXiv v2 (Jan. 2012, pre-publication) and v3 agree on every cited number. A bib `note` now states that the numbering follows arXiv:1102.3944v3.
6. The appendix remark on exact checks now also records the independent check set and states that finite checks do not replace the proof.
7. `code/README.md` referred to Table II as "Section VII"; corrected to Section VIII, and a row for the referee script was added.

**Not changed (judgement calls):** c5 = min{3/2, p^2/(2τ)} is always 3/2. This is harmless and left as is. The 18-page length is kept: a Note's classification follows contribution depth, and the appendix already holds the routine lemmas.

**Build:** `python3 scripts/check_papers.py --compile binary-markov-rate-distortion-dispersion --strict-bib` reported `Checked 138 manuscripts: 0 error(s), 0 warning(s).` (0 undefined references/citations, 0 overfull hboxes). The abstract has 250 words.

**Novelty search update (Pass 2).** Additional searches covered "dispersion lossy compression Markov source Hamming", "Markov source rate-distortion second-order/dispersion ergodic finite blocklength 2023–2026", and "binary symmetric Markov source optimal reconstruction hidden Markov backward channel". The 2025 survey "Finite-Blocklength Information Theory" (arXiv:2504.07743) was seen only as a search snippet, which mentions the Gauss–Markov second-order results; it was not read. Tan's related-work section (Pilc, Zhang–Yang–Wei, Yang–Zhang, Kontoyiannis 2000, Dembo–Kontoyiannis 1999, Sriramu–Wagner) contains no Markov-source fixed-length dispersion result. Dembo–Kontoyiannis (Ann. Appl. Probab. 9(2), 1999) on waiting times allowing distortion between stationary processes was identified but not read in full, so it is not cited. No prior proof of dispersion achievability or of a third-order term for the binary symmetric Markov source was found.

## Known Limitations / Fatal Weaknesses (if any)

- Nothing at fixed D > D_c: the first-order problem there remains open.
- Constants are not uniform in ε and blow up as d0 → 0.
- Lemma 1 priority: Gray's 1969 report (read) has the invariant-cone argument but not the explicit HMM. Gray 1970/1971 (IEEE versions) and Berger 1977 remain unread.
- Lean formalization is absent.

## Concrete Next Steps

1. Done (Pass 2, 2026-12-14): fresh-context adversarial referee; `review_rounds: 2`.
2. Optional: obtain Gray 1970, Gray 1971 and Berger 1977 legitimately (library or author request). Gray's 1969 report is already read and cited in Remark 3; if a later paper states the explicit two-state realization, cite it there.
3. Lean 4 formalization under `lean/InfoTheory/PaperProofs/`, starting with Lemma 1 (pure finite algebra), Lemma 2 and the finite-n Shannon lower bound.
4. Coordinator: register the slug in `build.py` `PAPER_PROBLEMS` (problem id `binary-markov-rate-distortion`), then run `stamp_paper_dates.py --check` and `build.py`.
