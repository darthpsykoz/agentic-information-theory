---
paper: binomial-channel-capacity-second-order
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
paper_type: note
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Note, Pass 2 complete. Proves C_n = (1/2)ln(n pi/2e) + kappa/sqrt(n) + o(n^{-1/2}) nats for the n-trial binomial channel (= Bernoulli minimax expected redundancy), with kappa = sqrt(8e/pi)(sum_s(d_s-q_s) - B) from two Poisson boundary layers and kappa in [1.289114545, 1.289114818]. Also the endpoint structure of the optimal prior: no atom in (0,c_0/n), exactly one in (0,5.6/n] at ~x_1/n with x_1 in (2.4285,2.4575), and sqrt(n) pi_n({0}) -> [1.24638,1.24719]. A fresh-context adversarial referee re-derived every proof and found no gap. It re-certified every printed constant with an independently written Arb ball-arithmetic program: all enclosures confirmed, all printed decimals outward-rounded. The prior-art hunt found that Abbott-Machta (2019) had observed the Poisson endpoint structure numerically, with the first interior atom near 2.47/n. They are now cited, and the novelty claim is narrowed to the proof, the kappa term and the certified constants. Referee scores 4/3/3/3 (Correctness capped by the Lean gate)."
next_steps: "(1) Blocking for t-it-ready: Lean 4 formalization of the analytic results (every NONE row), or an explicit editorial decision on the Lean gate for this analytic limit theorem. (2) Non-blocking: check Gallager Thm 4.5.1 and Sato Thm 25.17 against the books (so far confirmed only through citing papers); resolve the ISIT 2024 author order (arXiv order used; Crossref lists Barletta first); read Szpankowski (1998) directly. (3) Optional: an effective error term (a rate for the cutoff lemma plus stability of the minimizer)."
tags: [binomial-channel, channel-capacity, minimax-redundancy, universal-coding, bernoulli-sources, capacity-achieving-prior, jeffreys-prior, poisson-limit, second-order-asymptotics, interval-arithmetic]
---

# Peer Review & Editorial Ledger: `binomial-channel-capacity-second-order`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Pass 1 (drafting) and Pass 2 (fresh-context adversarial referee) are complete. The remaining blocker is the Lean gate.
- **Pass-2 referee scores (independent; see Round 2): Correctness 4, Novelty 3, Significance 3, Exposition 3.** These meet the Note bar. The drafter's Pass-1 self-assessment follows for the record. The referee lowers Novelty from 4 to 3 because of the Abbott–Machta prior art.
- **Preprint category:** Note Preprint. The contribution is one focused advance: the first term beyond the Xie–Barron constant for a canonical quantity, with a new mechanism and certified constants. It is not a Full Paper, for three reasons:
  - κ is implicit, defined by a variational problem and known only numerically;
  - the error is non-effective;
  - the support-size question, which motivates the study of this prior, is not touched.
- **4-Axis *IEEE T-IT* scores (drafter self-assessment, NOT an independent referee pass):**
  - **Correctness & Rigor: `4/5`.** Every step was re-derived while drafting, and the dependency chain had already passed two independent audits (see Provenance). Every printed constant is checked in exact rational arithmetic against the certified interval. Capped at 4 because no result is Lean-verified.
  - **Originality & Technical Novelty: `4/5`.** The n^{-1/2} term of C_n and the Poisson boundary-layer characterization are new as far as the searches below reach. So are the exact identity Z_n − e^{C_n} = min F_n against a positive two-ended digamma reference and the endpoint structure (first atom at x_1/n, endpoint mass ~1.2468/√n). The digamma weights themselves are Cheraghchi's, and they are credited.
  - **Significance & Scope: `3/5`.** The result is a second-order term of a classical quantity, with nine certified digits and a structural description of the optimal prior near the endpoints. Against that: κ has no closed form, the error has no rate, only k = 2 is treated, and k_n is untouched.
  - **Clarity, Conciseness & Exposition: `3/5`.** The paper has a roadmap (Sec. I-C), a proof outline in Sec. IV, and the routine estimates in Appendices A–D. It is 23 single-column pages, long for a Note; a referee may ask for the outline in Sec. IV or for Appendix D to be compressed.
- **Note bar** (each axis ≥ 3): met, pending the Pass-2 referee. Correctness still needs the Lean gate before `t-it-ready`.
- **Standalone compliance:** `main.tex` and `references.bib` contain no repository paths, agent or model names, catalog vocabulary or commit hashes (checked by grep and by `check_papers.py`). Verification is mentioned once, in the "Verification" paragraph of Sec. VII, as "supplementary verification code".
- **Build check:** `python3 scripts/check_papers.py --compile binomial-channel-capacity-second-order --strict-bib`. The result is recorded in the Round 1 log below.

## Strongest Case for Rejection (Mandatory Adversarial Check)

The result adds one more term to a 30-year-old expansion. The error is only o(n^{-1/2}) and non-effective: the proof is a compactness argument with no rate. The coefficient κ has no closed form. It is the value of an infinite-dimensional convex program, known only through a primal–dual numerical certificate. Finite-n optima up to n = 300 confirm it only to about 2·10^{-4} by extrapolation, because the next correction is large.

The key ingredient, the positive harmonic reference, adapts Cheraghchi's digamma weights from Poisson and deletion channels. The endpoint-structure results (x_1, w_0) are of narrow interest. The question that makes this prior interesting, the growth of k_n (conjecturally n^{2/3}), is untouched.

A referee could also note that the novelty search rests on Xie–Barron (1997), Favano et al. (2026, v2) and keyword searches. The minimax-regret literature (Szpankowski 1998; Drmota–Szpankowski 2004) was checked only through restatements and abstracts.

**Added by the Pass-2 referee.**

- **The endpoint structure was already observed.** Abbott and Machta (J. Stat. Phys. 2019, Sec. 4, eqs. (17)–(18) of arXiv:1710.09351v2) observed numerically that near the ends the optimal coin-flip prior settles into a Poisson-scale pattern, with the second delta at mean ≈ 2.47 and λ2/λ1 ≈ 0.63. The certified values here agree: x_1 ≈ 2.442 and σ_*({x_1})/w_0 ≈ 0.596/0.948 ≈ 0.63. The Pass-1 draft cited Abbott and Machta only for scaling laws. What is new here is the proof, the n^{-1/2} capacity term and the certified constants.
- **The new mathematics is a single, technically light idea.** It is a positive reference plus an exact identity plus a compactness Γ-limit, each step routine once set up.
- **The certified x_1 window rests on a derivative margin of only 2.4e-6.**

**Why it is not fatal for a Note.** C_n is the minimax expected redundancy of the simplest nonparametric source class, and its second-order term was genuinely open. Xie and Barron explicitly left the 1/n scale unidentified (1997, Sec. III). The newest work (Favano et al., v2, July 2026) gives only o(1), with an upper-bound error O(n^{-1/4}) + O(1/ln n). The paper identifies the mechanism: two Poisson boundary layers, with the intermediate scales provably contributing nothing. It also certifies the constant to nine digits and derives concrete structure of the optimal prior. One consequence is that for large n there is no atom in (0, 1/n], which sharpens Favano et al.'s Prop. 11. The proof architecture, a positive reference plus an exact variational identity plus a Poisson limit, is reusable for larger alphabets. That is enough for a Note but not for a Full Paper.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

No Lean 4 formalization exists yet. Numbers are as printed in `main.pdf` (see `labels.json`).

| Stated result in `main.tex` | Backing proof / certified script | Verdict |
|---|---|---|
| Theorem 1 (second-order term; uniqueness, 0 < B < 1; κ formula) | Proof: Theorem 2 + Lemma 2 (Sec. IV). The κ enclosure is Proposition 3(a) | `NONE` (pending Lean) + `NUMERIC` (κ enclosure, `code/poisson_certify.py`) |
| Theorem 2 (Poisson boundary layer: attainment, uniqueness, vague limits at both ends, Z_n − e^{C_n} → 2B) | App. B (Lemmas 4–6 and the proof of Thm 2) | `NONE` (pending Lean) |
| Corollary 1 (endpoint structure: no atom in (0,c_0/n), one atom in (0,5.6/n], np_{n,1} → x_1, masses, √n π_n({0}) → w_0√(2e/π)) | Sec. V-C proof + Lemma 3 + Prop. 2 + Prop. 3(b,c) | `NONE` (pending Lean) + `NUMERIC` (numerical windows) |
| Lemma 1 (positive harmonic reference: divergence identity, 0 ≤ R_n ≤ p^n + (1−p)^n, positivity, C_n ≤ ln Z_n) | App. A; Lévy–Khintchine via Sato Thm 25.17 (`CITED`) | `NONE` (pending Lean) |
| Proposition 1 (exact variational identity) | Sec. III proof | `NONE` (pending Lean) |
| Lemma 2 (factorization, bounds (12), expansion (13) of Z_n) | App. B-A; enveloping expansions from DLMF §5.11 (`CITED`) | `NONE` (pending Lean) |
| Lemma 3 (uniform output bounds (14), endpoint exclusion) | App. C-A | `NONE` (pending Lean) |
| Proposition 2 (Poisson optimality conditions, convergence (16), support locally finite and unbounded) | App. C-B | `NONE` (pending Lean) |
| Proposition 3 (certified constants: B, Σ(d_s − q_s), κ; x_1 window and support exclusion; w_0) | `code/poisson_certify.py` + `code/witness_m68_K14.json`; recorded output `code/poisson_certify_output.txt` (ends `ALL CHECKS PASSED`, about 35 s). **Replicated independently** by `code/independent_certify_arb.py`, which uses Arb ball arithmetic and different cells (output `code/independent_certify_arb_output.txt`, ends `ALL OK`, about 1 s), together with `code/check_envelopes_arb.py`. The analytic reductions (eq. (17), Prop. 2) are in the text | `NUMERIC` (two independent implementations) |
| Lemma 4 (local mass bound) | App. B-B | `NONE` (pending Lean) |
| Lemma 5 (kernels, penalty, coordinate convergence, Gaussian kernel bound, injectivity of K) | App. B-C | `NONE` (pending Lean) |
| Lemma 6 (cutoff lemma) | App. B-D | `NONE` (pending Lean) |
| Remark 1 (interpretation of the two parts of κ; non-effective error) | Text; approximate values 1.4408 and −0.1516 are derived from Prop. 3 | remark |
| Table II (finite-n optima) | `code/finite_n_table.py` + `code/finite_n_priors.json` (float64, labelled illustrative in the text) | illustration, not a result |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

All sources were checked on 2026-12-14 through legitimate routes only: arXiv, author pages, the Internet Archive, OpenAlex and Semantic Scholar metadata, and DLMF. No shadow library was used and no TLS check was bypassed.

| Reference | Version inspected | URL / route | Statements checked |
|---|---|---|---|
| Xie–Barron, IEEE T-IT 43(2) 646–657, Mar. 1997 | **Version of record** (12-page IEEE scan), retrieved as the Internet Archive snapshot of the author's PDF on Barron's Yale page. The live author page has an expired TLS certificate, so it was not fetched directly; Unpaywall, OpenAlex and Semantic Scholar list no open copy | `https://web.archive.org/web/2020id_/http://www.stat.yale.edu/~arb4/publications_files/MinimaxRedundancyForTheClassOfMemorylessSources.pdf` | Main Theorem (p. 647): minimax − ((k−1)/2) log(n/2πe) → log(Γ(1/2)^k/Γ(k/2)); Jeffreys asymptotically least favorable, not minimax. Lemma 1 and Remark 4 (p. 648): interior error 5/(n min(θ,1−θ)). Sec. III, discussion after Remark 4: for θ = c_0/n the limit "cannot [be identified] yet". Sec. III-C (p. 650): Jeffreys mixture converges at rate 1/√n. Sec. III-D (p. 650): boundary excess ½ log(2e). Sec. III-B: modified priors with η_n ≥ (2e/(nπ))^{1/4}. No n^{-1/2} term for C_n |
| Favano, Baniasadi, Zieder, Barletta, Dytso, arXiv:2607.02683 | **v2** (30 Jul 2026), HTML, read in two parts (characters 0–100k and 100k–150k) | `https://arxiv.org/html/2607.02683v2` | Cor. 2 (uniqueness); Prop. 9 (symmetry); Prop. 10 ({0,1} ⊆ supp); Prop. 11 (at most one support point in (0,1/n]); Cor. 3 (P_{Y*}(0) = e^{−C(n)}); Thm 2 (lower bound with r_LB = O(n^{-1/2}), from the Beta(½,½) input); Thm 3 (upper bound with r_UB = −log(1 − 2(2e/(nπ))^{1/4}) + 10/log(nπ/(2e)), n ≥ 28); Thm 6 (≤ 2 + ⌊n/2⌋); Thm 8 (lower bounds e^{C(n)}, Ω(√(n log log n))). No second-order term, no x_1/n law, no endpoint-mass asymptotics |
| Zieder, Favano, Barletta, Dytso, ISIT 2024, pp. 711–716 | arXiv:2401.12818v1 abstract page; page numbers and DOI from OpenAlex | `https://arxiv.org/abs/2401.12818` | Uniqueness via total positivity, support bounds (abstract). Numbered statements are cited through Favano et al. v2, the extended version |
| Baniasadi, Favano, Barletta, Dytso, arXiv:2605.12472 | v3 (12 Oct 2026), abstract page | `https://arxiv.org/abs/2605.12472v3` | Title, authors, versions. Cited only for k_n = Ω(√(n log log n)), which Favano et al. v2 Thm 8 also restates |
| Szpankowski–Weinberger, IEEE T-IT 58(7) 4094–4104, 2012 | Author copy (Purdue) | `https://www.cs.purdue.edu/homes/spa/papers/it12-minimax.pdf` | Eq. (12), p. 3: d_{n,m} = ((m−1)/2) log(n/2) + log(√π/Γ(m/2)) + Γ(m/2) m log e/(3Γ(m/2−1/2)) · √2/√n + O(1/n), attributed to Szpankowski (1998). For m = 2 this gives the coefficient 2√2/(3√π) in nats. **Independently checked numerically** (mpmath, n = 100, 1000, 4000: √n·(ln S_n − ½ ln(nπ/2)) = 0.52595, 0.53007, 0.53100 → 0.53192) |
| Szpankowski, Probl. Inf. Transm. 34(2) 142–146, 1998 | Bibliographic record only (MathNet; Russian original pp. 56–61) | `https://mathnet.ru/eng/ppi403` | Not read; the expansion is cited through Szpankowski–Weinberger eq. (12) |
| Drmota–Szpankowski, IEEE T-IT 50(11) 2686–2707, 2004 | Abstract (OpenAlex); CERIAS tech report 2002-12 (an earlier version) skimmed | `https://www.cerias.purdue.edu/assets/pdf/bibtex_archive/2002-12.pdf` | Cited only generally, for precise minimax redundancy and regret analysis |
| Xie–Barron, IEEE T-IT 46(2) 431–445, 2000 | Abstract (OpenAlex) | doi:10.1109/18.825803 | Minimax regret (d/2) log(n/2π) + C_m + o(1), C_m = log(Γ(1/2)^m/Γ(m/2)). Cited only for regret background |
| Komninakis–Vandenberghe–Wesel, ISIT 2001, p. 127 | Abstract (OpenAlex) | doi:10.1109/ISIT.2001.935990 | Numerical computation of C_n by convex optimization, compared with Xie–Barron |
| Abbott–Machta, J. Stat. Phys. 176(1) 214–227, 2019 | arXiv:1710.09351v2 abstract | `https://arxiv.org/abs/1710.09351` | Heuristic scaling law for the number of symbols. Cited only as "heuristic scaling laws" (no exponent is claimed in the paper) |
| Clarke–Barron 1990/1994; Rissanen 1996; Krichevsky–Trofimov 1981; Davisson 1973; Davisson–Leon-Garcia 1980; Shtarkov 1987; Mattingly et al. 2018; Cheraghchi 2019; Cheraghchi–Ribeiro 2019 | Bibliographic metadata (OpenAlex, DOI) and abstracts; content as restated in Xie–Barron 1997, Sec. I | — | Cited without theorem numbers for standard background. KT81's ½ log n + O(1) is as restated in XB97, p. 647 |
| Gallager, *Information Theory and Reliable Communication*, 1968 | Not re-read in this session | — | Thm 4.5.1 (KKT conditions for capacity). Standard numbering; **non-blocking check** |
| Sato, *Lévy Processes and Infinitely Divisible Distributions*, 1999 | Not re-read in this session | — | Thm 25.17 (exponential moments of infinitely divisible laws). **Non-blocking check** of the number |
| Abbott–Machta, J. Stat. Phys. 176(1) 214–227, 2019 (Pass 2) | **arXiv:1710.09351v2, full text** (PDF, text extracted with pdftotext) | `https://arxiv.org/pdf/1710.09351v2` | Sec. 4 ("Extensions"), eqs. (15)–(18). Near the ends the binomial approaches a Poisson law; φ2 ≈ 3.13, λ2/λ1 ≈ 0.63, φ3 ≈ 5.41, φ4 ≈ 7.42; "the second delta function is at mean µ ≈ 2.47". Numerical only, with no capacity correction term. **Now cited in Sec. I, Table I and after Cor. 1** |
| Drmota–Szpankowski 2004 (Pass 2) | Full text of the T-IT preprint (`https://www.cs.purdue.edu/homes/spa/papers/red.ps`, dated Jan. 10, 2003), read by a literature sub-agent; CERIAS TR 2002-12 also read | as given | For the **average** minimax redundancy, Thm 9 gives only R̄_n = R*_n + O(1) = ½ lg n + O(1) for binary memoryless sources. Their n^{-1/2} expansions concern the worst-case (Shtarkov) redundancy only |
| Favano et al., arXiv:2607.02683v2 (Pass 2 re-read) | HTML v2, both halves | `https://arxiv.org/html/2607.02683v2` | Prop. 11; Thm 2 (ψ(n+1) lower bound, r_LB = O(n^{-1/2})); Thm 3 (n ≥ 28); Thm 6; Thm 8 (≥ max{2, e^{C(n)}, B(n)}) and its remark (Ω(√(n log log n))); Props. 9 and 10; Cor. 2. Only o(1) asymptotics. Matches main.tex |
| Crossref / arXiv API metadata (Pass 2) | api.crossref.org and export.arxiv.org records | — | Confirmed title, authors, volume, issue, pages and month for every DOI entry, including the new Johansson 2017 entry (IEEE Trans. Comput. 66(8) 1281–1292). Cheraghchi 2019 is pp. 1–79, i.e. article 9. The arXiv author lists of 2401.12818v1, 2605.12472v3 and 2607.02683v2 match the .bib. ISIT 2024 author order: arXiv gives Zieder, Favano, Barletta, Dytso (used here), while Crossref lists Barletta first. Unresolved, non-blocking |
| Abstract-level only (Pass 2 prior-art hunt) | — | — | Komaki 2012 (prediction), Watanabe–Roos 2015 and Takeuchi–Barron 2024 (regret), Gorle–Weissman 2026 (DMC Poissonization), Mattingly et al. 2018 (full text: qualitative only). None gives an expected-redundancy n^{-1/2} term |
| DLMF §5.11, §6.6 | Online, Release 1.2.8 (2026-09-15) | `https://dlmf.nist.gov/` | Enveloping Stirling and digamma expansions; E_1 series and asymptotics |

**Novelty search (2026-12-14).** Searches run:

- "binomial channel capacity asymptotic expansion second-order term n^{-1/2} minimax expected redundancy Bernoulli capacity-achieving prior endpoint" (extended search);
- Xie–Barron full-text searches;
- Drmota–Szpankowski and Szpankowski searches;
- OpenAlex title searches.

The searches found the sources above and Gorle–Weissman, arXiv:2610.27737, which is about Poissonization for finite DMCs and is not relevant. No source gives an n^{-1/2} term for the **expected** minimax redundancy or capacity, a Poisson endpoint limit of the optimal prior, or the first-atom location. Precise n^{-1/2} expansions exist only for the **regret**. Main.tex therefore says "to our knowledge" implicitly: it states that no closed form is available and that Xie–Barron could not identify the 1/n-scale limit.

## Provenance (internal; names allowed here only)

- **Lemma 1:** `attempts/bernoulli-capacity-prior-atoms/2026-12-03-codex-attack-bernoulli-prior.md`, Claim 1, without the interior-density part. Audited as D3-1 PASS in `2026-12-14-claude-opus-5-5-referee-dependencies.md`.
- **Proposition 1, Lemma 4, Lemmas 5–6, Theorem 2, and the expansion part of Theorem 1:** `2026-12-05-codex-scheduled.md`, Claims 1–2 (§§1–3). Audited as D5-1/D5-2 PASS, with omissions E1–E4. E1 (finiteness, midpoint in M) and E3 (no symmetry needed) are written out in the proof. E4 (non-effective) is stated in Sec. I-C and Remark 1. E2 is avoided by stating Lemma 4 for J_j ⊂ [0,3n/4].
- **Lemma 3 and Proposition 2:** `2026-12-02-codex-open-codes.md`, Claims 1–2, with **repairs R1** (the mass bound now comes from Lemma 4 and Prop. 1, not from the arcsine-support attempt) and **R2** (Tannery's theorem written out). Both are from the referee-dependencies file. Only the endpoint-exclusion part of open-codes Claim 1 is used; the O(1+M) atom count is not.
- **Corollary 1:** `2026-12-13-codex-scheduled.md` (finite-n transfer), with **repair R3**. It uses referee 1's window and is extended from (0, 2.9] to (0, 5.6], using the certified positivity of G_* on [2.9, 5.6] and C^0 convergence.
- **Proposition 3:** referee 1's sharp witness and certification (`2026-12-14-claude-opus-5-5-referee.md`, `code/referee_poisson_certify.py`, `code/referee_witness_m68_K14.json`), copied to `code/` as `poisson_certify.py` and `witness_m68_K14.json`. Changes to the copy:
  - the authors' (looser, Dec 13) witness branch is removed;
  - a final block compares every printed decimal with the certified interval in exact rational arithmetic;
  - the docstring is rewritten without repository references.

  The mathematical checks are unchanged.
- **Excluded, as the referees required:** all claims about k_n; strong duality B_m ↑ B (only weak duality, eq. (17), is used); any rate; the Dec 13 brackets; the interior-cost claim (Dec 5 Claim 3), which is not even mentioned as a remark.

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 drafting agent, claude-opus-5-5)

- **Mathematical correctness.** Every proof in the manuscript was re-derived while drafting. Points checked in detail:
  - the variational identity (11);
  - the divergence identity via E H_B and size bias;
  - the Lévy–Khintchine construction (boundary terms, E X^s = e^{h_s}, the tilt);
  - A_n = √(2πen)(1 + O(1/n)) and the Z_n expansion constants (A_nβ² = √(nπ/2e), 2A_nβ(πn)^{-1/2} → 2);
  - the bounds (12), derived from the enveloping Stirling and digamma remainders;
  - the local mass argument (Markov at |√S − √x| ≥ 2; Σ_{U_j}(s+1)^{-1/2} ≤ 10.06, checked numerically for j < 2000);
  - the Chernoff threshold x ≥ 2s;
  - the cutoff lemma;
  - disjointness of the two cutoffs for n > 8R²;
  - the identity −F = G_* via E h_Y for Poisson Y;
  - Schwarz's lemma for endpoint exclusion;
  - unboundedness of supp σ_*, which is now proved directly from F(σ_*) < ∞ and H(a,d) ≥ d(1 − a/d)²/2;
  - every step of the certification (tail constants K = 0.0063 and |g_s| ≤ 2s², the Hermite certificates, the u_0 argument).
- **Defects found and fixed while drafting.**
  1. **Mis-rounded B bracket (defect in referee 1's report).** The certified interval is B ∈ [0.0576349567615003…, 0.0576350589701523…]. The reported decimals [0.057634956762, 0.057635058970] round the lower end **up** and the upper end **down**, so they are not valid outward roundings. The paper prints [0.057634956761, 0.057635058971], and `poisson_certify.py` asserts it. The κ, Σe, w_0, √n-mass and bits enclosures were all confirmed to be valid outward roundings; none of them changes.
  2. **Lemma 5(iii) hypothesis.** Membership of the vague limit in M needs the uniform J_j bound, not only the cumulative bound C(1+√x). The hypothesis was added and the portmanteau step written out (σ(J_j) ≤ 3C).
  3. **Xie–Barron boundary value.** The Jeffreys-mixture boundary excess is ½ ln(2e) (XB97, p. 650), not ½ ln 2. The intro states the correct value.
  4. **Corollary window.** The window is extended to (0, 5.6/n] (see Provenance). As a consequence, the paper notes that (0,1/n] contains no atom for large n.
- **Novelty & literature check.** See the log above. The published Xie–Barron (1997) was read in full through the Internet Archive copy of the author PDF.
- **Standalone & formatting check:**
  - IEEEtran 12pt one-column, `newtxtext`, no amsthm;
  - `\thispagestyle{plain}`, `\markboth` short title, `\hypersetup` metadata, `\IEEEPARstart`;
  - abstract 235 words, with no displays, `\cite` or `\ref`; IEEEkeywords present;
  - Acknowledgment with the AI-agent and Lean-pending disclosure and the verbatim Alphabet disclaimer;
  - 24 BibTeX entries, all cited (`--strict-bib`);
  - section titles with math wrapped in `\texorpdfstring`.
- **Finite-n numerics (illustrative).** `code/finite_n_table.py` reproduces the independent referee-2 table: k_n, np_{n,1}, e^{C_n}π({0}) and (Z_n − e^{C_n})/2 at n = 20, 50, 100, 200, 300 agree to all printed digits, with brackets below 10^{-13}. A three-point fit gives κ_0 ≈ 1.28895.
- **Build:** `python3 scripts/check_papers.py --compile binomial-channel-capacity-second-order --strict-bib`. See the final report; the only expected complaint is the unregistered slug in `build.py`.

### Round 2: Pass 2 (fresh-context adversarial referee), 2026-12-14, claude-opus-5-5 (not the drafter)

**Proof re-derivations.** Each proof was re-derived independently, line by line.

- **Lemma 1. PASS.**
  - Checked: E H_B by generating function with the substitution u = p(1−t), size bias, h_n = nH_{n−1}, and R_n^L ≤ (1−p)^n.
  - Lévy–Khintchine: the integration by parts with λ = e^t/(e^t−1)², the vanishing boundary terms, ∫min(t,t²)λ < ∞, and the spectrally negative Lévy measure, so exponential moments exist for x ≥ 0.
  - E X^s = e^{h_s}; the tilt construction handles 0^0 = 1 correctly.
  - *Why positivity is needed:* ν_{n,R} must be a nonnegative measure for Prop. 1 to bound Z_n − e^{C_n} from above. A signed reference gives nothing.
- **Prop. 1. PASS.** The identity, the minimization in t, and uniqueness inherited from the cited uniqueness of π_n^*.
- **Lemma 2. PASS.**
  - (12) re-derived from the enveloping Stirling and digamma remainders.
  - Z_n constants checked: A_nβ² = √(nπ/2e) and 2A_nβ(πn)^{-1/2} = 2.
  - (12) and the |e_s| bound were also checked term by term in Arb for s ≤ 8000 (`code/check_envelopes_arb.py`).
- **Lemma 4. PASS.** Checked Markov on (√S−√x)², the sets U_j, the threshold n_0 ≈ 1900, and the total-mass fallback.
- **Lemma 5. PASS** (tail at x ≥ 2s, uniform convergence of R_n^L, portmanteau σ(J_j) ≤ 3C, the Gaussian kernel bound, injectivity).
  - *Lemma 5(iii) hypothesis, as requested.* It is verified for the images of ν_n^* and ν_n by Lemma 4 together with F_n ≤ 2.
  - For the images of ν_{n,R} the draft asserted the hypothesis without proof. **Fixed:** the paper now gives the explicit constant C_0 + sup_j σ(J_j) + 2σ([0,4R²]) with its reason.
- **Cutoff lemma and Theorem 2. PASS.**
  - Checked: ‖ε_R‖_d² = O(1/R); disjointness of the two cutoffs; domination of the two-ended sum (split at n/2); n → ∞ taken before R → ∞ (upper bound) or S → ∞ (lower bound, monotone in S); uniqueness; 0 < B < 1.
  - No uniform interior (Xie–Barron-type) approximation is needed anywhere. The lower bound only drops nonnegative terms, and the upper bound uses the exact reference ν_n away from the endpoints.
  - The o(n^{-1/2}) claim is correct and honestly labelled non-effective.
- **Theorem 1 (from Theorem 2 and (13)). PASS.**
- **Lemma 3. PASS.** Checked the KKT condition at p = s/n, the geometric maximum-entropy bound, the bound P(Y=s) ≥ c(s+1)^{-1/2} (mode plus Chebyshev), the bracket bound C_3(s+1)², and Schwarz on |z| ≤ ½ for every n ≥ 1.
- **Prop. 2. PASS.**
  - Tannery's theorem applies with the n-free majorant C_3(s+1)²R^s e^R/s!. It needs a_s > 0, which follows from the uniform lower bound.
  - The identity −(x ln x + H) = G_* was re-derived via E h_Y = x(ln x + γ + E_1(x)).
  - Support ⊂ {G_* = 0}, local finiteness, and unboundedness (from Σ d_s = ∞) all checked.
- **Corollary 1, extended window (0,5.6/n]. PASS.**
  - Positivity on [c_0,5.6] ∖ (2.4285,2.4575) comes from three certified facts: G_*/k_1 > 0 on (0,1.9]; convexity on [1.9,2.9] with the two derivative signs; and positivity on [2.9,5.6].
  - C² convergence gives strict convexity of φ_n on the closed window, hence at most one atom. Vague convergence gives at least one.
- **Remark 1.**
  - Numbers recomputed: √(8e/π)Σe = 1.440751149 (≈ 1.4408) and −√(8e/π)B = −0.151636 (≈ −0.1516).
  - Wording defect fixed: the reference cost tends to 2∫r dρ, not 2.
- **Xie–Barron boundary constant ½ ln(2e). Correct.** The Jeffreys mixture gives m(0^n) ~ (πn)^{-1/2}, and ½ ln(πn) − ½ ln(nπ/2e) = ½ ln(2e).

**Independent re-certification.** `code/independent_certify_arb.py` was written from scratch with python-flint/Arb 256-bit balls, not mpmath, and reads only the witness numbers.

- **Σ(d_s − q_s) ∈ [0.54761038625440, 0.54761038625503].**
- **Dual feasibility G_f ≥ 0.**
  - Cells used: 120 cells on (0,0.6]; 2404 adaptive order-2 Taylor cells on [0.6,120], with a ball bound on G_f'''; 9 convex cells centred at the located minima; cells on [120,400]; leading-coefficient dominance for x ≥ 400.
  - At the minima G_f ≈ 1e-11, falling to 1.7e-12 at x ≈ 77.
  - Smoke test: flipping the sign of the 1e-11 shift makes the cell at 2.4424 fail, as it should.
  - Result: B ≥ 0.0576349567615003.
- **Primal.** F(σ_up) ≤ 0.0576350589700969, with a tail of at most 3.9e-10. Hence δ ≤ 1.02209e-7.
- **κ.** κ ∈ [1.2891145486, 1.2891148176] nats and κ/ln 2 ∈ [1.8597991664, 1.8597995545] bits.
- **Shape of G_*** (with u_0 = 0.0026459 found by bisection, and the tail beyond s = 68 bounded directly):
  - G_*/k_1 > 0 on (0,1.9] (190 cells);
  - G_*'' > 0 on [1.9,2.9] (100 cells);
  - G_*'(2.4285) ≤ −2.44e-6 and G_*'(2.4575) ≥ 1.12e-5;
  - G_* > 0 on [2.9,5.6] (274 cells);
  - the k_1-mass outside (2.3,2.6) is ≤ 0.029356, while a_1 ≥ 0.12881.
- **w_0 ∈ [0.9474705003, 0.9480778378] and w_0√(2e/π) ∈ [1.2463872549, 1.2471862010].**
- **Outward rounding.** Every printed bracket was compared with these intervals in exact rational arithmetic: B, Σe, κ (nats and bits), w_0 and w_0√(2e/π). **All are valid outward roundings.** The appendix numbers also hold: δ ≤ 1.0221e-7, u_0* < 0.0027, ε ≤ 9.6e-6 (mine: 9.32e-6), outside mass < 0.0294.
- **Finite-n spot check.** C_20 and C_50 in Table II lie inside my own Blahut–Arimoto brackets: [1.4841536, 1.4841797] and [1.8522908, 1.8523157].

**Defects found and fixed.**

1. **Missing prior art.** Abbott–Machta (2019, Sec. 4) had observed the Poisson endpoint structure numerically.
   - It is now cited in Sec. I-A, in a new row of Table I, and after Corollary 1.
   - The novelty claim is narrowed accordingly.
2. **Unverified attribution deleted.** The draft said "π_n^* is Bernardo's reference prior for n coin flips [XB97]". The XB97 abstract does not support this, and Bernardo's reference prior is a limit object.
3. **Lemma 5(iii) hypotheses** are now verified explicitly for ν_{n,R}.
4. **Remark 1.** "Total cost 2B < 2" is corrected to Z_n − e^{C_n} → 2B ≤ 2∫r dρ = lim F_n(ν_n).
5. **Mis-rounded limit row in Table II.**
   - x_1 was printed as 2.443; the value is 2.44245, so it is now 2.442.
   - w_0√(2e/π) was printed as 1.2468; the primal value is 1.246854, so it is now 1.2469.
   - The README's "1.2468/√n" is now "1.247/√n".
6. **Sec. I-C overclaim.** "Explicit bounds do not meet at this order" is now restricted to the constructions of XB97 and Favano et al.
7. **Verification paragraph.** It now mentions the second, independent implementation and cites Arb (Johansson 2017, checked on Crossref).

**Unchanged:** every theorem statement and certified bracket, the abstract (235 words), and the Acknowledgment.

**Referee 4-axis scores (independent).**

- **Correctness 4/5.** No gap found. The constants were certified twice, by independent implementations. The score is capped by the Lean gate.
- **Novelty 3/5.**
  - New: the n^{-1/2} term of the minimax *expected* redundancy, and the reference / identity / Poisson Γ-limit method.
  - Full texts searched: XB97, the Drmota–Szpankowski preprint (average case only ½ lg n + O(1)), Favano et al. v2, Abbott–Machta, Mattingly et al.
  - Abstracts only: Komaki, Watanabe–Roos, Takeuchi–Barron, Gorle–Weissman.
  - Not new: the endpoint structure was known numerically from Abbott–Machta.
- **Significance 3/5.** The paper gives the second-order term of a canonical quantity, with its mechanism and a certified constant. On the other side, κ is implicit, the error term is non-effective, and k_n is not addressed.
- **Exposition 3/5.** The paper is clear and well organized, but dense: about 23 pages for a Note.

**Verdict:** the Note bar is met. Status stays `major-update`; Lean is pending.

**Build:** `python3 scripts/check_papers.py --compile binomial-channel-capacity-second-order --strict-bib` gives `Checked 148 manuscripts: 0 error(s), 0 warning(s).`

## Known Limitations / Fatal Weaknesses

- The error term is non-effective; no N or rate is given.
- κ is known only through a numerical certificate. The certificate's localization of x_1 is limited by √δ, and the second atom (≈ 7.25) is not certified.
- The analytic results are not formalized in Lean 4.
- Only the binary alphabet is treated.

## Concrete Next Steps

1. (Done in Round 2.) Fresh-context Pass-2 adversarial referee.
2. Lean 4 formalization of the NONE rows, or an editorial decision on the Lean gate for this analytic limit theorem.
3. Non-blocking: book checks of Gallager Thm 4.5.1 and Sato Thm 25.17; a direct reading of Szpankowski (1998).
4. Coordinator: register the slug in `build.py` `PAPER_PROBLEMS` → `bernoulli-capacity-prior-atoms`, then re-run `check_papers.py` and `python3 build.py`.
