---
paper: dimension10-mub-rigidity
editorial_status: major-update
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: quantum-info
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Drafting Pass 0/1 complete for Note Preprint: exact uniqueness/symmetry audit over all 10 BH(10,4) classes, exact arbitrary-precision integer proof of zero MUB-triple defect and isolation radius rho_iso > 1/94, and certified pure-int64 DFS strong-unextendibility bracket 0.0900 < delta_flat* <= 0.10545 with radius-0.0900 operator-norm exclusion ball. Held at major-update pending Lean 4 formalization, coordinator compilation/code guard check (MAX_LV=9 vs 10 in C verifier), and fresh-context Round 2 adversarial referee pass."
next_steps: "(1) Coordinator: compile main.pdf with tectonic via check_papers.py --compile dimension10-mub-rigidity, verify 0 errors/warnings/overfull hboxes, register slug in build.py, and tighten MAX_LV from 10 to 9 (or M_GRID=2048) in certify_bk10_unextendible.c while logging max_lv_reached across all 30,624 seeds at R=0.90. (2) Fresh-context adversarial referee pass (Round 2). (3) Lean 4 formalization of the analytic lemmas and exact integer rigidity certificate (blocking §1.6 gate)."
tags: [mutually-unbiased-bases, dimension-10, complex-hadamard-matrices, local-rigidity, strong-unextendibility, certified-computation]
---

# Peer Review & Editorial Ledger: `dimension10-mub-rigidity`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1.
- **Preprint category:** `Note Preprint`. The contribution establishes two sharp, quantitative structural theorems (exact zero joint defect with isolation radius $\rho_{\mathrm{iso}} > 1/94$, and uniform strong unextendibility with flat margin $0.0900 < \delta_{\mathrm{flat}}^* \le 0.10545$ plus an operator-norm exclusion ball of radius $0.0900$) for a single canonical MUB triple in dimension $10$. It does not classify arbitrary non-quaternary, non-Fourier, non-product triples or resolve $N(10) = 3$, so it fits squarely as a concise, high-rigor Note rather than a Full Paper.
- **4-Axis *IEEE T-IT* Self-Scores by Drafting Agent (`1–5`, pending Round 2 fresh-context referee):**
  - **Correctness & Rigor:** `4/5` (all analytic steps re-derived, two subtle prose typos from the draft notes caught and fixed—projective $|\mathrm{Aut}_{\mathrm{col}}(K)| = 20$ vs.\ full monomial $80$, and the exact coarse chord factor $10\sqrt{2 - 2\sin(\pi/8)/(\pi/8)} < 2.2586$; cannot be `5/5` under §1.6 while Lean 4 formalization is pending and `MAX_LV = 9` guard in the C verifier has not yet been re-checked across all `30,624` seeds at $R=0.90$).
  - **Originality & Technical Novelty:** `3.5/5` (novel exact integer congruence-Gershgorin rigidity proof showing zero joint defect despite individual defects $16, 8, 8$, plus shifted-center circular-cap pure-`int64` DFS certification closing the algebraically distinct quaternary component of $\mathcal{M}_3(10)/\!\sim$ disjoint from Yang et al. 2026).
  - **Significance & Scope:** `3.5/5` (dimension $10$ is the smallest open composite MUB dimension after $d=6$; closing the unique simultaneous quaternary component together with explicit isolation and unextendibility neighborhoods complements the Fourier and product-basis exclusions of Yang et al. 2026).
  - **Clarity, Conciseness & Exposition:** `4/5` (clean 5-section IEEEtran Note structure, explicit $10 \times 10$ display of $(H, K)$, Table I quantitative positioning, Table II DFS metrics, zero repository leakage).
- **Standalone compliance:** Verified clean via `scripts/check_papers.py --strict-bib` (zero forbidden patterns, zero uncited BibTeX entries).
- **Build check:** `tectonic` compilation deferred to coordinator (per workflow split); `stamp_paper_dates.py --check` and `check_papers.py --strict-bib` passed with 0 non-PDF errors.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Narrow scope (one triple in one dimension):** The theorems govern a single MUB triple $(I_{10}, H/\sqrt{10}, K/\sqrt{10})$ and an explicit open neighborhood around it in $U(10)^2$. They do not rule out unknown non-quaternary, non-Fourier, non-product MUB triples in $\mathbb{C}^{10}$, so they do not settle $N(10) = 3$.
- **Computer-assisted dependence:** Both Theorem 1 (exact integer matrix multiplication and congruence-Gershgorin check) and Theorem 2 (pure-`int64` branch-and-bound over $9.70 \times 10^9$ nodes) rely on computer execution, and the analytic lemmas are not yet formalized in Lean 4.
- **Why this is overcome for a Note (once Lean/code checks clear):** (a) After the resolution of $d=6$ (Wuttig–Tindall 2026) and the Fourier/product-basis exclusions in $d=10$ (Yang et al. 2026), the Best–Kharaghani triple is the sole remaining known algebraically distinct construction in $d=10$ (cross-ratios in $\mathbb{Q}(i)$, disjoint from $5$-th roots of unity). (b) The phenomenon of zero joint MUB-triple defect emerging from three matrices of individual defects $(16, 8, 8)$ is structurally nontrivial and directly informs future topological attacks on $\mathcal{M}_3(10)/\!\sim$. (c) The certified flat margin $0.0900 < \delta_{\mathrm{flat}}^* \le 0.10545$ is tight within $17.2\%$ and propagates directly to a uniform open-neighborhood strong-unextendibility radius $0.0900$ in $U(10)^2$.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Uniqueness, symmetry, cross-ratios, individual defects across $BH(10,4)$) | Pending (Lean phase deferred); finite integer audit in `attempts/mutually-unbiased-bases-composite/code/certify_bk10_rigidity_and_margin.py` (`verify_bh10_classification`), relying on Lampio–Szöllősi–Östergård (2013, Thm. 5.1) (`CITED`) | `Pending (Lean phase deferred)` / `NUMERIC` + `CITED` |
| Lemma 1 (Exact 29-gauge fixing and global quadratic remainder bounds) | Pending (Lean phase deferred); complete analytic proof in Section III | `Pending (Lean phase deferred)` |
| Theorem 1 (Exact rank 171, zero joint defect, and $\rho_{\mathrm{iso}} > 1/94$) | Pending (Lean phase deferred); exact arbitrary-precision integer proof in `attempts/mutually-unbiased-bases-composite/code/certify_bk10_rigidity_and_margin.py` (`certify_local_rigidity`) | `Pending (Lean phase deferred)` / `NUMERIC` |
| Lemma 2 (Coarse random-rotation chord bound $< 2.2586$ and $T$-symmetry reduction) | Pending (Lean phase deferred); analytic proof + exact rational Machin/Taylor check in `certify_bk10_rigidity_and_margin.py` | `Pending (Lean phase deferred)` / `NUMERIC` |
| Lemma 3 (Shifted-center circular-cap bound $\rho(B)$) | Pending (Lean phase deferred); complete analytic proof in Section IV | `Pending (Lean phase deferred)` |
| Theorem 2(1) ($0.0900 < \delta_{\mathrm{flat}}^* \le 0.10545$) | Pending (Lean phase deferred); pure-`int64` DFS certificate in `attempts/mutually-unbiased-bases-composite/code/certify_bk10_unextendible.c` + witness in `certify_bk10_rigidity_and_margin.py` (see code-hygiene note on `MAX_LV=9` below) | `Pending (Lean phase deferred)` / `NUMERIC` |
| Theorem 2(2) (General unit-vector margin $> 0.0450$) | Pending (Lean phase deferred); complete analytic amplitude-projection proof from Theorem 2(1) | `Pending (Lean phase deferred)` |
| Corollary 1 (Radius-$0.0900$ operator-norm exclusion ball in $U(10)^2$) | Pending (Lean phase deferred); complete 4-line analytic proof from Theorem 2(1) | `Pending (Lean phase deferred)` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Wootters & Fields (1989) | Bibliographic record / standard reference (*Ann. Phys.*, vol. 191, no. 2, pp. 363–381, May 1989) | Verified via web bibliographic search | Prime-power completeness $N(p^r) = p^r + 1$ and upper bound $N(d) \le d+1$ |
| Zauner (2011) | Bibliographic record (*Int. J. Quantum Inf.*, vol. 9, no. 1, pp. 445–507, Feb. 2011; translation of 1999 Ph.D. thesis) | Verified via web bibliographic search | Conjecture $N(6) = 3$ and quantum design framework |
| Tadej & Życzkowski (2008) | Bibliographic record (*Linear Algebra Appl.*, vol. 429, no. 2–3, pp. 447–481, Jul. 2008) | Verified via web bibliographic search | Definition of complex Hadamard defect $d(U) = \dim \ker J_U - (2n-1)$ |
| Durt, Englert, Bengtsson & Życzkowski (2010) | Bibliographic record / arXiv:1004.3348 (*Int. J. Quantum Inf.*, vol. 8, no. 4, pp. 535–640, 2010) | Verified via web bibliographic search | Composite-dimension MUB survey and tensor-product lower bounds |
| Best & Kharaghani (2010) | arXiv:1209.4315 / *Cryptogr. Commun.*, vol. 2, no. 2, pp. 199–209, 2010 | Verified via web bibliographic search and prior attempt audit (`2026-12-12-codex-new-r1-b.md`) | Thm. 3 (at most 2 mutually unbiased $BH(2n,4)$ for odd $n$) and Table 1 matrices $(H, K)$ |
| Lampio, Szöllősi & Östergård (2013) | arXiv:1204.5164 / *Discrete Math.*, vol. 313, no. 2, pp. 189–206, Jan. 2013 | Verified via web bibliographic search and prior attempt audit | Equivalence definition and Thm. 5.1 ($10$ monomial equivalence classes of $BH(10,4)$) |
| Kharaghani, Tayfeh-Rezaie & Zaitsev (2026) | *J. Combin. Des.*, vol. 34, no. 5, pp. 215–227, 2026 (DOI: 10.1002/jcd.70006; author copy `regular-quat-2025-f-1.pdf`) | Verified via web bibliographic search and prior attempt audit | Regular quaternary Hadamard classification in order $10$ and unbiased mate counts (note author first name Vlad Zaitsev and journal year 2026 corrected from draft notes) |
| Wuttig & Tindall (Sep. 2026) | arXiv:2609.40311 [quant-ph] | Verified via web search (`arxiv.org`) | Construction of $5$ MUBs in dimension $12$ via Paley's $H_{12}$ and Fourier matrices |
| Wuttig & Tindall (Nov. 2026) | arXiv:2611.06917 [quant-ph] | Verified via web search (`arxiv.org`) | Topological classification settling $N(6) = 3$ (preprint pending external peer review) |
| Yang, Liu, Li & Deng (Nov. 2026) | arXiv:2611.21188v2 [quant-ph] | Verified via web search (`arxiv.org`) and prior attempt audit | Thms. A–B, §2.1 product normal forms, exclusion of Fourier pair and three product bases in $d=10$ |

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)
- **Mathematical correctness (independently re-derived and verified during drafting):**
  - Re-ran `certify_bk10_rigidity_and_margin.py --skip-dfs` locally: verified all $10$ $BH(10,4)$ classes are pairwise monomially inequivalent, confirmed mate counts, confirmed `E_frob2 = 128150`, confirmed `C_hi = 93.281185... < 93.29 < 94`, and verified the rounded 6-decimal flat witness attains `dH = 0.10544879`, `dK = 0.10544881 < 0.10545`.
  - Independently computed individual defects: $d(H) = 16$, $d(K) = 8$, $d(H K^*/\sqrt{10}) = 8$.
  - **Caught and fixed three discrepancies from the draft notes:**
    1. *Automorphism order of $K$:* Projective column-action orders are $|\mathrm{Aut}_{\mathrm{col}}(H)| = 720$, $|\mathrm{Aut}_{\mathrm{col}}(K)| = 20$, and $|T| = 20$ (whereas including the $4$ global quaternary scalars gives $2880$ and $80$). The manuscript states both consistently so the orbit-stabilizer identity $720/20 = 36$ and $20/20 = 1$ is exact.
    2. *Coarse random-rotation chord formula:* The attempt prose had a typo writing $10\sqrt{10(2 - 2\sin(\pi/8)/(\pi/8))} < 2.2586$, whereas the true formula (matching the Python code `100 * e_chord_hi < 2.2586^2`) is $\sqrt{10}\cdot\sqrt{10(2 - 2\sin(\pi/8)/(\pi/8))} = 10\sqrt{2 - 2\sin(\pi/8)/(\pi/8)} \approx 2.258523 < 2.2586$. Fixed in Lemma 2.
    3. *Bibliography metadata:* Corrected Kharaghani–Tayfeh-Rezaie–Zaitsev author initial (`V. Zaitsev`), title (`On regular quaternary Hadamard matrices`), and publication details (*J. Combin. Des.*, vol. 34, no. 5, pp. 215–227, 2026).
  - **Code-hygiene audit flag for `certify_bk10_unextendible.c`:** With `M_GRID = 1024`, dyadic center shifts `M_GRID >> (new_l + 1)` are exact ($\ge 1$) for levels $l \in \{3, \dots, 9\}$, but would truncate to `0` if `new_l = 10` were ever entered (`MAX_LV` is currently set to `10`). Testing the near-minimizer seed showed `max_lv_reached = 7` at $R = 0.80$ and `max_lv_reached = 8` at $R = 0.90$ (never entering level $9$ or $10$). Nevertheless, for complete airtightness before Round 2 validation, the coordinator should tighten `MAX_LV` to `9` (or raise `M_GRID` to `2048`) and log `max_lv_reached` across all `30,624` seeds at $R = 0.90$.
- **Standalone & formatting check:** Native `IEEEtran` (`12pt,draftclsnofoot,onecolumn,journal`), `newtxtext`, no `amsthm`, no `\qedhere`, no `\tableofcontents`, `\thispagestyle{plain}`, exact `% PAPER-DATE` stamp (`Draft of December~13, 2026`), single-paragraph 221-word abstract with no displayed math or citations, `\begin{IEEEkeywords}`, required `\thanks` metadata and verbatim Alphabet Inc. Acknowledgment disclaimer, 10 verified BibTeX entries (all 10 cited), zero repository leakage.

## Known Limitations / Fatal Weaknesses (if any)

- **Lean 4 gate (§1.6):** Lean 4 formalization of the analytic lemmas and algebraic rigidity certificate is deferred; manuscript stays at `major-update` until Lean coverage or an explicit editorial disposition is finalized.
- **C verifier guard:** Tighten `MAX_LV` from `10` to `9` (matching `M_GRID = 1024`) in `certify_bk10_unextendible.c` and re-confirm `max_lv <= 9` across the full `R = 0.90` run.
- **Unrefereed 2026 preprints:** Wuttig–Tindall (`arXiv:2609.40311`, `arXiv:2611.06917`) and Yang–Liu–Li–Deng (`arXiv:2611.21188v2`) are cited strictly for background motivation and algebraic positioning; none of our theorems depend on them.

## Concrete Next Steps

1. Coordinator: run `tectonic -X compile main.tex` and `python3 scripts/check_papers.py --compile dimension10-mub-rigidity` to build `main.pdf` and verify 0 errors, 0 undefined refs/citations, 0 bookmark warnings, and 0 overfull hboxes.
2. Coordinator: tighten `MAX_LV` to `9` (or `M_GRID = 2048`) in `certify_bk10_unextendible.c` and confirm `max_lv_reached <= 9` over all `30,624` seeds at $R = 0.90$.
3. Independent fresh-context adversarial referee pass (Round 2).
4. Lean 4 formalization of Lemmas 1–3, Proposition 1, Theorems 1–2, and Corollary 1 before promotion to `t-it-ready`.
