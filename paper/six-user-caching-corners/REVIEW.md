---
paper: six-user-caching-corners
editorial_status: t-it-ready
verified: 2026-12-12
zenodo_doi: 10.5281/zenodo.25173672
zenodo_concept_doi: 10.5281/zenodo.25173671
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: network-coding
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Exact unrestricted coded-placement converses and matching Maddah-Ali–Niesen achievability for six users at one-third memory (N = 6, 8, 9), verified in Lean 4 and independent exact rational arithmetic; passes all Note-level criteria after independent adversarial review."
next_steps: "Ready as a Verified Note Preprint; coordinator may re-run build.py if regenerating site pages."
tags: [coded-caching, converse, entropy-inequalities, symmetry]
---

# Peer Review & Editorial Ledger: `six-user-caching-corners`

## Editorial Verdict

- **Status:** **Verified Note Preprint** (`editorial_status: t-it-ready`, `paper_type: note`, `verified: 2026-12-12`).
- **Preprint category:** `Note Preprint`. Classification is governed by contribution depth: the manuscript resolves three finite library sizes ($N \in \{6, 8, 9\}$) at a single memory point ($M = N/3$, $t = 2$) for $K = 6$ users via computer-assisted Shannon-type certificates rather than establishing an analytic family or general-parameter theory. It is tightly written, exact, and cleanly scoped as a Note.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `5/5` — All operational definitions, supporting lines (Theorem 1), exact optimal rates (Corollary 1), symmetrization and closure rules, Appendix A rational verification procedure, concrete worked row, and Table 1 comparison bounds were independently audited and verified with zero gaps, zero rounding hazards, and exact 1-to-1 Lean 4 correspondence.
  - **Originality & Technical Novelty:** `3/5` — Meets Note bar (`>= 3/5`). Although Tian's symmetry-reduced Shannon LP framework is established, settling the first $t = 2$ Maddah-Ali–Niesen corners beyond Yu–Maddah-Ali–Avestimehr (2019) Theorems 2 and 4 for arbitrary (nonlinear) coded placement rests on a non-obvious coupled repeated-request demand design (and removes the linear-coding restriction of Brembilla et al., ICC 2026, at $(6,6,2)$ while adding $N = 8, 9$).
  - **Significance & Scope:** `3/5` — Meets Note bar (`>= 3/5`). Establishes three exact unrestricted tradeoff points for a central open problem in coded caching, improving over the best cited analytic bounds by $7/30$ ($N=6,9$) and $1/6$ ($N=8$) and demonstrating that Shannon inequalities alone suffice at $t = 2$ once coupled demands are chosen. Other library sizes and memory regimes remain open.
  - **Clarity, Conciseness & Exposition:** `4/5` — Concise, self-contained, readable prose with zero repository leakage, clear motivation and demand-selection intuition, and a minimal self-contained verification algorithm in the Appendix.
- **Standalone compliance:** Verified — zero repository/catalog leakage, complete `IEEEtran` single-column `12pt` setup, `\thanks` scholarly metadata, verbatim Alphabet Inc. employer disclaimer in `\section*{Acknowledgment}`, `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, 162-word single-paragraph abstract, and zero uncited `.bib` entries.
- **Build check:** `python3 scripts/check_papers.py --compile six-user-caching-corners --strict-bib` and `python3 scripts/stamp_paper_dates.py --check` passed cleanly with 0 errors, 0 undefined refs/citations, and 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue that this manuscript is too narrow and computer-assisted: it settles only three isolated finite parameter triples ($(N, K, M) \in \{(6,6,2), (8,6,8/3), (9,6,3)\}$) by applying Tian's (2018) known symmetry-reduced Shannon LP to small hand-selected demand sets, with opaque 245–463-term rational duals that provide neither an analytic family for general $N$ or $K$ nor a structural explanation that immediately generalizes to $K = 7$ or $N \in \{11, 15\}$. Furthermore, an editor could ask whether older or concurrent general converses (such as Ghasemi–Ramamoorthy 2017 or Wang–Lim–Gastpar 2018) were exhaustively compared alongside Yu–Maddah-Ali–Avestimehr (2019).

**Why this objection is overcome for a Note (while precluding Full Paper status):**
1. The objection rightly rules out a Full Paper (Novelty `3/5`, Significance `3/5`), and the manuscript makes no Full-Paper claim.
2. Within the Note bar, the result resolves concrete, long-standing open benchmark points of the unrestricted coded-placement tradeoff. In particular, the 2025/2026 benchmark study of Brembilla et al. (ICC 2026 / arXiv:2511.19639, Fig. 4) required *linear-coding* common-information inequalities to settle $(6,6,2)$, confirming that prior published unrestricted converses did not reach $4/3$ there; the present Note removes the linearity restriction completely using only Shannon inequalities over two demands, and extends the exact characterization to $N = 8$ and $N = 9$ with two and three demands respectively.
3. The rational certificates are independently verifiable in pure exact arithmetic (and kernel-checked in Lean 4) without trusting any LP solver, and Section III isolates the exact structural feature—overlapping repeated requests across a pair/triple of demands—that enables the converse.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Operational model (`IsCodedCachingAchievable`, $R_N^*(M)$) | `InfoTheory.Problems.CodedCachingExactTradeoff.IsCodedCachingAchievable`, `codedCachingOptimalRate` | `MATCH` |
| Theorem 1, eq. (1) ($12R + 9M \ge 34$, $N = 6$) | `InfoTheory.PaperProofs.CachingSixConverse.converse_six` ($17/6 \le R + (3/4)M$, equivalent upon clearing denominator 12) | `MATCH` |
| Theorem 1, eq. (2) ($9045R + 6483M \ge 29348$, $N = 8$) | `InfoTheory.PaperProofs.CachingSixConverse.converse_eight` ($29348/9045 \le R + (2161/3015)M$, equivalent upon clearing denominator 9045) | `MATCH` |
| Theorem 1, eq. (3) ($24906R + 13353M \ge 73267$, $N = 9$) | `InfoTheory.PaperProofs.CachingSixConverse.converse_nine` ($73267/24906 \le R + (4451/8302)M$, equivalent upon clearing denominator 24906) | `MATCH` |
| Proof of Theorem 1 (symmetrization, closure, CMI identities eq. (4), Appendix A check & worked row) | `InfoTheory.PaperProofs.CodedCachingAnalyticT1.{code_to_rank, CachingRank.average, CachingRank.average_symmetric}`, `CachingSixConverseSupport.{Replay, Files6, Files8, Files9}` (`Normal.sound`, `Row.sound`, `rows_sound`, `rank_converse`), and `attempts/coded-caching-exact-tradeoff/code/man-corner-lp/check_certificate.py` | `MATCH` |
| Corollary 1 ($R_N^*(N/3) = 4/3$ for $N \in \{6, 8, 9\}$) | `InfoTheory.PaperProofs.CachingSixCorners.{six_files, eight_files, nine_files}` backed by `CachingSixAchievable.{man_achievable, optimalRate_le}` and `CachingSixConverse.optimal_rate_{six,eight,nine}_ge` | `MATCH` |
| Table 1 (YMA Theorems 2 and 4 comparison) | Exact rational evaluation via `attempts/coded-caching-exact-tradeoff/code/man-corner-lp/known_converses.py` (independently re-verified in Round 2 over all piecewise intervals) | `NUMERIC` |
| Table 2 & Table 3 (demand sets, counts $L$, rational weights & zero-residual checks) | Exact rational verification of `attempts/coded-caching-exact-tradeoff/code/t2-multidemand/certificates/N{6,8,9}K6_t2.json` via `check_certificate.py` and Lean `Files6`/`Files8`/`Files9` | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Maddah-Ali and Niesen (2014) | arXiv v2 (`IEEE Trans. Inf. Theory`, 60(5):2856–2867, DOI `10.1109/TIT.2014.2306938` verified) | `https://arxiv.org/pdf/1209.5807v2` | Theorem 1 and Section V (pair-indexed placement and triple XOR delivery for $t=2$) |
| Tian (2018) | Published journal (`Entropy`, 20(8):603, DOI `10.3390/e20080603` verified) and arXiv v3 | `https://www.mdpi.com/1099-4300/20/8/603`, `https://arxiv.org/pdf/1611.00024v3` | File/user symmetry reduction, space sharing, Proposition 3.1 (arXiv v3) |
| Yu, Maddah-Ali, and Avestimehr (2019) | arXiv v2 (`IEEE Trans. Inf. Theory`, 65(1):647–663, DOI `10.1109/TIT.2018.2870566` verified) | `https://arxiv.org/pdf/1702.04563v2` | Theorems 2 and 4, eqs. (11), (12), (14) for peak rate; independently re-evaluated in exact rational arithmetic |
| Brembilla et al. (2026) | arXiv v1 (`Proc. IEEE ICC`, 2026, pp. 1–6, DOI `10.1109/ICC59461.2026.11587725` verified) | `https://arxiv.org/pdf/2511.19639v1` | Fig. 4 and 6-user/6-file ($M=2, R=4/3$) discussion under linear coding with common information |

For IEEE journal articles, the versions inspected were author arXiv preprints plus verified bibliographic/DOI metadata; no claim depends on a journal-only change. Round-2 literature search also checked competing unrestricted converses (cut-set bound, Sengupta–Tandon–Clancy 2015, Ghasemi–Ramamoorthy 2017, Wang–Lim–Gastpar 2016/2018) and recent coded-caching converse literature through 2026; cut-set yields $2/3$, YMA Theorem 2 subsumes the Wang–Lim–Gastpar sliding-window structure, and Brembilla et al. (2026) confirm $(6,6,2)$ remained open without linear-coding assumptions.

## Round-by-Round Review Log

### Round 1 (2026-12-11, Codex drafting and validation)

- Reused the six-file certificate from the December 7 attempt; searched for the eight- and nine-file demand sets and checked all three rational sums separately from the optimizer (960 conditional mutual information terms total across the three certificates).
- Built `InfoTheory.PaperProofs.CachingSixCorners` and replayed all seven modules individually with `leanchecker` using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Checked author acknowledgments against `contributors/humans.yml` (no opted-in human contributor used).
- Left `editorial_status: major-update` pending independent fresh-context adversarial review.

### Round 2 (2026-12-12, independent fresh-context adversarial referee)

- **Lean unfolding & formal audit (read-only):** Independently inspected `Problems/CodedCachingExactTradeoff.lean`, `CodedCachingAnalyticT1Support/{CodeRank,Symmetry}.lean`, `CachingSixAchievable.lean`, `CachingSixConverse.lean`, `CachingSixCorners.lean`, and `CachingSixConverseSupport/{Replay,Files6,Files8,Files9}.lean`. Verified exact 1-to-1 correspondence between all definitions, Theorem 1 equations (1)–(3), Corollary 1, and Lean declarations. Confirmed zero `sorry`, `axiom`, `native_decide`, `unsafe`, or compiler-trust escapes across all 7 modules, and confirmed every module ends with an active `run_cmd` standard-axiom guard.
- **Independent mathematical & arithmetic audit:**
  - Re-ran `check_certificate.py` on `N6K6_t2.json`, `N8K6_t2.json`, and `N9K6_t2.json`: all three passed with 0 leftover entropy terms, 0 negative weights, $\sum_d p_d = 1$, and exact RHS $17/6$, $29348/9045$, $73267/24906$.
  - Verified the Appendix A worked row for $N=8$ ($i = W_6$, $j = X_{111678}$, $S = \{W_7, W_8, Z_1, Z_3, Z_4, Z_5, Z_6, X_{112345}\}$, $w = 63510972197/5643645622920$) directly against `N8K6_t2.json` and `Files8.lean` (row 0, weight $317554860985 = 5 \cdot 63510972197$), confirming decoding closure inserts $W_1, \dots, W_5$ and adding either $i$ or $j$ yields the full class.
  - Independently re-verified Table 1 values for YMA Theorems 2 and 4 over all exact piecewise intervals ($1, 1, 1$ and $11/10, 7/6, 11/10$).
  - Checked group action consistency ($d'_{\sigma(j)} = \pi(d_j)$), closure invariance, sign convention in eq. (4) and Appendix A, and $\epsilon \downarrow 0$ limit step.
- **Literature & BibTeX verification:** Verified all four DOIs (`10.1109/TIT.2014.2306938`, `10.3390/e20080603`, `10.1109/TIT.2018.2870566`, `10.1109/ICC59461.2026.11587725`) and checked competing unrestricted converses via web search.
- **Minor edits applied in Pass 2:**
  1. Updated `\thanks` and `\section*{Acknowledgment}` in `main.tex` to remove `"Independent manuscript review is pending."` and record completion of independent AI referee cross-checking (preserving the verbatim Alphabet Inc. employer disclaimer).
  2. Tightened Section I positioning (explicitly stating that prior analytic converses fall short at one-third memory and pointing to the Appendix verification procedure).
  3. Eliminated minor dummy-variable reuse in Section IV (`h(U,V)` $\to$ `h(A,B)` with explicit singleton shorthand, avoiding clash with the restricted label set $V$).
  4. Updated `README.md` status line and `% PAPER-DATE` stamp to `December~12, 2026`.
- **Disposition:** All four editorial axes meet the Note Preprint threshold (`5/5, 3/5, 3/5, 4/5`), Lean correspondence is 100%, and lint/compile checks pass cleanly. Promoted to `editorial_status: t-it-ready` (`paper_type: note`, `verified: 2026-12-12`).

## Known Limitations / Open Scope

- Results apply to the three finite library sizes $N \in \{6, 8, 9\}$ for $K = 6$ users at $M = N/3$ ($t = 2$); general-parameter analytic converses at $t \ge 2$ and other memory values remain open.
- In Round 2, Lean `.olean` files were not rebuilt from scratch (read-only audit confirmed zero escapes, intact `run_cmd` standard-axiom guards on all 7 modules, and prior Round-1 kernel replay); `CachingFileGrouping.lean` also imports `CachingSixAchievable` and `CachingSixConverse`.
