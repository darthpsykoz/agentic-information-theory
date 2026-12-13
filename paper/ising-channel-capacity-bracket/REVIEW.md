---
paper: ising-channel-capacity-bracket
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Draft Note: certified bracket 0.5441143 <= C_Ising <= 0.5448162 for the Ising channel without feedback (exact rational certificates, two independent upper-bound verifiers), plus two literature corrections (Huleihel et al. 2021 Thm 8 evaluates to <= 0.5480044, not 0.5482; Sharov-Roth 2017 Thm 2.1 false for Markov order >= 3, so the quoted lower bound 0.5451 is invalid); numeric results certified, two short analytic lemmas not yet Lean-formalized."
next_steps: "(1) Fresh-context adversarial referee pass (Pass 2). (2) Lean formalization of Lemma 1 (de Bruijn dual bound) and Lemma 2 (Birch-type lower bound) under lean/InfoTheory/PaperProofs/, or explicit editorial ruling that they may remain as proved-in-text lemmas. (3) Optional: read Berger-Bonomi 1990 and Mohanan-Thangaraj 2019 full texts (paywalled; not accessed)."
tags: [ising-channel, finite-state-channels, channel-capacity, dual-capacity-bound, markov-test-distributions, maximum-cycle-mean, birch-bounds, certified-computation, literature-correction]
---

# Peer Review & Editorial Ledger: `ising-channel-capacity-bracket`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1 only.
- **Preprint category:** `Note Preprint`. The paper makes a focused contribution: a certified numerical bracket for one classical channel and two corrections to published results. The method (dual bound with Markov test distributions on a window graph) is standard. The new technical points are modest: the open-loop de Bruijn reduction with a potential-only certificate, the convexity of the test-kernel optimization in $(\bar\rho,\varphi,L)$, and exact certification. There is no structural theorem, so it is not a Full Paper.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`. All four numerical results are certified, re-run by the drafter, and independently double-checked. The two analytic lemmas are short and complete in the text but are **not Lean-formalized** (verdict `NONE`), so this axis cannot reach `5/5` under §1.6 until they are formalized or ruled admissible.
  - **Originality & Technical Novelty:** `3/5`
  - **Significance & Scope:** `3/5`. This is a classical open channel. The upper bound improves by $3.2\times10^{-3}$ over the correctly evaluated literature, and there are two literature corrections, one of them a false published theorem.
  - **Clarity, Conciseness & Exposition:** `4/5`
- **Standalone compliance:** checked by `check_papers.py` (no leakage patterns). The manuscript mentions only "supplementary verification code" and "the arXiv version" of a cited paper.
- **Build check:** `python3 scripts/check_papers.py --compile ising-channel-capacity-bracket`. See the Round 1 log for the result.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Incrementality.** The dual bound with Markov test distributions is classical (Topsøe; Vontobel–Arnold 2001; Thangaraj 2017; Mohanan–Thangaraj 2019; Huleihel et al. 2021). Huleihel et al. explicitly say that higher Markov orders give "minor improvement". On this view, the upper bound is the same method at a higher order, the gain is only $3.2\times10^{-3}$, and the exact value remains open.
- **Why it is (probably) overcome for a Note.**
  - (a) The bracket is the first certified two-sided result for this channel. Its width is $7.0\times10^{-4}$, against the previously "known" $[0.5451, 0.5482]$, whose lower end is false.
  - (b) The paper corrects a published theorem (Sharov–Roth Thm 2.1). It gives an explicit, exactly verified counterexample, identifies the precise faulty step, and states the valid first-order case. This correction stands independently of any new computation, because the counterexample value $0.5655$ exceeds the published upper bounds $0.551$ (theirs) and $0.5480$ (Huleihel et al.).
  - (c) The convexity in $(\bar\rho,\varphi,L)$ answers, for this class of channels (state inside the input window), the nonconvexity concern raised by Thangaraj (2017, Sec. III end).
  - The novelty claim for (c) and the de Bruijn reduction is modest. A referee may reasonably rate Novelty `2–3`. If Novelty is `<= 2`, the honest disposition would be to fold the corrections into a short correspondence-style note.
- **Loophole risk.** None. The counterexample chain has all transition probabilities in $(0,1)$ and is a genuine stationary order-3 Markov chain, as required by the theorem's hypothesis. The failure is structural: the dropped conditioning on the context. It is not a degenerate edge case.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (de Bruijn dual bound; `min_φ` equals the max cycle mean) | none. The proof is complete in the text (≈15 lines). It is a special case of Huleihel et al. 2021 Thms 5–6 (cited); the potential-certificate form is proved directly. | `NONE` (Lean queue) |
| Theorem 1 ($C\le0.54481611$, Table II, $m=3..10$) | `code/referee_verify_exact.py` (exact rationals, series log enclosures); second independent check `code/verify_upper.py` | `NUMERIC` |
| Lemma 2 (Birch-type lower bound for stationary order-μ inputs) | none. The proof is complete in the text. It uses Birch 1962 / Cover–Thomas Thm 4.5.1 (cited). | `NONE` (Lean queue) |
| Theorem 2 ($C\ge0.5441143$, Table III) | `code/referee_markov.py exact` (exact rationals, correctly rounded Decimal ln, margin $10^{-30}$) | `NUMERIC` |
| Proposition 1 (strictly feasible point of HSPKS (20); $C\le0.5480044$ given HSPKS Thm 8) | `code/hspks_thm8_check.py` (exact rationals + series log enclosure); relies on HSPKS Thm 8 | `NUMERIC` + `CITED` |
| Proposition 2 ($\varrho(3,3,\tfrac12)\ge0.56546752$) | `code/referee_sr_counterexample.py` (exact rationals, Decimal ln, margin $10^{-30}$) | `NUMERIC` |
| Corollary 1 (SR Thm 2.1 false for ζ=3, μ≥3; 0.5451 invalid) | one-line consequence of Proposition 2 + Theorem 1 (or + Proposition 1/HSPKS Thm 8) | `NUMERIC` (by the above) |
| Remark 1 (convex program), Remark 2 (convergence $U_m\downarrow C$) | Remarks only. Remark 2 is explicitly labelled "not formally verified" and is not used. | — |
| Floating-point statements in the text: Karp column of Table II, Birch upper column of Table III, SLSQP minimum 0.5479935, the counterexample input's rate $[0.3055,0.3075]$, LP value at $m=6$ | labelled floating point in the text, not numbered results | — |

### Reproduction commands and runtimes (all run by the drafting agent on 2026-12-13; Apple Silicon, 10 cores, Python 3.14, numpy 2.4.4, scipy 1.17.1)

Run from `paper/ising-channel-capacity-bracket/code/`:

| Command | Output (key line) | Wall time |
|---|---|---|
| `for m in 3 4 5 6 7 8 9 10; do python3 referee_verify_exact.py $m cert/Lq_m$m.npy; done` | `m=10: rho_bar <= 544816109234e-12` (all rows of Table II reproduced) | 3.3 s total |
| `for m in 3 4 5 6 7 8 9 10; do python3 verify_upper.py $m cert/Lq_m$m.npy; done` | `m=10: RIGOROUS C_Ising <= 0.544816109223856`; each $m$ within $1.1\times10^{-11}$ of the exact verifier | 3.2 s total |
| `python3 referee_bruteforce.py 3 11; python3 referee_bruteforce.py 5 11` | `max \|D - walk decomposition\| = 7.99e-15` / `7.11e-15` | 1.3 s each |
| `python3 run_lp_dual.py 6 8 <outdir>` | `LP relaxation 0.5468035050505938, exact rho(Q) 0.5468040188848371` | 1.3 s |
| `REFEREE_NPROC=7 python3 referee_markov.py exact cert/K8sym.npy 8 17 24` | `RIGOROUS lower bound C_Ising >= 0.544114314763368` | 322.7 s wall (7 processes) |
| `python3 referee_markov.py exact cert/K_sr_mu4_k5.npy 4 14 20` | `RIGOROUS lower bound C_Ising >= 0.540445422546543` | 15.1 s |
| `REFEREE_NPROC=7 python3 referee_markov.py exact cert/K8sym.npy 8 12 24` | `>= 0.543677811753784` | 13.9 s wall (7 processes) |
| `REFEREE_NPROC=7 python3 referee_markov.py exact cert/K8sym.npy 8 14 24` | `>= 0.543957277598677` | 63.7 s wall (7 processes) |
| float Birch brackets, `markov_input.birch_bounds(K,mu,k)` (Table III last column) | μ=4,k=14: (0.5404454, 0.5404486); K8,k=14: (0.5439573, 0.5442544); K8,k=17: (0.5441143, 0.5442069) | 91 s (k=14 pair); 608 s (k=17) |
| `python3 hspks_thm8_check.py` | constraints $(9.99\times10^{-2}, 2.70\times10^{-5}, 5.63\times10^{-6}, 2.91\times10^{-6})>0$; objective in $[0.548004336273, 0.548004336273]$; `C_Ising <= 5480043363e-10` | 0.15 s |
| `python3 slsqp_thm8.py` (float) | `0.5479934719401339 [0.68397075 0.87407102 0.64071254 0.79011822]`, last three constraints active | ~2 s |
| `python3 referee_sr_counterexample.py` | `(3,3): rho_SR >= 0.565467524364`; `(4,3): >= 0.565467510278`; `(4,4): >= 0.545819599422` | 0.18 s |
| float Birch bracket of the (3,3) chain, `referee_markov.float_mode(K,3,14)` | lower 0.3055681, upper 0.3074182 (SR quantity at ζ=14: 0.3062273) | < 5 s |

Trusted base: CPython `fractions.Fraction`, integer arithmetic, and `decimal.Decimal.ln` (documented as correctly rounded). The upper-bound verifier does not use `Decimal`; its logarithm enclosures are self-contained series bounds. The drafter audited `referee_verify_exact.py` line by line. Rounding directions: the series remainder is bounded explicitly, powers are rounded toward zero with an explicit per-term error budget, $-\log_2 q$ is bounded above by $(-\ln q)_{hi}/(\ln2)_{lo}$, and the final value is rounded up. The audit also checked the big-endian context indexing (`Lup[y]` with $y$ the $(m+1)$-bit output integer, context = first $m$ bits) and the telescoping orientation.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Huleihel, Sabag, Permuter, Kashyap, Shamai (2021) | **Published** IEEE T-IT 67(9):5674–5692 (author-hosted PDF with IEEE Xplore stamp) **and** arXiv:1911.02113v3 (11 Jul 2021) | `https://www.ee.bgu.ac.il/~haimp/IT_Computable_Upper_Bounds_on_the_Capacity_of_Finite-State_Channels.pdf`; `https://arxiv.org/pdf/1911.02113v3` | Sec. V-B text, eq. (19) "0.5451 ≤ C ≤ 0.551" attributed to [45]=Sharov–Roth, Thm 8 and constraint set (20) (identical in both versions), "approximately 0.5482", "minor improvement seen when k is increased", Thms 5–6 (input-driven DP bound), App. E (test distribution $a,b,c,d$, DP state $z=x_{t-4}^{t-1}$, Bellman check only at $z=0000$) |
| Sharov, Roth (2017) | Authors' accepted manuscript (carries IEEE copyright line, "Copyright © 2016 IEEE"); IEEE Xplore version not accessed | `https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2017/03/bellman.pdf` | Channel (1) at $p=1/2$; Thm 2.1 and eq. (4) (definition of $\varrho$, $\mathrm{Mar}_\mu$ = stationary order-μ chains); Thm 2.2, eqs. (5)–(8); Example 2.3 ($\mu=2,\zeta=3$, uses $X_1$-conditioning); Fig. 4 (ticks 0.511, 0.545, 0.551; $\varrho(6,7,p)$ and $\rho(p)$ curves); App. A proof of Thm 2.1, eqs. (38)–(40) and the sentence "Yi does not depend on Y1^{i−ζ} given X_{i−ζ}" |
| Elishco, Permuter (2014) | arXiv:1205.4674v1 (journal version IEEE T-IT 60(9):5138–5149 not accessed; metadata via Crossref) | `https://arxiv.org/pdf/1205.4674` | Abstract: feedback capacity ≈ 0.575522; Introduction: report of Berger–Bonomi bounds $0.5031\le C\le0.6723$ and zero-error capacity 0.5 |
| Berger, Bonomi (1990) | **Not accessed** (IEEE paywall, no open copy found). Cited only for the channel definition and the zero-error capacity. The numerical bounds are cited "as reported in" Elishco–Permuter. Metadata via Crossref (doi 10.1109/18.50386, 36(1):173–180) | — | — |
| Thangaraj (2017) | arXiv:1609.00189v2 (journal IEEE T-IT 63(11):7052–7065 via Crossref) | `https://arxiv.org/pdf/1609.00189` | Abstract; Sec. II (cycle metrics on window graph, Markov test distributions); Sec. III end (optimization "nonlinear and may not be convex, in general") |
| Mohanan, Thangaraj (2019) | **Abstract only** (no open copy found); metadata via Crossref (doi 10.1109/TCOMM.2019.2927209) | — | Cited only generically, as an application of Markov test distributions to binary-input ISI channels |
| Sadeghi, Vontobel, Shams (2009) | arXiv:0711.4406v1 | `https://arxiv.org/pdf/0711.4406` | Abstract and Introduction: bounds on information rates of given sources via auxiliary FSMC (not capacity bounds); ref. [8] = Vontobel–Arnold ITW 2001 described as a Lagrange-duality capacity upper bound |
| Vontobel, Arnold (2001) | Not accessed (IEEE paywall); described via Sadeghi–Vontobel–Shams [8] and Huleihel et al. [22] | — | cited generically |
| Arnold et al. (2006); Vontobel et al. (2008) | Not re-read; metadata via Crossref | — | cited generically as simulation-based rate estimation / generalized Blahut–Arimoto |
| Birch (1962) | Not accessed (Project Euclid fetch blocked); metadata via Crossref (Ann. Math. Statist. 33(3):930–938). The statement used is the textbook form | Cover & Thomas, 2nd ed., Thm 4.5.1 (standard; from knowledge, local copy not available) | Lemma 2 uses $H(Y_n\mid Y_{n-1}^1,X_1)\le \bar H(Y)$ |
| Karp (1978) | Not accessed; metadata via Crossref (Discrete Math. 23(3):309–311) | — | cited only for the algorithm used for the floating-point column |
| Topsøe (1967); Csiszár–Körner (1981); Lapidoth–Moser (2003) | Not re-read. Topsøe and CK are cited as in Huleihel et al. The local CK PDF (1981 Akadémiai Kiadó printing) is a scanned image without text, so no page reference is given | local `~/Downloads/Csiszar and Korner -- ...pdf` | duality bound, generic |
| Gallager (1968); Chen–Siegel (2008) | Not re-read; cited generically (existence of limit for indecomposable FSCs, via Sharov–Roth footnote 2; Markov inputs asymptotically achieve capacity for FSC-ISI) | — | — |

Novelty search (2026-12-13): arXiv API query `all:"Ising channel"` (all results to Dec 2026); web searches for "Ising channel capacity without feedback upper bound lower bound 0.5482 0.5451" and the Sadeghi–Vontobel–Shams and Mohanan–Thangaraj papers; Crossref lookups. None of these turned up a non-feedback Ising upper bound below 0.5480, any erratum or comment on Sharov–Roth Thm 2.1, or any prior certified lower bound above 0.5451. The 2024 duality paper of Huleihel et al. (arXiv 2401.05102) concerns feedback.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Mathematical correctness.**
  - Lemma 1 was re-derived. The telescoping orientation and span term are checked. The $\min_\varphi$ equality is proved via longest-path potentials (no positive cycles after subtracting $\rho$).
  - Lemma 2 was re-derived. Stationarity alone suffices; no ergodicity is needed. The initial state is removed by $I(X_1^n;Y_1^n)\ge I(X_1^n;Y_2^n)$ and a shift. Dropping $Y_1$ from the conditioning is justified separately for $\mu=1$ and $\mu\ge2$.
  - The step in Sharov–Roth App. A was checked against the author PDF. Every other step of their chain is valid for all $\mu$, so the counterexample forces failure of exactly that step.
  - All printed constants are rounded outward: upper bounds up ($0.544816109234\to0.54481611\to0.5448162$; $0.548004336273\to0.54800434\to0.5480044$), lower bounds down ($0.544114314763\to0.544114314\to0.5441143$; $0.565467524364\to0.56546752$; $0.565467510278\to0.56546751$; $0.545819599422\to0.54581959$).
  - Fixed during drafting: an earlier summary printed the upper bound as "0.544816109", which rounds an upper bound *down*. The manuscript uses $0.54481611$ / $0.5448162$.
  - Fixed during drafting: the width is $7.02\times10^{-4}$, so "less than 0.0007" was false and was changed to "about 0.0007".
  - Fixed during drafting: the abstract no longer says "above every known upper bound", because $0.5655 < 0.575522$, the feedback capacity, which is also an upper bound. It now says "above all published upper bounds on the capacity without feedback".
  - Fixed during drafting: the source attempt said the SLSQP minimizer of HSPKS Thm 8 "exactly" equals the $m=3$ kernel entries. It agrees only to $\approx1.1\times10^{-5}$ ($b$: 0.874071 vs 0.874082; $b$ does not enter the objective). The text now says "agree to within $2\times10^{-5}$".
- **Novelty & literature check.** See the log above. Lemma 1 is positioned as a special case of Huleihel et al. Thms 5–6, and the method is credited to Topsøe, Vontobel–Arnold, Thangaraj, Mohanan–Thangaraj, and Huleihel et al.
- **Standalone formatting.** IEEEtran 12pt one-column, `newtxtext`, no `amsthm`, `\IEEEPARstart`, `\markboth` short title only, `\thispagestyle{plain}`. The abstract is one paragraph of 249 words with no math displays, cites, or refs. `IEEEkeywords` is present. `\thanks` and Acknowledgment follow the exemplar pattern; the Acknowledgment states that the analytic lemmas are not Lean-formalized. All 18 bib entries are cited.
- **Compile:** `python3 scripts/check_papers.py --compile ising-channel-capacity-bracket` reports 0 errors and no warnings for this slug (0 undefined refs/citations, 0 overfull hboxes; the two warnings belong to other papers). `stamp_paper_dates.py --check` passes. The PDF has 15 pages.

## Known Limitations / Fatal Weaknesses

- The two analytic lemmas are not Lean-formalized (§1.6 gate). The paper is held at `major-update` for this reason.
- Berger–Bonomi 1990 was not accessed. Its numerical bounds are cited secondhand, explicitly "as reported in" Elishco–Permuter.
- The Sharov–Roth IEEE Xplore version was not accessed; the author accepted manuscript was read. A referee with Xplore access should confirm that Thm 2.1, eq. (4), and App. A are unchanged.
- The $0.551$ value for Sharov–Roth Thm 2.2 is read off their Fig. 4 and is not re-derived.
- No claim about the exact value of the capacity or about finite-order optimality.

## Concrete Next Steps

1. Fresh-context adversarial referee pass (Pass 2). Specific checks for the referee:
   - (a) Independently re-derive Lemma 1 and Lemma 2.
   - (b) Re-run `referee_verify_exact.py` and audit its rounding directions.
   - (c) Re-run `referee_sr_counterexample.py` and confirm that the SR quantity is $H(Y_{\zeta+1}\mid Y_2^\zeta,X_1)$ with the correct index alignment.
   - (d) Check the "Where the proof breaks" paragraph against SR App. A.
   - (e) Judge whether Novelty is ≥ 3.
2. Lean formalization of Lemma 1 and Lemma 2 under `lean/InfoTheory/PaperProofs/IsingChannelBracket.lean`, or an editorial ruling.
3. Coordinator: `stamp_paper_dates.py --check`, `check_papers.py --compile`, register slug, rebuild site.
