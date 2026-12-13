---
paper: ising-channel-capacity-bracket
editorial_status: major-update
paper_type: note
human_contributors: []
target_venue: "Note Preprint"
category: channel-capacity
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Note track, held at major-update: certified bracket 0.5441143 <= C_Ising <= 0.5448162 and the Sharov-Roth Thm 2.1 counterexample were independently re-derived and re-computed by a fresh-context referee (no mathematical error found in any numbered result); remaining blocker is the Lean gate for Lemmas 1-2, on which Theorems 1-2 depend."
next_steps: "(1) Formalize Lemma 1 (de Bruijn dual bound with potential certificate) and Lemma 2 (Birch-type bound for stationary order-mu inputs) under lean/InfoTheory/PaperProofs/, or obtain an explicit editorial ruling. (2) Optional: read Mohanan-Thangaraj 2019 and Berger-Bonomi 1990 full texts if a legitimate copy appears. (3) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug, rebuild site."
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

### Round 2 — fresh-context referee (2026-12-13, Pass 2, adversarial)

The referee did not write the manuscript. It read `MANUSCRIPT_STANDARDS.md`, the AGENTS.md manuscript protocol, the template, `main.tex`, `references.bib`, `README.md`, this ledger, the code, and the three attempts in `attempts/ising-channel-capacity/`. Primary sources were downloaded and read as text (see the literature addendum below).

**Scores (four axes).**
- **Correctness & Rigor: `4/5`.** No mathematical error was found in any numbered result. Lemmas 1 and 2 were re-derived independently and all four certified computations were re-run, three of them with independent code. The score is below `5/5` for two reasons. Lemmas 1 and 2 are numbered results without Lean backing, which §1.6 forbids, and Theorems 1 and 2 rest on them, so the analytic step is not covered by the NUMERIC label. Second, the abstract contained one false sentence (fixed, see below).
- **Originality & Technical Novelty: `3/5`.**
  - The upper-bound method is not new. It is the dual bound with Markov test distributions, evaluated as a maximum cycle mean on an input-window graph (Thangaraj 2017, Sec. II–III, and Huleihel et al. 2021, Thms 5–6, App. E). Huleihel et al. explicitly say that higher orders were evaluated and give "minor improvement".
  - What is new is the following:
    - (a) The potential/Bellman-inequality certificate, which makes the bounds exactly checkable.
    - (b) The first published values at orders 4–10, which turn out to be not so minor: $3.2\times10^{-3}$.
    - (c) The first certified lower bound above the first-order Markov value $0.5111$ of Iyengar–Siegel–Wolf.
    - (d) The refutation of Sharov–Roth Thm 2.1. This is a genuine, structurally explained error in an IEEE T-IT theorem, and its lower bound $0.5451$ is quoted as state of the art by Huleihel et al.
  - (d) alone clears the Note bar. The convexity remark is elementary, and the text now says so.
- **Significance & Scope: `3/5`.** The Ising channel is a classical open problem. Before this paper the literature's bracket $[0.5451, 0.5482]$ was in fact invalid at its lower end. The paper replaces it with a correct certified bracket of width $7\times10^{-4}$. The exact value remains open and no structural insight into the optimizer is offered.
- **Clarity, Conciseness & Exposition: `4/5`.** The roadmap, barrier, and sharpness paragraphs are clear. The certification mechanics are in the appendix, and Table I answers the §1.5.3 positioning questions. It is not higher because a few numerical side claims needed tightening (fixed below).

**Strongest case for rejection.** The upper bound is the textbook dual bound run at a higher Markov order than Huleihel et al., who anticipated exactly this. It moves a non-tight number by $3\times10^{-3}$ without closing the gap or revealing anything about the optimal input. What remains is an erratum to Sharov–Roth, which a T-IT editor might prefer as a short correspondence rather than a paper. **Rebuttal (accepted for a Note):** the erratum invalidates the lower bound that the field currently quotes. The counterexample is not a degenerate loophole: it is a genuine stationary chain with all transition probabilities in $(0,1)$, the faulty conditional-independence step is identified, and the first-order case is shown to survive. The certified two-sided bracket is the first correct statement of where $C_{\rm Is}$ lies, and its width $7\times10^{-4}$ is about $50\times$ narrower than the best valid prior bracket $[0.5111, 0.5480]$.

**Independent re-derivations.**
- **Lemma 1.** Checked the golden formula $I = \sum_x P(x)D(P_{Y|x}\|Q^n) - D(P_Y\|Q^n)$ with $Q^n>0$, and checked that $D = m - \#\text{flips}(x_0^m) + \sum_{t>m} r_Q(x_{t-m-1}^t)$. The window–output alignment is right: $s=1$ maps to $Y_{t-m}$ and $s=m+1$ to $Y_t$. The telescoping orientation matches (6): edge $w_1^{m+1}\to w_2^{m+2}$, and the boundary term is $\varphi(x_{n-m}^n)-\varphi(x_0^m)\le\operatorname{span}\varphi$. For $\min_\varphi$, longest-path potentials for the weights $r-\rho$ are finite because the graph is finite with no positive cycle, and they give $\bar\rho\le\rho$. Also checked Remark 1's tangent-cut description: $2^{-L_0}+2^{-L_1}\le1$ holds iff $qL_0+(1-q)L_1\ge h(q)$ for all $q$, by Gibbs in one direction and $q_i = 2^{-L_i}/S$ in the other. All correct.
- **Lemma 2.**
  - $I(X_1^n;Y_1^n)\ge I(X_1^n;Y_2^n)$, and stationarity shifts this to $H(Y_1^{n-1})-(n-1)p_f$. $V_t=(S_t,Y_t)$ is Markov because $Z$ is i.i.d. and $S$ is first-order. Birch's bound appears in Cover–Thomas 2nd ed. as Thm 4.5.1.
  - Dropping $Y_1$: $(X_0,Z_1)\perp(X_2^{k+1},Z_2^{k+1})\mid S_1$. For $\mu\ge2$ this holds because $X_0,X_1\in S_1$; for $\mu=1$ it follows from the Markov property.
  - Correct. Ergodicity is indeed not needed.
- **Sharov–Roth App. A.** Read in the authors' accepted manuscript, pp. 16–17: eqs. (38)–(40) and the sentence "Yi does not depend on Y1^{i−ζ} given X_{i−ζ}". The channel alignment $Y_t = X_{t-Z_t}$ (their eq. (1)) matches the manuscript's convention. The manuscript's diagnosis is accurate. The needed independence $Y_i\perp Y_1^{i-\zeta}\mid(Y_{i-\zeta+1}^{i-1},X_{i-\zeta})$ holds for $\mu=1$ and fails generically for $\mu\ge2$, and the remaining steps (38), (39), chain rule, conditioning, and shift are valid for all $\mu$. Remark A.1 (Markov sources achieve capacity) does not rescue the step. The correction is stated respectfully and precisely. It names the theorem (Thm 2.1 at $p=1/2$, $\zeta=3$, every $\mu\ge3$) and gives an explicit dyadic counterexample in Table IV. It says what survives ($\mu=1$; $\mu=2$ is undecided and labelled as such) and what is not re-examined (Thm 2.2).

**Re-runs (Apple Silicon, 10 cores, Python 3.14.3; all from `code/`).**

| Command | Result | Wall |
|---|---|---|
| `referee_verify_exact.py m cert/Lq_m$m.npy`, m=3..10 | identical to Table II in every digit (m=10: `544816109234e-12`) | ~3 s |
| `verify_upper.py` m=3, 10 | `0.547993472050159`, `0.544816109223856` | ~1 s |
| **new** `referee2_upper_indep.py` m=3..10 (referee's own: Decimal-ln trusted base, own bisection/Bellman–Ford potentials) | m=3 `547993472061e-12` … m=10 `544816109235e-12`; all within $10^{-12}$ of Table II | 3.7 s |
| `REFEREE_NPROC=7 referee_markov.py exact cert/K8sym.npy 8 17 24` (15-min alarm) | `RIGOROUS lower bound C_Ising >= 0.544114314763368` (identical) | 260.5 s |
| **new** `referee2_lower_indep.py cert/K8sym.npy 8 12` (own float forward recursion) | `0.5436778118` (Table III: 0.543677811) | 1.8 s |
| `referee_sr_counterexample.py` | (3,3) `0.565467524364`; (4,3) `0.565467510278`; (4,4) `0.545819599422` | 0.2 s |
| **new** `referee2_sr_indep.py` (own enumeration of $X_{-1}^4$, $Z_2^4$ under the stationary law) | SR quantity `0.5654675243639` and flip probability `0.311545791513` agree to 12 digits | <1 s |
| `hspks_thm8_check.py` | four constraints $>0$; objective $\le 0.548004336273$ | 0.2 s |
| `referee_bruteforce.py 3 11` | max deviation `7.99e-15` | 1 s |
| **new** `isw_first_order.py` | `(0.51111838…, β=0.307)` | <1 s |

**Rounding audit.** In `referee_verify_exact.py` the series powers are rounded toward zero, and the remainder includes $4N\cdot2^{-160}$, which dominates the propagated rounding. For $k<0$, the lower end of $\ln x$ uses $k\cdot\ln2_{\rm hi}$. $-\log_2 q$ is bounded above by $-(\ln q)_{\rm lo}/(\ln 2)_{\rm lo}$, and the final decimal is the ceiling. The index convention `Lup[2c+y]` with $y$ the $(m+1)$-bit output integer is consistent. In `referee_markov.py`, the denominators $2^{(B+1)t}$ are exact, the sums equal to $2^{\rm den}$ are asserted, and the 50-digit `Decimal` error is $\ll10^{-30}$ margin. Every printed number has the correct direction:
- upper bounds: $0.544816109234\to0.54481611\to0.5448162$; $0.547993472061\to0.54799348$; $0.548004336273\to0.54800434\to0.5480044$;
- lower bounds: $0.544114314763\to0.544114314\to0.5441143$; $0.565467524364\to0.56546752$ (and $0.5654$ in the abstract); $0.5111184\to0.5111$.

The code comment "|z| <= 1/7" in `ln_enclosure` is slightly off (the true bound is $1/5$), but this is harmless because the assert is $\le1/3$ and the remainder uses the actual $z$.

**Errors found and fixes applied (in `main.tex` unless noted).**
1. **Abstract, false claim.** The abstract said the counterexample value $0.5654$ is "above all published upper bounds on the capacity without feedback". The published Berger–Bonomi upper bound is $0.6723$, so this was false. Changed to "above the best published upper bounds, including their own". Also "corrects two published statements" became "bears on two published results", because the Huleihel et al. item is a sharper evaluation, not an error. The abstract is now 247 words.
2. **Missing prior art.** The manuscript did not cite Iyengar–Siegel–Wolf 2011 (IEEE Trans. Magn. 47(1):35–45, DOI verified via Crossref; arXiv:1010.4603 read). They introduced the generalized channel and gave first-order Markov bounds. Their $L^{M1}_2$ at $p=1/2$, maximized over $\beta$, gives a valid $C\ge0.5111$. This was re-computed in `code/isw_first_order.py` and matches the $0.511$ tick in SR Fig. 4 and their $\beta^*(1/2)\approx0.31$. With $0.5451$ invalid, this is the best valid published lower bound, so it is now cited in Section I, in Table I, and in contribution 2. The added bib entry is cited.
3. **Theorem 2 wording.** It said the stored kernel's "transition probabilities are multiples of $2^{-24}$". In fact `cert/K8sym.npy` holds floats (min $9.3\times10^{-14}$), and the verifier rounds them to the $2^{-24}$ grid, so 63 entries become 0 and 63 become 1. The statement now defines $K_8$ as the rounded kernel and notes that the stationary law is unique. Uniqueness holds because the exact elimination with the normalization row is nonsingular. Validity is unaffected.
4. **"$U_m$ decreases strictly from $m=4$ to $m=10$".** Only upper bounds on $U_m$ are certified, and a lower bound exists only at $m=6$, so this was unproved. It now reads "the certified bounds decrease strictly".
5. **Conclusion.** The text said the lower bound moves "by about $3\times10^{-5}$ per step of $k$". Table III gives $5.2\times10^{-5}$ per step on $k=14\to17$, so the text now says that.
6. **Convexity novelty claim.** The convexity in $(\bar\rho,\varphi,L)$ is equally valid for Thangaraj's memoryless constrained channels, since there too the state lies in the window. The text now says the observation is elementary and general, instead of "answers, for this channel".
7. `README.md`: lists the new scripts.

After the fixes, `python3 scripts/check_papers.py --compile ising-channel-capacity-bracket` gives 0 errors with no warning for this slug (0 undefined, 0 overfull; the two warnings belong to other papers). The new manuscript wording is free of leakage (grep for catalog/frozen/InfoTheory/attempts/REVIEW/CI/agent names: only the required `\thanks` and Acknowledgment disclosures). All 19 bib entries are cited, and no `amsthm` or `\tableofcontents` is used.

**Literature addendum (versions read by the Round-2 referee).**

| Reference | Version | What was checked |
|---|---|---|
| Sharov–Roth 2017 | authors' accepted manuscript (`ronny.cswp.cs.technion.ac.il/.../bellman.pdf`) | eq. (1) and alignment, Thm 2.1 / eq. (4) verbatim, Fig. 4 ticks 0.511/0.545/0.551, Remark A.1, App. A eqs. (38)–(40) |
| Huleihel et al. 2021 | arXiv:1911.02113v3 | Sec. V-B, eq. (19), Thm 8 and eq. (20) (constraint polynomials identical to `hspks_thm8_check.py`), "approximately 0.5482", "minor improvement … when k is increased"; no convexity claim; cites Mohanan–Thangaraj only generically, and in 2021 still names SR as the best Ising bounds, so no Thangaraj-group Ising bound exists |
| Thangaraj 2017 | arXiv:1609.00189v2 | Thm 1 / Cor. 2 (cycle-metric equalization, KKT constraint); "nonlinear and may not be convex" (Sec. III end) and Sec. IV; channels are memoryless with runlength-constrained inputs (BSC/BEC/BIAWGN); no Ising channel |
| Iyengar–Siegel–Wolf 2011 | arXiv:1010.4603 | symmetric Markov-1 bounds $L^{M1}_{0,1,2}$, $U^{M1}_{0,1,2}$, $\beta^*(1/2)\approx0.31$ |
| Elishco–Permuter 2014 | arXiv:1205.4674 | $0.5031\le C\le0.6723$ reported for Berger–Bonomi; $0.575522$ |
| Huang–Kavčić–Ma (arXiv:0904.1150v6) | arXiv | noncontrollable FSCs only; no Ising; not relevant |
| Mohanan–Thangaraj 2019 | not accessible (no arXiv/author copy found; dblp confirms metadata) | abstract only: Gaussian single-tap ISI/dicode; it is not plausible that it contains Ising results, because Huleihel et al. (2021, citing it) still name SR as the Ising state of the art. Non-blocking. |

Novelty search (2026-12-13): web searches for non-feedback Ising capacity bounds 2023–2025, Mohanan–Thangaraj, the ISIT 2018 Mohanan–Rajagopalan–Thangaraj paper, and Poset-Markov channels (arXiv:2506.19305, feedback only). These found no prior certified bracket, no erratum to SR Thm 2.1, and no non-feedback upper bound below $0.5480$.

**Disposition.** Note (`paper_type: note`). `editorial_status` stays `major-update`. The only remaining **blocking** item is the §1.6 Lean gate: Lemmas 1 and 2 are numbered results without Lean backing, and Theorems 1 and 2 depend on them. Lemma 1 is finite-$n$ algebra (golden formula, telescoping, longest-path potential) plus a limit, and is a realistic formalization target. Lemma 2 needs Birch's inequality for a function of a stationary Markov chain, which is heavier. An editorial ruling is the alternative. Non-blocking: Berger–Bonomi and Mohanan–Thangaraj full texts. The SR IEEE Xplore version was not read; the accepted manuscript suffices under §1.3. Not `t-it-ready`.
