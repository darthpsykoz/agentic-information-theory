---
paper: collision-channel-genie-upper-bound
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Round 2 fresh-context referee (3/4/4/4, Full-Paper candidate, Lean-capped): no error found in the load-bearing chain (Lemmas 1-6, Theorem 1 re-derived line by line; both certifiers re-run and the ball certifier audited against Appendix B, including all unbounded-domain tails and the corner; independent drift search max 0.55045 < 0.551). Fixed: a non-outward-rounded bound on psi1/psi2 in Appendix B (the printed 0.454744 and 0.453992 were false), a wrong slack location in Remark 2, the Zhang-Berger value (0.5789, not 0.578), the Cruz-Hajek genie description, and missing credit to Molle for scanning and stopping at two packets and to Cruz-Hajek for the drift architecture."
next_steps: "(1) BLOCKING: Lean 4 formalization of the reduction (Lemmas 1-6, Theorem 1) and of Proposition 1 (or demote Proposition 1 to a remark) in a PaperProofs module, or an explicit editorial ruling. (2) BLOCKING per 1.3: an agent must read the Tsybakov-Likhanov 1987 full text this cycle (MathNet ppi817 PDF is behind a user-agreement page; only the earlier attempt-level referee read it). Confirm 0.5683 and the Zhang-Berger remark, and compare their method with the potential used here. (3) Non-blocking: read Mosely-Humblet 1985 or Verdu 1986 and Gallager 1978 for 0.48776 and 0.4871. Resolve the Mikhailov-Tsybakov English page range (zbMATH 64-67 vs MathNet 63-67). (4) Optional: certify the pointwise slack values of Remark 2 or state them as floating-point evaluations (done in text). (5) Coordinator: Lean checks, stamp --compile, rebuild site."
tags: [random-access, collision-channel, ternary-feedback, collision-resolution, maximum-stable-throughput, genie-aided-converse, potential-function, certified-computation, ball-arithmetic]
---

# Peer Review & Editorial Ledger: `collision-channel-genie-upper-bound`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1 and the Round 2 fresh-context referee (scores 3/4/4/4; see the Round 2 log below, which supersedes the self-scores here).
- **Preprint category:** `Full-Paper Preprint`. Contribution depth, not length: the paper improves a classical converse that stood for 39 years (Tsybakov–Likhanov 1987, `0.5683`) to `0.551`, closing 21.5% of the gap to the best algorithm (`0.48776`). It introduces a reusable proof architecture: a stopping genie with count-only revelation that keeps product-form posteriors, plus an additive potential whose within-slot mixing is controlled by a perspective shadow function, so that arbitrary multi-component actions reduce to single-component inequalities on unbounded domains. It also gives a quantified analysis of the limits of the method (LP evidence near `0.548`, leak table, product-cell obstruction). This is more than a constant adjustment.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`. Every step of the reduction was re-derived while drafting (log below). Both certifiers were re-run unchanged and pass; the negative controls fail. It cannot be `5/5` under §1.6 while Lemmas 1–6, Theorem 1 and Proposition 1 have no Lean backing (verdict `NONE`).
  - **Originality & Technical Novelty:** `4/5`. Genie converses are classical (Molle 1982; Cruz–Hajek 1982). New here: count-only revelation with stopping at two packets, the `G1` (at-least-one) component type, measure-dependent potentials `psi1(u)`, `psi2(w)`, the perspective shadow `P0 V(P1/P0)` handling arbitrary within-slot mixing, and the rigorous certification on unbounded domains. None of these was found in the sources searched.
  - **Significance & Scope:** `4/5`. First improvement of the upper bound of a textbook open problem since 1987. Against this: the gap `[0.48776, 0.551]` stays open, the method appears to saturate near `0.548`, and the bound is computer-assisted.
  - **Clarity, Conciseness & Exposition:** `4/5`. Section I covers prior art (Table I), the barrier, the ingredients and sharpness. The genie and the reduction are each proved in one section with short lemmas. One-step algebra and certification mechanics are in the appendices. Numerical evidence is labelled as such (Remarks 5, Table IV).
- **Standalone compliance:** no repository paths, agent names, internal file names or catalog language in `main.tex` / `references.bib`. The code is referred to only as "the supplementary verification code". Code docstrings were scrubbed of internal paths.
- **Build check:** `python3 scripts/check_papers.py --compile collision-channel-genie-upper-bound` — no errors or warnings for this slug (0 errors, 0 undefined references/citations, 0 overfull hboxes; `--strict-bib` clean). `python3 scripts/stamp_paper_dates.py --check` — exit 0. The PDF has 21 single-column pages.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **The reduction is a long paper proof without formal backing.** Theorem 1 rests on a genie construction whose correctness (posterior closure, feedback determination, independence of scan outcomes, the scan recursion) is checked by hand. An error in one identity would invalidate the bound. Mitigation: the reduction has been re-derived independently three times (original author, a second agent who also relaxed one hypothesis, a fresh-context referee, and again by this drafting pass). The scan bookkeeping was also tested on literal Poisson points (240 000 trials, 0 feedback mismatches; Monte Carlo means agree with the exact recursion). Still, a Lean formalization is the only route to `5/5` correctness.
- **It is "just a number" from a computer.** The improvement `0.5683 -> 0.551` is certified numerically, and the method's own limit (about `0.548`, heuristic) is far from `0.48776`. A referee could argue that the paper does not change our understanding of the true capacity. Response: the problem has had no converse progress for 39 years, and the bound is a theorem about all algorithms, including non-FCFS and memory-exploiting ones. The method is reusable: any product-form genie with an additive potential reduces to single-component inequalities. Section VI identifies precisely where the remaining slack comes from (multi-component slivers) and why product-form genies cannot remove it (Proposition 1).
- **Trust base of the certificate.** Primary: Arb ball arithmetic (python-flint 0.9.0), Python `fractions`, and the correspondence between ~550 lines of Python and conditions (F), (G1), (G2). The second certifier is independent code and arithmetic, but it trusts numpy transcendental accuracy to 1e-13.
- **Prior-art overlap.** The Tsybakov–Likhanov method was read only by an earlier referee (full Russian text) and only via the MathNet abstract by this drafting pass. If their potential were in fact equivalent to ours, novelty would drop, but it would not affect the improvement of the constant. The referee's reading records a different structure (successes plus a scanned-measure term, multiplicity-2 conflict accounting and a feedback-entropy term).
- **Disposition.** None of these objections is fatal for a Full Paper once the Lean gate is resolved or explicitly waived. If a referee rates Novelty or Significance `<= 3`, the fallback is the Note track. The certified bound itself stands either way.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Lean declarations are in the namespace `InfoTheory.PaperProofs.CollisionChannelGenieUpperBound`. The guarded entry module imports the five supporting modules `Shadow`, `PoissonCells`, `Scan`, `CellReduction`, and `Composition`.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (stability ⇒ throughput; Cesàro delay variant) | The stochastic backlog identity and the limits under the two delay conditions remain open in Lean. | `NONE` |
| Lemma 2 (product structure of state events under PPP) | `conditional_product_rectangle` proves the product of two finite laws remains a product under rectangular conditioning. `poissonCellConditioned_eq_cond`, `poissonCell_G1_probabilities`, `poissonCell_G2_probabilities`, and `poissonCell_singleton_probability` prove the count-level consequences for independent Poisson splits. The spatial PPP restriction law, fresh-region independence, and conditional point locations remain open in Lean. | `WEAKER` |
| Lemma 3 (feedback determination, posterior closure, finite transcript σ-algebra) | `feedbackScan_eq_min_sum` proves the count reconstruction. `count_event_rectangles` proves the eight count-event rectangle identities. The adaptive transcript and full state-event induction remain open in Lean. | `WEAKER` |
| Theorem 1 (reduction: (F),(G1),(G2) ⇒ `E[J_T] <= cT`, `C_RA <= c`) | `fresh_drift_le` and `finite_scan_drift_le` bound the finite scan with the printed transition and gain recursion. `expected_throughput_with_terminal_potential` gives the telescoping bound for expected successes and potential from the one-slot drift. The derivation of the recursion for each adaptive transcript and the reduction from arbitrary stable CRA policies remain open in Lean. | `WEAKER` |
| Lemma 4 (closed form and monotonicity of `S_beta`) | `shadowSup_eq`, `shadowSup_le_of_box` | `MATCH` |
| Lemma 5 (`K`-cell contraction of the perspective, `beta <= 1`) | `perspective_singleton_le` | `MATCH` |
| Lemma 6 (one scan step through a `G1`/`G2` piece) | `gOneStep_drift`, `gTwoStep_drift`, with `gOneLaw_is_conditional`, `gTwoLaw_is_conditional`, `gOneCertificate_eq_scan`, and `gTwoCertificate_eq_scan` | `MATCH` |
| Theorem 2 (certificate `c = 551/1000` satisfies (P),(F),(G1),(G2)) | `code/certify_ball.py main0551` (Arb ball arithmetic, primary); `code/certify_float.py` (independent float intervals) | `NUMERIC` |
| Corollary 1 (`C_RA <= 0.551`) | Theorem 1's operational reduction is still open in Lean. Theorem 2 supplies the numeric certificate. | `NONE` (reduction) / `NUMERIC` (certificate) |
| Remark 4 (degree-5 certificate gives `0.553`) | `code/certify_ball.py deg5_0553` | `NUMERIC` (stated as a remark) |
| Proposition 1 (product-cell trichotomy) | `product_cell_trichotomy` | `MATCH` |
| Remark 5, Table IV, Section VI drift/MC statements | `design_lp.py`, `leak_lp.py`, `drift_search.py`, `genie_monte_carlo.py` | heuristic (labelled "numerical evidence; not a proof") |

The manuscript's verification remark describes the ball and interval certificates and the text's analytic reduction. The ledger now identifies the kernel-checked analytic steps. The proof of `shadowSup_le_of_box` verifies the upper enclosure direction: upper bounds on `A` and lower bounds on `B,C` give an upper bound on `S_beta`. The interval certificate retains its separate numeric status.

If the manuscript states the verified parts separately, Lemma 2 can state product conditioning and the split-count laws, Lemma 3 can state count reconstruction and its count-event rectangles, and Theorem 1 can state the finite scan bound from the given recursion and the finite-horizon bound from the expected drift inequality. The operational result requires the corresponding spatial and adaptive-policy steps.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Checked |
|---|---|---|---|
| Tsybakov–Likhanov 1987 | MathNet record and abstract (English page), this pass; full Russian original read by the earlier referee (recorded in its report) | `https://www.mathnet.ru/eng/ppi817` | Venue Probl. Peredachi Inf. 23(3):64–78, Engl. Probl. Inf. Transm. 23(3):224–236; abstract "C <= 0.568", improves Zhang–Berger 21(4):83–87. The value `0.5683` and the remark that a Zhang–Berger inequality is incorrect come from the referee's full-text reading. The full text sits behind a MathNet user-agreement page, which this pass did not click through. |
| Cruz–Hajek 1982 | Published IEEE version (author-hosted scan), pages 402–405 read as images | `https://hajek.ece.illinois.edu/Papers/CruzHajek82.pdf` | Abstract (0.6126); intro list of prior bounds (Pippenger 0.744, Hajek 0.711, Humblet 0.704, Molle 0.674, Tsybakov–Mikhailov 0.587); Table I (genie reveals packet locations); state space (known packets, Poisson `F`, Poisson regions conditioned on >= 2); linear potential `V = (0.3875, 0.5708, 1)`; reference list (bibliographic data for Capetanakis, Hajek, Humblet, Massey, Molle, Pippenger, Tsybakov–Mikhailov 1978, Mikhailov–Tsybakov 1981). |
| Molle 1982 | Published IEEE version (author-hosted scan), pp. 396–397 | `https://www.cs.ucr.edu/~mart/preprints/molle_ieee_trans_infth82.pdf` | Abstract (0.6731 in the Poisson limit); genie labels two busy points per collision; stability = stationary distribution exists; intro values (tree ≈0.43, FCFS ≈0.487, Mosely–Humblet ≈0.488). |
| Zhang–Berger 1985 | zbMATH record 0603.94004 (API) | `https://api.zbmath.org` | Probl. Inf. Transm. 21:313–317, transl. from Probl. Peredachi Inf. 21(4):83–87. Text not read. |
| Mikhailov–Tsybakov 1981 | zbMATH record 0484.94004; Cruz–Hajek ref. [11] | `https://api.zbmath.org` | Probl. Peredachi Inf. 17(1):90–95; Engl. 17:64–67; value 0.587 (from Cruz–Hajek). Text not read. |
| Tsybakov–Mikhailov 1978 | MathNet record ppi1558 (via search); Cruz–Hajek ref. [10] | `https://mathnet.ru/eng/ppi1558` | Probl. Peredachi Inf. 14(4):32–59; Engl. 14(4):259–280. |
| Pippenger 1981; Hajek 1982; Capetanakis 1979; Gallager 1985; Tsybakov 1985; Ephremides–Hajek 1998 | zbMATH records 0458.94034, 0492.94004, 0414.94019, 0587.94001, 0587.94002, 1125.94302 | `https://api.zbmath.org` | Bibliographic data only. |
| Mosely–Humblet 1985; Verdú 1986 | Bibliographic records (IEEE metadata via search; MIT DSpace record of LIDS-P-1194) | `https://dspace.mit.edu/handle/1721.1/1035` | Venue data. The value `0.48776` is standard and consistent with Molle's "≈0.488" and Cruz–Hajek's "about 0.488", but the full text was not read in this pass (DSpace download blocked for automated clients). |
| Berger et al.; Humblet 1980; Massey 1981; Gallager 1978 | Humblet, Massey: Cruz–Hajek reference list; Gallager 1978: standard citation, not inspected | — | Berger–Mehravari–Towsley–Wolf is not cited in the final text. Gallager 1978 (`0.4871`) has not been inspected. |
| Kingman 1993; Kallenberg 2002 | Standard textbooks (cited for PPP restriction/marking theorems and Borel representation of laws) | — | No theorem numbers cited. |

Novelty searches (earlier referee and author): zbMATH 1986–2026 title searches; web searches for improvements on 0.5683/0.568; the 2018 survey arXiv:1801.00074 still cites 0.568. No published bound below 0.5683 was found, and no count-revealing stopping genie with measure-dependent potentials was found.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Mathematical correctness.** Every step was re-derived while writing.
  - Posterior closure: the eight event identities of Lemma 3, including the `K`-cell identities, which are not written out in the source derivation.
  - Feedback determination.
  - The scan recursion `(P0,P1) -> (q0 P0, q1 P0 + q0 P1)` for `G1`/`G2` and `((1-q)P0, qP0+(1-q)P1)` for `K`.
  - The perspective identity `(1 - q0 e^{-beta t})/(1-q0) = 1 + q1~ beta phi(beta t)` and the `P0 = 0` and `q0 = 0` cases.
  - The algebra `A = g0~ + c q1~`, `B = c - g1~` for both `G1` and `G2`, against the certifier's formulas, including `eta = 1/(1 + d H(d)/p1(r))` and `p2/p1 = 1 - theta`.
  - The fresh step `T1 = c - B_F`.
  - The `K` contraction identity.
  - The corner factorization `A1 - c = u M` used by the certifier, which needs `psi1(0) = 1-c`.

  The drafting pass made three changes.
  1. **Finite-σ-algebra formulation.** Given the common randomness, the transcript σ-algebra is generated by a finite partition into "events of states" (products of count events over disjoint cells). This replaces regular conditional laws by elementary conditioning. It settles the earlier referee's "routine but unwritten" measure-theoretic residue (conditional laws given the genie σ-algebra; measurability of the scan order).
  2. **Delivered points.** These are placed in `E(1)`-cells, so state events are about the original PPP and are unaffected by deliveries.
  3. **Weakest stability notion.** Stability is defined as `Q_T/T -> 0` in probability. Uniform integrability (`0 <= Q_T <= N^a_T`, bounded second moment) gives `E Q_T = o(T)`. This covers stationary-backlog stability (Molle) and finite Cesàro mean delay (Tsybakov–Likhanov) at once.

  The hypothesis `sup psi1 < c` was weakened to `psi1 <= c`, which is exactly `B_F >= 0` and is required by (F) anyway. A claim about multi-exponential shadows was removed from Remark 2 because it was not proved in the text.
- **Certifiers re-run (this pass, macOS arm64, Python 3.14.3).**
  - `certify_ball.py main0551`: PASS in 30 s, identical box counts to the referee run.
  - `deg5_0553`: PASS in 2 s.
  - `neg_psi2`: FAIL at x = 80.
  - `neg_c05505`: FAIL at x ≈ 11.01.
  - `certify_float.py`: PASS in 10.6 s.
  - `consistency_test.py`: OK.
  - `genie_monte_carlo.py`: 0/240 000 mismatches; max drift 0.551000 = c, attained by the trivial known-singleton action.
  - `drift_search.py 7 main 1500`: max 0.550439.
  - `design_lp.py`: beta scan reproduced and coefficients reproduced exactly.
  - `leak_lp.py`: Table IV reproduced.
- **Outward rounding.**
  - Theorem 2 prints `0.2080 <= psi1 <= 0.4548` and `psi2 >= 0.4539`, against the certified `[0.208046, 0.454744]` and `>= 0.453992`. These are rounded outward.
  - The bound `0.551 = 551/1000` is exact.
  - The gap fraction is `(0.5683-0.551)/(0.5683-0.48776) = 0.2148`, printed as `21.5%`.
- **Literature.** Cruz–Hajek and Molle were read in their published versions (scans), and their genies are positioned precisely in Section I and Remark 1. Bibliographic data were checked against zbMATH, MathNet and the Cruz–Hajek reference list. Zhang–Berger is cited at the correct venue, with the Tsybakov–Likhanov caveat. Mikhailov–Tsybakov is dated 1981.
- **Standalone/format.** IEEEtran 12pt onecolumn; no amsthm. The abstract is a single paragraph with no math display or citations (about 240 words). It is followed by IEEEkeywords, `\thanks` metadata, the Alphabet disclaimer and `\markboth` with the short title only. The `check_papers.py` result is recorded below.

## Known Limitations / Fatal Weaknesses (if any)

- No Lean formalization of the reduction (blocking under §1.6 unless waived).
- The method's own limit (about `0.548`) is evidenced only by discretized LPs.
- Achievability side untouched; the gap `[0.48776, 0.551]` remains.

## Concrete Next Steps

1. Lean formalization of Lemmas 1–6 and Theorem 1, possibly with the finite-σ-algebra formulation used in the paper (it avoids regular conditional probabilities), or an editorial ruling.
2. Fresh-context adversarial referee pass on `main.tex` (Round 2).
3. Optional: drafting-agent reading of the Tsybakov–Likhanov full text and of Mosely–Humblet 1985.
4. Coordinator: `stamp_paper_dates.py --check`, `check_papers.py --compile`, register slug, rebuild site.

### Round 2 (2026-12-13): fresh-context referee

Independent adversarial referee in a fresh context. I did not draft the paper. I audited `main.tex` line by line before reading the source attempts.

**Scores.**

| Axis | Score |
|---|---|
| Correctness and rigor | **3/5** |
| Novelty | **4/5** (borderline) |
| Significance | **4/5** |
| Exposition | **4/5** |

- **Disposition:** `major-update`, Full-Paper candidate. Fall back to a Note if a later referee puts Novelty at 3.
- **Correctness ceiling:** the score is capped because Lemmas 1–6, Theorem 1 and Proposition 1 have no Lean backing.
- **Errors in load-bearing results:** none found.
- **Errors in printed constants:** several, all fixed in this round (listed below).

#### Line-by-line audit (load-bearing chain)

- **Lemma 1.**
  - Correct. Uniform integrability follows from `0 <= Q_T <= N^a_T` and `E(N^a_T/T)^2 = λ² + λ/T`.
  - The delay variant had an inconsistent normalisation: `λ D̄/M` against a hypothesis stated as `limsup T^{-1} E Σ D_k`. Fixed to `D̄/M`.
  - "Stationary distribution ⇒ tight" is not automatic for a general backlog process. The sentence now says "if the backlog is tight, e.g. it converges to the stationary law of a positive recurrent chain (Molle's notion)".
- **Lemma 2.** Correct. Every state factor has positive probability. Conditioning independent restrictions on a product event preserves independence.
- **Lemma 3.**
  - All eight event identities check.
  - Every revealed value is a per-piece count event, and inspection order depends only on earlier outcomes.
  - Feedback determination is correct in all branches, including `x = 0`.
  - The invariant "delivered points lie only in `E(1)`-cells" is maintained by every success branch. `Q*` is always a `K`-cell inside `A`.
- **Lemma 4.** Correct in all three regimes, `B >= βC`, `0 < B < βC` and `B = 0`. Monotonicity holds pointwise in `z`.
- **Lemma 5.** I re-derived the identity `s(z+e^{-βz}-1) + e^{-βz}(1-e^{-βs})`. It needs `β <= 1`.
- **Lemma 6 and Appendix A.**
  - Recomputed `q0`, `q1`, `q2` for `G1` and `G2`, including that they sum to 1, and the ratios `θ = q1/(1-q0)`, `1-θ = p2/p1` and `q0/(1-q0) = θ p1(b)/a`.
  - Recomputed `A1`, `B1`, `C1`, `A2`, `B2`, `C2`.
  - Recomputed the perspective difference and `C/c = 1 + q̃1 β φ(βt)`.
  - Checked the `P0 = 0` case, which needs `B >= 0` and is certified, and the `q0 = 0` case.
  - All correct.
- **Theorem 1.**
  - The fresh step `T0`, `T1 = c - B_F` and the claim `P0 T0 + P1 T1 <= W̃` are correct. So are `Ξ_M <= Ξ_0 = c`, boundedness of `Ψ`, and `Ψ >= 0` (this needs `ψ_i >= 0`, which is certified).
  - **Direction of the argument is correct.** A nonnegative potential whose one-slot drift plus reward is at most `c` for every state and every action gives `E J_T <= cT - E Ψ_T <= cT` for every policy. The CRA embeds because `F^{t-1}` is a function of `Γ^{t-1}` and the channel is unchanged.
- **Independent numerical check of Theorem 1, without the shadow function.** I wrote my own exact one-slot drift evaluator (direct scan enumeration; scratch only).
  - 500 random restarts with hill climbing over states of up to 4 `K`/`G1`/`G2` components plus a fresh slice, with measures in `[1e-3, 80]`.
  - The largest drift found was **0.55045 < 0.551**, attained by a full `G1` cell of measure about 0.254. This agrees with the drafter's 0.55044.
  - Without the `1e-3` floor, the maximum is exactly `c`, from trivial full-`K` or vanishing-`G1` actions.
  - An early apparent violation of 0.616 was traced to catastrophic cancellation in my own `p2` at `x ≈ 1e-8`, not to the paper.
- **Proposition 1.** Correct but elementary. The surrounding argument ("a product posterior ⇒ the transcript event is a rectangle ⇒ trichotomy") is sound for count laws with full support. As a numbered result it still needs Lean; consider demoting it to a remark.

#### Certificate audit (Appendix B against `code/certify_ball.py`)

- **Re-runs (python-flint 0.9.0, fresh venv).**
  - `main0551`: PASS in 30 s, with identical box counts (1813 / 22 831 / 12 922 / 443 / 26 616 / 2 177 / 400).
  - `deg5_0553`: PASS in 2 s.
  - `neg_psi2`: FAIL at x = 80.
  - `neg_c05505`: FAIL at x ≈ 11.01.
  - `certify_float.py`: PASS in 10 s.
  - `consistency_test.py`: OK.
- **Negative controls are genuine.**
  - For `neg_c05505`, (F) is violated pointwise at x ≈ 0.111 (+4.0e-4) and x ≈ 10.85 (+7.5e-5).
  - (G1) is violated at (0.026, 6.1) (+8.3e-4) and (G2) at d → 0, r ≈ 0.014 (+9.5e-4).
- **Formulas.** Every formula in the code matches the paper:
  - `A`, `B`, `C` for (F), (G1) and (G2);
  - `η = 1/(1 + dH(d)/p1(r))`;
  - `κ2 = q E (1-Q(r))`;
  - `t = f/((1-f)φ(b))` and `t = fφ(r)/((1-f)g(r))`;
  - the corner identity `A1 - c = u M`, which uses `ψ1(0) = 1-c` (re-derived).
- **Monotonicity.** All monotonicity directions used for endpoint evaluation are correct: `φ`, `θ`, `g` decrease; `p1`, `H`, `1-Q`, `dH(d)` increase; `x e^{-x}` is unimodal.
- **Polynomial and divided-difference enclosures.**
  - de Casteljau sub-interval extraction is correct.
  - The centred-form bound for the divided difference holds because `|∂DD/∂x|, |∂DD/∂y| <= sup|P''|/2` on the hull.
  - The bound `S <= A^hi - C^lo m(B^lo/(βC^lo))` uses only the monotonicity of `S_β`.
- **Coverage of unbounded domains is complete.**
  - (F): `(0, 2^-10] ∪ [2^-10, 80] ∪ [80, ∞)`.
  - (G1): `{u <= 2}` in `(u,f)`, with the corner `u <= 2^-6, f >= 7/8` certified separately. Then `[0,20] × [0,60]` in `(a,b)`, skipping only boxes with `a1 + b1 < 2`; then `b >= 60`, and `a >= 20` for all `b`.
  - (G2): the same decomposition.
  - The grid endpoints of the 400-cell tails are float expressions shared by neighbouring cells, so there are no gaps.
  - `B > 0` is certified wherever it is required (`S_upper` returns None otherwise).
- **ERROR FOUND AND FIXED: outward rounding.**
  - Appendix B stated `0.208046 <= ψ1 <= 0.454744` and `ψ2 >= 0.453992`. The certifier printed these with round-to-nearest.
  - The certified enclosures are `ψ1 ∈ [0.2080459999…, 0.4547443780]` and `ψ2 >= 0.4539918229`.
  - The true values `max ψ1 ≈ 0.45474438 > 0.454744` and `min ψ2 ≈ 0.45399183 < 0.453992` make two of the printed inequalities **false**.
  - Theorem 2's own rounded statement (`0.2080`, `0.4548`, `0.4539`) was correct.
  - `certify_ball.py` now prints exact rational floor/ceil, giving `[0.208045, 0.454745]` and `>= 0.453991`. The text was changed to match. All four `certify_ball.*.out.txt` files were regenerated and are otherwise unchanged.
  - `certify_float.py` still prints round-to-nearest. This is informational only; it is the secondary verifier.
- **ERROR FOUND AND FIXED: Remark 2 (slack).**
  - The remark located the smallest slack at `x → ∞` of (F) (`-5.71e-4`), at G1 `a ≈ 0.028, b ≈ 50` (`-3.1e-4`) and at "small G2 cells sent almost in full" (`-5.2e-4`).
  - Pointwise evaluation gives a smaller slack in each condition:
    - (F): `-1.91e-4` at `x ≈ 0.109`;
    - (G1): `-1.59e-4` at `a ≈ 0.0275, b ≈ 6.1`;
    - (G2): `-1.9e-4` for slivers `d → 0` with `r ≈ 10.5`. Near-full small `G2` cells have slack of order `-5e-3`.
  - The remark was rewritten and labelled as uncertified floating-point evaluation. The new script `code/slack_scan.py` and its output `code/slack_scan.out.txt` reproduce the values.
  - The certificate's true margin is therefore about `1.6e-4`. This is still comfortably above the 160-bit enclosure widths.

#### Primary sources (this round)

| Source | Version read | What was checked |
|---|---|---|
| Cruz–Hajek 1982 | Published IEEE scan, author copy `hajek.ece.illinois.edu/Papers/CruzHajek82.pdf`, all 4 pages read as images | See below |
| Molle 1982 | Published IEEE scan, `cs.ucr.edu/~mart/preprints/molle_ieee_trans_infth82.pdf`, text extracted | See below |
| Zhang–Berger 1985 | zbMATH 0603.94004 review (API) | See below |
| Mikhailov–Tsybakov 1981 | MathNet ppi1383 | See below |
| Tsybakov–Likhanov 1987 | MathNet ppi817 record | See below |

- **Cruz–Hajek 1982.**
  - Theorem: `η < 0.6126`, with efficiency `E[W]/E[τ]` for a Poisson batch.
  - The proof is a drift bound `E[X_k·V | F_{k-1}] < 0.6126` with constant weights `V = (0.3875, 0.5708, 1)`.
  - Table I shows the genie revealing 1, 2, 3 or 4 packet locations. The manuscript's phrase "locations of up to two packets" was wrong and has been rewritten.
  - The paper now credits Cruz–Hajek for the drift/potential architecture.
- **Molle 1982.**
  - The genie "examines the enabled points chronologically and publicly labels the first two busy points". **Molle's genie already scans and stops at two packets.** Section I, Contribution 1 and the remark after Lemma 3 now say so.
  - Bound 0.6731 in the Poisson limit. Stability is defined as the existence of a stationary distribution.
- **Zhang–Berger 1985.** The review states that Zhang–Berger improve Mikhailov–Tsybakov "from 0.5874 to 0.5789". **The manuscript's `0.578` was wrong**, because rounding an upper bound down is not allowed. Changed to `0.5789` in the text and Table I.
- **Mikhailov–Tsybakov 1981.**
  - Authors Mikhailov, Tsybakov; Russian 17(1):90–95; value 0.587.
  - MathNet gives the English pages as 63–67, while zbMATH gives 64–67. The bib keeps 64–67. This is unresolved and non-blocking.
- **Tsybakov–Likhanov 1987.**
  - The abstract says "C ≤ 0,568" and improves Zhang–Berger.
  - The full-text PDF is behind a user-agreement page, which I did not click through. This round therefore did **not** read the full text. The values `0.5683` and the Zhang–Berger-error remark rest on the earlier attempt-level referee's reading.
- **Later work.** Web searches, standard and extended, for improvements below 0.568 found none. Surveys from 2018 onward (arXiv:1801.00074 and others) still give 0.568. The claim "first improvement since 1987" stands, subject to that search depth.

#### Strongest case for rejection

1. **The architecture is classical.** Cruz–Hajek (1982) already bound the genie-aided problem by a one-slot drift inequality with an additive potential. Molle (1982) already used a scan-and-stop-at-two genie. A hostile referee would call this paper "Cruz–Hajek with fitted measure-dependent weights, certified by computer".
   - The improvement is 0.0173, about 21% of the gap.
   - The paper's own LP evidence says the method saturates near 0.548, leaving about 75% of the gap and no insight into the true capacity.
2. **The trust base is wide.** The bound rests on a hand-proved, unformalized reduction plus about 550 lines of Python, with a true slack of only about `1.6e-4`. This round found two false printed inequalities and a mis-described slack, all non-load-bearing, which shows that the numerical prose was not checked as carefully as the proofs.
3. **Counter-argument.**
   - The new ingredients are real and reusable. Count-only revelation with the `G1` type keeps product posteriors. Measure-dependent weights, and the perspective shadow that collapses arbitrary within-slot mixing to three one-dimensional inequalities, are what Cruz–Hajek's constant weights could not do.
   - The benchmark had stood for 39 years.
   - Neither objection is fatal for a Full Paper. Novelty is honestly 3.5–4.

#### Fixes applied this round

- **`main.tex`:**
  - Lemma 1 prose and normalisation.
  - Zhang–Berger value 0.5789 (in the text and Table I).
  - Molle and Cruz–Hajek genie descriptions, and credit for the stop-at-two scan and the drift architecture (Section I, Barrier, Contribution 1, the remark after Lemma 3, the comment after Theorem 1).
  - Remark 2 slack.
  - Appendix B outward-rounded `ψ` bounds.
  - Reproducibility sentence.
- **`code/certify_ball.py`:** outward-rounded printing; outputs regenerated.
- **New files:** `code/slack_scan.py` and `code/slack_scan.out.txt`.
- **`README.md`:** file list and reproduction line.
- **Build checks:**
  - `check_papers.py --compile`: 0 errors, no warnings for this slug.
  - `stamp_paper_dates.py --check`: exit 0.
  - The PDF is now 22 pages.

#### Remaining blockers

1. Lean formalization of Lemmas 1–6, Theorem 1 and Proposition 1, or demotion of Proposition 1.
2. An in-cycle reading of the full Tsybakov–Likhanov 1987 text, including a method comparison.
3. Non-blocking: the Mosely–Humblet and Gallager values; the Mikhailov–Tsybakov page range.

Sources consulted on the web:
- [MathNet ppi817](https://www.mathnet.ru/eng/ppi817)
- [MathNet ppi1383](https://mathnet.ru/eng/ppi1383)
- [Cruz–Hajek scan](https://hajek.ece.illinois.edu/Papers/CruzHajek82.pdf)
- [Molle scan](https://www.cs.ucr.edu/~mart/preprints/molle_ieee_trans_infth82.pdf)
- [arXiv:1801.00074](https://arxiv.org/pdf/1801.00074)
- zbMATH API records 0484.94004 and 0603.94004
