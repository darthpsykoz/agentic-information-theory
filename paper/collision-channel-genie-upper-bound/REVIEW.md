---
paper: collision-channel-genie-upper-bound
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: network-info-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Full-Paper candidate held at major-update after drafting Pass 0/1: first improvement since 1987 of the Tsybakov-Likhanov converse for the Poisson random-access channel with ternary feedback (0.5683 -> 0.551, 21.5% of the gap), via a count-revealing stopping genie, a measure-dependent additive potential with a perspective shadow function, and a certificate verified by rigorous Arb ball arithmetic (plus an independent float-interval certifier). Every proof step was re-derived during drafting and both certifiers were re-run; the analytic reduction (Lemmas 1-6, Theorem 1, Proposition 1) has no Lean backing (verdict NONE), so Correctness cannot be 5/5 yet."
next_steps: "(1) Lean 4 formalization of the reduction (Lemmas 1-6, Theorem 1; Proposition 1 is trivial) in a PaperProofs module, or an explicit editorial ruling on Lean coverage for this computer-assisted converse (blocking). (2) Fresh-context adversarial referee pass on the manuscript text (Round 2), in particular Lemma 3 (closure), the proof of Theorem 1, and the certificate appendix vs. certify_ball.py. (3) Optional source checks: full text of Tsybakov-Likhanov 1987 read by the drafting agent itself (MathNet full text is behind a user-agreement page; read in full by the earlier referee), Mosely-Humblet 1985 and Gallager 1978 for the exact achievability values, Zhang-Berger 1985 text. (4) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug in build.py, rebuild site."
tags: [random-access, collision-channel, ternary-feedback, collision-resolution, maximum-stable-throughput, genie-aided-converse, potential-function, certified-computation, ball-arithmetic]
---

# Peer Review & Editorial Ledger: `collision-channel-genie-upper-bound`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1 only.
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

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (stability ⇒ throughput; Cesàro delay variant) | — (paper proof) | `NONE` |
| Lemma 2 (product structure of state events under PPP) | — (paper proof; standard PPP independence) | `NONE` |
| Lemma 3 (feedback determination, posterior closure, finite transcript σ-algebra) | — (paper proof) | `NONE` |
| Theorem 1 (reduction: (F),(G1),(G2) ⇒ `E[J_T] <= cT`, `C_RA <= c`) | — (paper proof) | `NONE` |
| Lemma 4 (closed form and monotonicity of `S_beta`) | — (paper proof) | `NONE` |
| Lemma 5 (`K`-cell contraction of the perspective, `beta <= 1`) | — (paper proof) | `NONE` |
| Lemma 6 (one scan step through a `G1`/`G2` piece) | — (paper proof; algebra in Appendix A) | `NONE` |
| Theorem 2 (certificate `c = 551/1000` satisfies (P),(F),(G1),(G2)) | `code/certify_ball.py main0551` (Arb ball arithmetic, primary); `code/certify_float.py` (independent float intervals) | `NUMERIC` |
| Corollary 1 (`C_RA <= 0.551`) | Theorem 1 (`NONE`) + Theorem 2 (`NUMERIC`) | `NONE` (reduction) / `NUMERIC` (certificate) |
| Remark 4 (degree-5 certificate gives `0.553`) | `code/certify_ball.py deg5_0553` | `NUMERIC` (stated as a remark) |
| Proposition 1 (product-cell trichotomy) | — (three-line paper proof) | `NONE` |
| Remark 5, Table IV, Section VI drift/MC statements | `design_lp.py`, `leak_lp.py`, `drift_search.py`, `genie_monte_carlo.py` | heuristic (labelled "numerical evidence; not a proof") |

The formal-verification statement in `main.tex` (Appendix B.3 and the Acknowledgment) says exactly this: the inequalities are certified by ball arithmetic and an independent interval computation, and the analytic reduction is proved in the text and not formalized.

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
