---
paper: sphere-packing-reverse-comparison
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Passed independent fresh-context Pass 2 adversarial referee audit with all analytical proofs, boundary cases, outward-rounded tables, and primary-source citations verified after fixing a Theorem 3(b) Subcase-1 domain bug, a Section II-A cubic-refinement slip, a Lemma 2 endpoint mismatch, Section VI numerical prose slips, and a BibTeX arXiv class; recommended as Note Preprint and held at major-update strictly pending Lean 4 formalization (§1.6)."
next_steps: "Formalize Propositions 1--2, Lemmas 1--2, and Theorems 1--4 in Lean 4 with kernel replay (lake build, leanchecker) and standard-axiom verification (§1.6), then re-run stamp_paper_dates.py and check_papers.py --compile before promotion to t-it-ready (paper_type: note)."
tags: [sphere-packing, spherical-codes, kabatiansky-levenshtein, minkowski-hlawka, torus-eviction]
---

# Peer Review & Editorial Ledger: `sphere-packing-reverse-comparison`

## Editorial Verdict

- **Status:** `In review/revision` (`editorial_status: major-update`)
- **Preprint category (updated in Pass 2):** **`Note Preprint`** (borderline between strong Note Preprint and lower-boundary Full-Paper Preprint). *Rationale by contribution depth (independent of page count):* The manuscript builds a clean, self-contained geometric bridge (dual-regime latitude-band projection + flat-torus eviction + exact cap/lune outer-volume analysis) with four genuine theorems—finite-$n$ sharpening (Theorem 1), all-rate small-angle equivalence (Theorem 2), exact single-sphere lune optimality of $F(d, s)$ (Theorem 3 & Proposition 2), and unified two-end quantitative transfer (Theorem 4). However, because the central open problem ($c_- = c_+$ and improving $-1 \le c_- \le c_+ \le c_{\mathrm{KL}}$) remains completely untouched and the fixed-angle Minkowski criterion falls short of the 1953 Chabauty--Shannon--Wyner bound throughout $(0, \pi/2)$ (and is vacuous for $\theta \ge 51.0746^\circ$), **Significance** sits honestly at `3.5/5`—comfortably exceeding every *Note Preprint* bar (`>= 3/5`) while sitting right on the threshold for a *Full-Paper Preprint* (`>= 4/5`). Classifying as a **Note Preprint** (*IEEE T-IT* Correspondence) is the most rigorous, defensible editorial judgment unless a future revision overcomes the multi-ball overlap barrier to beat $F(d, s)$ or delivers an unconditional exponent advance.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2 Independent Fresh-Context Adversarial Audit):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs, edge cases, exact lune asymptotics, outward-rounded Tables II--III, and primary-source citations independently re-verified after fixing the Pass-2 catches below; strictly capped below `5/5` until Lean 4 formalization per §1.6 is completed)
  - **Originality & Technical Novelty:** `4/5` (first dimension- and angle-uniform reverse comparison eliminating both $1/s$ blowup as $s_n \downarrow 0$ and $(\log n)/n$ loss at fixed $s$; exact single-sphere lune optimality of $F(d, s)$ with the sharp $\liminf(2d_n)^n > 1$ boundary condition and $(1 + 2at)^{-1}$ lune-to-cap ratio; exact completing-the-square two-end transfer $s_{\mathrm{crit}}(d_0)$)
  - **Significance & Scope:** `3.5/5` (clean structural equivalence reducing existence of $c_+ = c_-$ to convergence of $B_n(s_n)$ along a single shrinking sequence, exact negative barrier pinpointing multi-ball overlaps beyond $F(d, s)$, unconditional vacuity of the fixed-angle Minkowski criterion on $[51.0746^\circ, 90^\circ)$, and automatic transfer of any future Euclidean upper bound $d_0 < d_{\mathrm{KL}}$ to beat Kabatiansky--Levenshtein on small-angle spherical codes; tempered by zero unconditional improvement to $-1 \le c_- \le c_+ \le c_{\mathrm{KL}}$ and periodic-only scope)
  - **Clarity, Conciseness & Exposition:** `4.5/5` (crisp *IEEE T-IT* architecture, informative Tables I--III, short self-contained proofs of Wallis-product Lemma 1 and cap-slicing Lemma 2, routine details in Appendices A--B, zero repository leakage)
- **Standalone compliance:** Zero codebase/catalog leakage verified via `scripts/check_papers.py` and independent regex audit.
- **Build check:** `tectonic -X compile main.tex` and `check_paper(..., do_compile=True)` — 0 errors, 0 warnings, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE Transactions on Information Theory* Associate Editor could press four serious objections:

1. **No unconditional advance on the density exponent or spherical-code rate:** Neither $c_+ = c_-$ nor any improvement on $-1 \le c_- \le c_+ \le c_{\mathrm{KL}}$ is obtained. At the Minkowski end ($d = 1/2$), Theorem 2(c)'s threshold $\tau(\theta)$ lies strictly above the 1953 Chabauty--Shannon--Wyner lower bound by $\frac{1}{2}\log_2((1 + 4s^2)(1 - s^2)) > 0$ on all of $(0, \pi/2)$ and is proved unconditionally unattainable for $\theta \ge 51.0746^\circ$ (Theorem 4(a)), while Theorem 3 shows that no single-sphere eviction-cap refinement can close this gap.
2. **All transfer consequences are conditional or negative:** Theorem 4(a) is a vacuity/impossibility result for the paper's own criterion; Theorem 4(b) requires an external Euclidean upper bound strictly below $d_{\mathrm{KL}}$ (none is currently unconditionally proved); and Theorem 2(b) reduces one open convergence question ($c_- = c_+$) to another ($\lim B_n(s_n)$ exists for some $s_n \downarrow 0$).
3. **Elementary techniques & Note-level scope:** Each ingredient (random orthogonal projection with periodic latitude bands, flat-torus eviction, spherical-cap volume bounds, cylindrical-shell lower bound, cap-slicing monotonicity) is completely elementary. An editor could argue this belongs as a crisp *Correspondence / Note* rather than a *Full Paper*.
4. **Pending Lean 4 formalization (§1.6) and periodic-only scope:** None of the numbered results are yet kernel-verified in Lean 4, and torus eviction bounds $B_n(s)$ in terms of $\Delta_n^{\mathrm{per}} = \Delta_n$ rather than $\Delta_n^{\mathrm{lat}}$.

**Why these objections warrant `Note Preprint` (held at `major-update` pending Lean 4) rather than `archive-or-delete`:**
- Objections (1)--(2) are countered by genuine structural value: establishing the first dimension- and angle-uniform reverse bridge between the two flagship Euclidean/spherical packing problems (eliminating the $1/s$ blowup along arbitrary shrinking $s_n \downarrow 0$), proving that $F(d, s)$ is the exact asymptotic optimum of the entire single-sphere eviction-cap class (pinpointing multi-ball overlaps as the next barrier), and deriving sharp closed-form two-end transfer windows give a complete, self-contained theory of the bridge—well above the bar for an *IEEE T-IT* Correspondence / Note Preprint.
- Objection (3) is explicitly accepted in Pass 2 by reclassifying `target_venue` from `Full-Paper Preprint` to `Note Preprint`.
- Objection (4) is strictly respected: `editorial_status` remains `major-update` until every numbered result is Lean-4 kernel-verified per §1.6, and Remark 4 states the periodic-vs.-lattice obstruction transparently.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 ($\Delta_n^{\mathrm{per}} = \Delta_n$) | Pending (Lean phase deferred) | `NONE` |
| Lemma 1 (Wallis/Wendel/Gautschi $Z_n$ and cap-volume chain) | Pending (Lean phase deferred); numerical check in `attempts/sphere-packing-density-exponent/code/verify_audit_and_extensions.py` | `NONE` |
| Theorem 1 (Forward Lift & Sharpened Finite-$n$ Reverse Comparison) | Pending (Lean phase deferred); finite-$n$ Table II independently re-verified via continuous optimization + strict upward rounding | `NONE` |
| Theorem 2 (Asymptotic Reverse Comparison, Uniform Small-Angle Equivalence, Fixed-Angle Criteria) | Pending (Lean phase deferred) | `NONE` |
| Theorem 3 (Asymptotic Invariance & Single-Sphere Eviction-Cap Optimality of $F(d, s)$) | Pending (Lean phase deferred); lune/cap ordering checked in `attempts/sphere-packing-density-exponent/code/verify_audit_and_extensions.py` | `NONE` |
| Lemma 2 (Cap-Slicing Monotonicity of $B_\pm(s)$) | Pending (Lean phase deferred) | `NONE` |
| Theorem 4 (Two-End Quantitative Transfer: Vacuity Window & Reverse Transfer) | Pending (Lean phase deferred); crossover constants & Table III independently re-verified to 12 digits + strict downward rounding | `NONE` |
| Proposition 2 (Appendix B Exact Lune Integral & Polynomial Asymptotics) | Pending (Lean phase deferred); asymptotic ratio $(1+2at)^{-1}$ independently verified numerically at $n \in \{20, 50, 100, 200\}$ | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Minkowski (1905) | Published *J. Reine Angew. Math.* vol. 129, pp. 220--274 | Verified via EuDML (doc 149212) / web search | Lattice packing lower bound baseline |
| Hlawka (1943) | Published *Math. Z.* vol. 49, pp. 285--312 | Verified via EuDML / web search | $\Delta_n^{\mathrm{lat}} \ge 2\zeta(n) 2^{-n}$ |
| Rogers (1947) | Published *Ann. of Math.* vol. 48, pp. 994--1002 | Verified via Numdam / web search | $\Omega(n) 2^{-n}$ lattice lower bound |
| Wendel (1948) | Published *Amer. Math. Monthly* vol. 55, no. 9, pp. 563--564 (Nov. 1948, DOI 10.2307/2304460) | Verified via Semantic Scholar / web search | $\Gamma(x + 1/2)/\Gamma(x) \le \sqrt{x}$ |
| Chabauty (1953) | Published *C. R. Acad. Sci. Paris* vol. 236, pp. 1462--1464 | Verified via web search | Spherical-code rate lower bound $-\log_2\sin\theta$ |
| Shannon (1959) | Published *Bell Syst. Tech. J.* vol. 38, no. 3, pp. 611--656, May 1959 | Verified via web search | AWGN spherical-code rate $-\log_2\sin\theta$ |
| Gautschi (1959) | Published *J. Math. Phys.* vol. 38, pp. 77--81 | Verified via Semantic Scholar / web search | Upper Gamma-ratio bound yielding $Z_n < \sqrt{2\pi/(n-1)}$ |
| Wyner (1965) | Published *Bell Syst. Tech. J.* vol. 44, no. 6, pp. 1061--1122, Jul. 1965 | Verified via web search | Spherical cap covering lower bound |
| Kabatiansky & Levenshtein (1978) | Published *Probl. Peredachi Inf.* vol. 14, no. 1, pp. 3--25 (English transl. *Probl. Inf. Transm.* vol. 14, no. 1, pp. 1--17) | Verified via MathNet / web search | First bound $R_{\mathrm{KL}}(\theta)$, optimal angle $\theta^* \approx 62.9974^\circ$, packing exponent $c_{\mathrm{KL}} \approx -0.599056$, second bound $R_{\mathrm{KL2}}(\theta)$ |
| Ball (1992) | Published *Int. Math. Res. Not.* vol. 1992, no. 10, pp. 217--221 | Verified via OUP / web search | Linear-in-$n$ lattice packing lower bound |
| Conway & Sloane (1999) | Published 3rd ed., Springer-Verlag, New York | Verified via publisher / web search | Sphere packing densities, coding gain, kissing numbers |
| Cohn & Elkies (2003) | Published *Ann. of Math.* vol. 157, no. 2, pp. 689--714 (`arXiv:math/0110009`) | Verified via Princeton / arXiv | Fourier-analytic linear programming upper bound framework |
| Hales (2005) | Published *Ann. of Math.* vol. 162, no. 3, pp. 1065--1185 | Verified via Princeton / web search | Optimal $n=3$ packing density |
| Venkatesh (2013) | Published *Int. Math. Res. Not.* vol. 2013, no. 7, pp. 1628--1642 | Verified via OUP / web search | $\Omega(n \log\log n) 2^{-n}$ along sparse dimensions |
| Cohn & Zhao (2014) | Published *Duke Math. J.* vol. 163, no. 10, pp. 1965--2002 (`arXiv:1212.5966`) | `https://arxiv.org/abs/1212.5966` | Sec. 2 forward lift $\Delta_n \le \sin^n(\theta/2) M(n+1, \theta)$ and Prop. 2.1 ($\Delta_n \le \sin^n(\theta/2) M(n, \theta)$ for $\pi/3 \le \theta \le \pi$) |
| Viazovska (2017) | Published *Ann. of Math.* vol. 185, no. 3, pp. 991--1015 | Verified via arXiv / web search | Exact $E_8$ optimality |
| Cohn, Kumar, Miller, Radchenko & Viazovska (2017) | Published *Ann. of Math.* vol. 185, no. 3, pp. 1017--1033 | Verified via Princeton / web search | Exact Leech lattice optimality |
| Jenssen, Joos & Perkins (2018) | Published *Adv. Math.* vol. 335, pp. 307--321 | Verified via web search | Linear pre-exponential improvement for spherical codes |
| Manin & Marcolli (2019) | Published *Izv. Math.* vol. 83, no. 3, pp. 540--564 | Verified via MathNet / web search | Fixed-dimension small-angle recovery of $\Delta_n$ (Sec. 3.1.3) |
| Campos, Jenssen, Michelen & Sahasrabudhe (2023) | Preprint `arXiv:2312.10026 [math.MG]` (Dec. 2023) | `https://arxiv.org/abs/2312.10026` | General packing lower bound $(1 - o(1))\frac{n\log n}{2^{n+1}}$ |
| Klartag (2026) | Published *Invent. Math.* vol. 244, no. 3, pp. 1251--1279, June 2026 (`arXiv:2504.05042`) | Verified via Springer / arXiv | Lattice packing lower bound $\Delta_n^{\mathrm{lat}} \ge c n^2 2^{-n}$ |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass 1 Drafting & Self-Audit)
- **Mathematical correctness:** Proved all theorems, lemmas, and propositions from scratch, extending Theorems 1--2 to all $s \in (0, 1)$, proving Lemma 1 via the 3-line Wallis product $Z_n Z_{n+1} = 2\pi/n$, identifying the necessary hypothesis $\liminf(2d_n)^n > 1$ in Theorem 3, proving Proposition 2 via dominated convergence, and establishing Lemma 2 and Theorem 4.
- **Standalone & formatting:** Zero repository leakage, 228-word single-paragraph abstract, clean `IEEEtran` compilation with 0 errors and 0 overfull hboxes.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
Conducted a full line-by-line mathematical, numerical, primary-source, and editorial audit of every numbered result (Propositions 1--2, Lemmas 1--2, Theorems 1--4, Remarks 1--5, Appendices A--B), Tables I--III, `references.bib`, and `README.md`.

- **Genuine mathematical & technical catches fixed in `main.tex` and `references.bib`:**
  1. **Domain bug in Theorem 3(b), Subcase 1 (fixed):** When $0 < R_0 < \sqrt{1 + 4a^2}$ with $a < 1/8$ and small $R_0$ (e.g., $a = 0.1, R_0 = 0.1 \implies t_0 = -2.575$), $|t_0|/2 > 1$ fell outside the $[0, 1)$ domain of $\kappa_n$ and made $1 - t_0^2/4 < 0$ inside $(1 - t_0^2/4)^{n/2}$. Fixed by introducing $\eta := \min(1/2, |t_0|/2) \in (0, 1/2]$ alongside $\delta := \min(1/2, |t_0|/(2a)) \in (0, 1/2]$ so $\kappa_n(\eta) \le \frac{1}{2}(1 - \eta^2)^{n/2}$ is unconditionally valid on $(0, 1/2]$.
  2. **False parenthetical claim on periodic packings in Section II-A (fixed):** Removed the false claim that an arbitrary periodic packing is "$L\Z^n$-periodic for some $L > 0$ after a cubic refinement" (false for incommensurate lattices such as $A_2$, where $\sqrt{3} \notin \mathbb{Q}$ prevents any $L\Z^2 \subset A_2$); replaced with `(for example, an $L\Z^n$-periodic packing with $\Lambda = L\Z^n$)`.
  3. **Domain consistency in Lemma 2 (fixed):** Restricted Lemma 2 from $0 < s < s' \le 1$ to $0 < s < s' < 1$ (and $(0, 1)$) so it matches Section II's domain $\theta \in (0, \pi)$, $s \in (0, 1)$ identically (only $s' = s^* < 1/\sqrt{2}$ is used).
  4. **Proof-step rigor & scope clarifications (fixed):**
     - Extended the preamble of the cylindrical-shell bound~\eqref{eq:shell-lb} in Theorem 3 explicitly to $t \in [0, 1)$ so its invocation at $t_0 \in [0, t^*)$ (including $t_0 = 0$) in Subcase 2 is directly justified;
     - Separated the justifications of positivity ($1 - y^2 - \delta > 0$ since $1 - y^2 > 1 - t_2^2 \ge 2\delta$) and the shell-radius inequality ($1 - y^2 - \delta = (1 - y^2)(1 - \delta) - \delta y^2 \le (1 - y^2)(1 - \delta)$) in Theorem 3(a);
     - Clarified "all feasible absorption fractions $\alpha \in (0, 1)$" in Theorem 3(b) (covering $1 < (2d_n)^n < 2$);
     - Added explicit positivity note $1 - \frac{2t\tau}{n(1 - t^2)} \ge \frac{1 - t}{1 + t} > 0$ in the dominated-convergence proof of Proposition 2 (Appendix B);
     - Defined $\theta_n := 2\arcsin s_n$ explicitly in Theorem 2(b) and added Proposition 2 (`prop:lune-asymp`) to the list of pending Lean 4 results in Remark 5.
  5. **Numerical prose & table caption accuracy in Section VI (fixed):**
     - Corrected "to five decimal places by $n = 100$" to "to within $2 \times 10^{-5}$ at $n = 100$" (since `0.77555` vs `0.77553` in Table II differs by $1.40 \times 10^{-5}$);
     - Corrected "by over $40\%$ at $n = 8$" to "by roughly $40$--$45\%$ at $n = 8$" (since $n = 8, s = 0.25$ is $39.69\%$ and $n = 8, s = 0.50$ is $44.93\%$);
     - Clarified in Table II's caption that all finite-dimension upper bounds are strictly rounded upward while $D_n$ and $F(D_n, s)$ are rounded to nearest, and noted that both $s_{\mathrm{crit}}(d_0)$ and $\theta_{\mathrm{crit}}(d_0)$ are strictly rounded downward in Table III.
  6. **Primary-source BibTeX fix (`references.bib`):** Corrected `CamposJenssenMichelenSahasrabudhe2023` primary arXiv class from `[math.CO]` to `[math.MG]` (`math.CO` and `math.PR` are cross-lists); re-verified Cohn--Zhao Prop. 2.1, Klartag (2026) *Invent. Math.* 244(3):1251--1279, Manin--Marcolli (2019), Jenssen--Joos--Perkins (2018), Wendel (1948), Gautschi (1959), Wyner (1965), Venkatesh (2013), Minkowski (1905), Hlawka (1943), Kabatiansky--Levenshtein (1978), and Cohn--Elkies (2003). Zero uncited `.bib` entries.
- **Independent numerical re-verification:** Re-ran `attempts/sphere-packing-density-exponent/code/verify_audit_and_extensions.py` plus an independent continuous-optimization script verifying every digit and outward-rounding direction in Tables II and III (including 12-digit check on $n=100, s=10^{-4}$: $0.7076899658 < 0.70769$), all Theorem 4(a) split inequalities, the Remark 3 lens geometry at $d_n = 1/2$, and Proposition 2's $\lambda_n/\kappa_n \to (1 + 2at)^{-1}$ ratio at $n \in \{20, 50, 100, 200\}$.
- **Editorial reclassification:** Updated `target_venue` to `"Note Preprint"` based on candid contribution-depth evaluation (`Significance: 3.5/5`); retained `editorial_status: major-update` strictly pending Lean 4 formalization (§1.6).

## Known Limitations / Fatal Weaknesses (if any)

- **Lean 4 formalization pending (§1.6):** None of the numbered theorems, lemmas, or propositions are formally verified in Lean 4 yet; this is the sole remaining blocker to `t-it-ready` (`paper_type: note`).
- **Fixed-angle gap & periodic scope:** Theorem 3 proves no single-sphere eviction-cap argument can beat $F(d, s)$ or close the $\frac{3s^2}{2\ln 2}$ gap to Chabauty--Shannon--Wyner, and torus eviction yields $\Delta_n^{\mathrm{per}} = \Delta_n$ rather than $\Delta_n^{\mathrm{lat}}$.

## Concrete Next Steps

1. Formalize Propositions 1--2, Lemmas 1--2, and Theorems 1--4 in Lean 4 under `lean/InfoTheory/PaperProofs/` with full `lake build`, `leanchecker`, and standard-axiom verification per §1.6.
2. Update Remark 5, `\thanks`, `\section*{Acknowledgment}`, and the Paper-to-Lean map in `REVIEW.md` once Lean 4 proofs pass kernel replay.
3. Re-run `python3 scripts/stamp_paper_dates.py --compile` and `python3 scripts/check_papers.py --compile sphere-packing-reverse-comparison`, register the slug in `PAPER_PROBLEMS` in `build.py`, and promote to `t-it-ready` (`paper_type: note`).
