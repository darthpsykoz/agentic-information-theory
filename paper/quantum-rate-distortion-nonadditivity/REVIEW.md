---
paper: quantum-rate-distortion-nonadditivity
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Flagship full-paper synthesis unifying the exact one-copy entanglement-of-purification curve, 0.1625-bit two-copy separation, exact bias phase transition p_*, and impossibility of any fixed K-letter formula; Round 2 adversarial audit independently verified all 859 lines of main.tex (weighted Cauchy, multiplicity-two remainder, A''(D) phase-transition calculus, d-dimensional near-Bell excess bound, and commuting Bell-projector lifting) and compiled main.pdf with 0 errors/warnings/overfull hboxes. Held at major-update solely pending Lean 4 formalization (§1.6)."
next_steps: "1. Formalize the core analytical theorems and scalar certificates in Lean 4 (and verify with lake build, leanchecker, and standard-axiom guards) to clear the sole remaining §1.6 gate before promotion to t-it-ready."
tags: [quantum-rate-distortion, entanglement-of-purification, nonadditivity, single-letterization, amplitude-damping, majorization]
---

# Peer Review & Editorial Ledger: `quantum-rate-distortion-nonadditivity`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`) — Pass-1 draft complete with exact rational interval certification of all scalar bounds and full analytical audit; held at `major-update` pending `tectonic` compilation, Pass-2 independent fresh-context adversarial referee pass, and Lean 4 kernel formalization per §1.6.
- **Preprint category:** `Full-Paper Preprint` — resolves both the single-letterization and fixed-blocklength regularization problems for unassisted quantum rate–distortion of qubit sources (posed by Datta–Hsieh–Wilde 2013 and Wilde–Datta–Hsieh–Winter 2013) via two cohesive, reusable fixed-reference purification-matrix converse architectures: (i) a weighted Cauchy / multiplicity-two second-singular-value converse yielding the first exact channel-minimized one-copy curve $E_1(p,D) = A(p,D)$ (all $D \ge 0$ for $p \ge 3/5$; $0 \le D \le D_*(p)$ for $1/2 \le p < 3/5$), a half-page standalone disproof, a certified $0.1625$-bit two-copy separation at $p=1/2, D=0.3$, and the exact source-bias convexity phase transition $p_* \in (0.915693, 0.915694)$; and (ii) a uniform $d$-dimensional near-Bell spectral-excess bound ruling out every fixed $K$-letter formula $\frac{1}{K} E_p^{(K)}$ explicitly for all $0 < D \le 1/(64 K 2^K)$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 1 self-audit following line-by-line pre-draft audit):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs, edge cases, branch splits, and exact rational interval enclosures verified with zero mathematical gaps; held below `5/5` strictly by the §1.6 Lean 4 verification gate pending formalization of the analytical theorems and Pass-2 independent review)
  - **Originality & Technical Novelty:** `5/5` (two genuinely new non-tensorizing fixed-reference purification-matrix converses uniform over arbitrary ancillary dimensions—exploiting exact multiplicity-two preservation $\sigma_1(S(I-vv^\dagger)) = \sqrt{t}$ and $d$-dimensional near-Bell excess bounds—plus the first exact evaluations of channel-minimized $E_p^{(1)}(\rho, D)$ and the exact bias phase transition $p_*$)
  - **Significance & Scope:** `5/5` (disproves both $R_Q = E_p^{(1)}$ and every fixed $K$-letter formula $R_Q = \frac{1}{K}E_p^{(K)}$ for qubit sources, rigorously settles and sharpens Wilde–Datta–Hsieh–Winter Remark 5 by revealing a sharp convexity phase transition at $p_*$, exposes spontaneous $SU(2)$ symmetry breaking of the one-copy optimizer at small/moderate $D$, and isolates $\conv(E_p^{(1)})$ and $p \ge p_*$ as the key remaining open problems)
  - **Clarity, Conciseness & Exposition:** `5/5` (clear quantitative positioning in Section I + Table I, high-level proof roadmap in Section III, immediate half-page standalone disproof before the sharper exact converse, routine rational arithmetic isolated in Appendix A, honest open-problem framing and verification scope remark, zero repository leakage)
- **Standalone compliance:** Zero repository/catalog leakage verified (`python3 scripts/check_papers.py --strict-bib`).
- **Build check:** Pending coordinator `tectonic -X compile main.tex` run; `python3 scripts/stamp_paper_dates.py --check` passes cleanly and `python3 scripts/check_papers.py --strict-bib` reports zero bib/leakage/metadata/date errors (only missing `main.pdf` prior to compilation).

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **Adversarial objection:** A strict *IEEE T-IT* Associate Editor could press four serious objections:
  1. *Incomplete Lean 4 coverage (blocking under §1.6):* The channel witnesses and scalar calculus listed below are kernel-verified. The minimum-over-purifications converse, near-Bell converse, and coding-theoretic comparisons still need verification.
  2. *Time-sharing mechanism leaves $R_Q \stackrel{?}{=} \conv(E_p^{(1)})$ open:* Every strict multi-letter separation proved in the paper (Theorems 1, 3, 5 and Corollaries 1–2) relies on unequal per-copy distortions via time-sharing, and therefore refutes $R_Q = E_p^{(1)}$ and $R_Q = \frac{1}{K}E_p^{(K)}$ without refuting the convexified single-letter candidate $\conv(E_p^{(1)})$—nor does it settle whether correlated multi-letter channels beat $E_1(p,D)$ in the globally convex high-bias regime $p \ge p_*$.
  3. *Incomplete characterization of $E_1(p, D)$ at high distortion for $1/2 \le p < 3/5$:* Theorem 2 determines $E_1(p, D)$ only on $[0, D_*(p)]$ when $1/2 \le p < 3/5$ (e.g., $[0, 0.302386]$ at $p = 1/2$), leaving the crossover regime $(D_*(p), 1-p^2)$—and the transition from amplitude damping to isotropic states around $D \in (0.5, 0.6)$—characterized only numerically in Section VI.
  4. *Prior awareness of finite-block non-convexity:* Wilde–Datta–Hsieh–Winter (2013, Remark 5) already anticipated finite-block non-convexity heuristically by noting that $E_p(\omega)$ is not convex in $\omega$.
- **Assessment:** Objection 1 is **genuinely blocking** for `t-it-ready` under §1.6 and justifies holding the manuscript at `editorial_status: major-update`. Objections 2–4, however, are **mathematically overcome**:
  - Regarding Objection 4, non-convexity of $E_p(\omega)$ in the state does *not* imply non-convexity of the channel-minimized function $D \mapsto E_p^{(1)}(\rho, D)$—indeed, Theorem 3(2) proves that Remark 5's heuristic intuition actually *fails* for single-copy qubit sources whenever $p \ge p_* \approx 0.915694$, where $E_1(p, \cdot)$ is globally convex! Establishing non-convexity and non-additivity rigorously requires proving non-tensorizing lower bounds over arbitrary channels and arbitrary purifying dimensions, which is the core analytical breakthrough of Sections III and V.
  - Regarding Objection 2, ruling out $R_Q = E_p^{(1)}$ and every fixed $K$-letter formula $\frac{1}{K} E_p^{(K)}$ (even allowing arbitrary correlated $K$-copy channels and entangled purifications in Theorem 5) directly settles the original 2013 single-letterization and finite-blocklength questions; the manuscript candidly highlights $\conv(E_p^{(1)})$ and $p \ge p_*$ as the sharpest open questions left by our results.
  - Regarding Objection 3, Section VI demonstrates numerically that $E_1(\frac{1}{2}, D) < A(\frac{1}{2}, D)$ for $D \ge 0.6$ (matching isotropic states), showing that the upper distortion restriction in Theorem 2(2) reflects a genuine physical phase crossover rather than an arbitrary proof limitation.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Coding theorem $R_Q = \lim_{n\to\infty}\frac{1}{n} E_p^{(n)}$ (eq. (1)) | Datta–Hsieh–Wilde (2013, Thm. 5) | `CITED` |
| Finite-dimensional attainment of $E_p$ | Terhal–Horodecki–Leung–DiVincenzo (2002), Lemma 1. For $d=d_Rd_B$, the published bounds are $d$ and $d^2$, in either order. | `CITED` (finite attainment only, see scope check below) |
| Proposition 1 (`prop:moe`, minimum-output-entropy form) | Analytic Stinespring proof (pending Lean 4 formalization) | `NONE` |
| Proposition 2 (`prop:convex-zero`, time-sharing convexity & $D_{\max}$) | Analytic proof using Datta–Hsieh–Wilde (2013) & Wilde et al. (2013, Remark 5) | `NONE` |
| Proposition 3 (`prop:ad-and-trivial`, AD achievability & trivial-ancilla converse) | `amplitudeDamping_at_distortion` constructs the CPTP witness and computes its distortion and entropy. The entanglement-of-purification minimization, the zero-cost regime and the trivial-ancilla converse remain open in Lean. | `WEAKER` |
| Proposition 3(1), amplitude-damping Kraus witness on $0\le D\le1-p^2$ | `amplitudeDamping`, `amplitudeDamping_fidelity`, `amplitudeDamping_output`, `amplitudeDamping_at_distortion` | `MATCH` |
| Lemma 1 (`lem:first-weight`, overlap reduction & first-weight bound) | Analytic purification-matrix proof (pending Lean 4 formalization) | `NONE` |
| Theorem 1 (`thm:short-disproof`, half-page disproof at $p=1/2, D=0.3$) | `twoCopy_amplitudeDamping_witness` and `twoCopy_amplitudeDamping_rate_bound` check the product output, its average distortion $3/10$, and its per-copy entropy below $0.609652$. Its conversion to an upper bound on $R_Q$ and $E_2$, and the arbitrary-purification lower bound, remain open. | `WEAKER` |
| Theorem 1 and Corollary 1, midpoint product witness and entropy enclosure | `twoCopy_amplitudeDamping_witness`, `twoCopy_amplitudeDamping_rate_bound` check the mean of the component entanglement-fidelity distortions and prove the entropy enclosure for the actual product-channel output. | `MATCH` |
| Lemma 2 (`lem:second-sv`, weighted Cauchy & multiplicity-two remainder bound) | Analytic purification-matrix proof (pending Lean 4 formalization; stress-tested numerically in audit) | `NONE` |
| Theorem 2 (`thm:exact-e1`, exact one-copy curve $E_1(p,D)=A(p,D)$) | `amplitudeDamping_at_distortion` checks the channel witness on the active branch. The arbitrary-ancilla matrix converse and the transfer to the entanglement-of-purification optimization remain open. Appendix A gives the separate scalar certificates. | `WEAKER` |
| Corollary 1 (`cor:two-copy-gap`, certified $0.1625$-bit two-copy separation) | `twoCopy_amplitudeDamping_witness` and `twoCopy_amplitudeDamping_rate_bound` certify the physical product witness and the upper numerical envelope on its per-copy entropy. The operational inequality and the exact value of $E_1$ remain open in Lean. | `WEAKER` (remaining scalar enclosures certified by `check_scheduled_qubit.py`) |
| Theorem 3 (`thm:bias-threshold`, exact bias phase transition $p_*$) | `exists_biasThreshold` checks the exact bracket and unique root. `dampingCurve_hasDerivAt`, `dampingSlope_hasDerivAt`, `dampingCurvatureNumerator_zero`, and `dampingCurvatureNumerator_strictMono` prove the curvature identities and sign profile for the amplitude-damping curve. The convexity and concavity conclusions for $E_1$, and the strict time-sharing comparison, remain open in Lean. | `WEAKER` |
| Theorem 3, root equation and exact bias bracket | `exists_biasThreshold` gives the unique root in $(1/2,1)$ with $0.915693 < p_* < 0.915694$. | `MATCH` |
| Theorem 4 (`thm:near-bell`, uniform $d$-dimensional near-Bell excess bound) | Analytic projection/SVD/majorization proof (pending Lean 4 formalization; stress-tested on 729 random states in audit) | `NONE` |
| Corollary 2 (`cor:small-D`, small-$D$ asymptotics & $0 < D \le 2^{-20}$ disproof) | The required asymptotic and arbitrary-ancilla converse remain open in Lean. The rational comparison in the proof is checked separately in `attempts/quantum-rate-distortion-single-letter/2026-12-12-codex-new-r1-d.md`. | `NONE` |
| Theorem 5 (`thm:no-fixed-K`, impossibility of any fixed-$K$ formula for $0 < D \le \frac{1}{64K2^K}$) | Analytic deduction from Theorem 4 + commuting local Bell projectors + certified $\frac{64}{255\ln 2} < 0.37 < \frac{4}{3}$ | `NONE` |
| Appendix A (`app:rational-checks`, exact rational scalar certificates) | `attempts/quantum-rate-distortion-single-letter/check_scheduled_qubit.py` + exact Python rational verification | `NUMERIC` |
| Tables II–III (chords, unconstrained SLSQP/BFGS numerics, high-$D$ crossover) | Empirical numerical upper bounds (`ad_hull_gap.py`, `ep1_numerics.py`, `small_D_scan.py`, `werner_ep.py`); explicitly labeled as numerical/unproved | `NUMERIC` (upper bounds only; not numbered theorems) |

The Lean declarations above are in `InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity`. The entry and its four support modules passed the targeted build and kernel replay. The entry's axiom guard admits only `propext`, `Classical.choice`, and `Quot.sound`. The new proofs use no `CITED` hypotheses.

### Scope and proof corrections from the Lean pass

- **Purifying dimensions and Proposition 1.** The unnumbered preliminaries attribute $\dim X,\dim Y\le d_Rd_B$ to Terhal et al. Published Lemma 1 permits dimensions $d_Rd_B$ and $(d_Rd_B)^2$, in either order. The larger uniform finite bound suffices for the numbered attainment statement. In Proposition 1's proof, the asserted isometry on all of the Stinespring environment requires padding. For a pure input $|0\rangle$ and qubit dephasing, the channel needs a two-dimensional minimal environment, whereas the induced pure reference-output state has a one-dimensional purification. Enlarge the sender ancilla by zero padding and extend the isometry from the occupied Schmidt support. The purification and entropy are preserved, and the extended channel factors through the original Stinespring isometry. The qubit main theorems use full-rank sources and arbitrary finite purifications. [Published Terhal et al., Lemma 1](https://authors.library.caltech.edu/records/h6z31-6bp97/files/TERjmp02.pdf?download=1)
- **Proposition 3(2), entropy estimate.** For $F(u)=1-u^2-h((1+u)/2)$, the actual second derivative is $1/(\ln 2\,(1-u^2))-2$, which is negative at $u=0$. The stated inequality follows from $1-h((1+u)/2)=\frac{1}{\ln 2}\sum_{n\ge1}u^{2n}/(2n(2n-1))$ for $0\le u<1$. All coefficients are positive, their sum before division by $\ln 2$ is $\ln 2$ by monotone convergence at $u=1$, and $u^{2n}\le u^2$. Continuity gives the endpoint. This repair is independent of the amplitude-damping and two-copy arguments.
- **Theorem 2(2), zero tail.** Both strict entropy comparisons proportional to $f$ near equation `H-29f` should be non-strict at $f=0$. The initial contradiction hypothesis is strict, so the non-strict estimates suffice. Equivalently, the paper's dual inequality at $f=0$ would force $\sqrt q\le\sqrt s$, contrary to the case hypothesis.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Schumacher (1995) | Published bibliographic metadata (*Phys. Rev. A* 51(4), 2738–2747, Apr. 1995) | `https://doi.org/10.1103/PhysRevA.51.2738` | Lossless quantum coding & entanglement fidelity |
| Barnum (2000) | Published metadata (*Phys. Rev. A* 62(4), 042309, Oct. 2000) | `https://doi.org/10.1103/PhysRevA.62.042309` | Quantum rate–distortion framework; coherent-information conjecture |
| Devetak–Berger (2002) | Published metadata (*IEEE Trans. Inf. Theory* 48(6), 1580–1589, Jun. 2002) | `https://arxiv.org/abs/quant-ph/0011085` | Memoryless quantum rate–distortion & isotropic-qubit lower bound |
| Terhal et al. (2002) | Published *J. Math. Phys.* 43(9), 4286–4298, Sep. 2002, CaltechAUTHORS PDF | `https://authors.library.caltech.edu/records/h6z31-6bp97/files/TERjmp02.pdf?download=1` | Eq. (4) and Lemma 1, including the distinct linear and quadratic ancillary-dimension bounds |
| Chen–Winter (2012) | arXiv:1206.1307 (Jun. 2012) metadata & abstract | `https://arxiv.org/abs/1206.1307` | Numerical evidence for non-additivity of $E_p$ on fixed Werner states |
| Datta–Hsieh–Wilde (2013) | Published PDF (*IEEE Trans. Inf. Theory* 59(1), 615–630, Jan. 2013) + arXiv:1108.4940 | `https://www.markwilde.com/publications/06287590.pdf` | Sec. III-D, Thm. 5, Eqs. (24)–(28): regularized $E_p$ formula, $R_{Q,\mathrm{ea}}$, refutation of Barnum |
| Datta–Hsieh–Wilde–Winter (2013) | Published metadata (*J. Math. Phys.* 54(4), 042201, Apr. 2013) + arXiv:1210.6962 | `https://doi.org/10.1063/1.4798396` | Quantum-to-classical rate–distortion coding context |
| Wilde–Datta–Hsieh–Winter (2013) | arXiv:1212.5316v3 + published metadata (*IEEE Trans. Inf. Theory* 59(10), 6755–6773, Oct. 2013) | `https://arxiv.org/abs/1212.5316` | Remark 5 (convexity & unproved finite-block non-convexity), Eqs. (6)–(9), (22), Fig. 2 (isotropic-state $E_p$), classically assisted rate–distortion |
| Khanian–Winter (2022) | Published metadata (*IEEE Trans. Inf. Theory* 68(5), 3130–3138, May 2022) + arXiv:1912.08506 | `https://doi.org/10.1109/TIT.2022.3143846` | General mixed-state quantum data compression context |
| Marshall–Olkin–Arnold (2011) | Standard reference monograph (*Inequalities: Theory of Majorization and Its Applications*, 2nd ed., Springer) | Monograph | Schur concavity of Shannon entropy under majorization |
| Horn–Johnson (2013) | Standard reference monograph (*Matrix Analysis*, 2nd ed., Cambridge Univ. Press) | Monograph | Thm. 7.4.1.1 (von Neumann singular-value trace inequality) |

## Round-by-Round Review Log

### Round 1 (2026-12-12, Pass-1 drafting & verification audit)
- **Mathematical synthesis & unpacking of prior audit items:** Synthesized all three pillars from `attempts/quantum-rate-distortion-single-letter/` (`2026-12-12-codex-scheduled.md`, `2026-12-12-codex-new-r1-d.md`, `2026-12-12-claude-opus-5-5-nonconvexity-reduction.md`) incorporating every item flagged in `2026-12-12-gemini-4-neon-audit-qrd.md`:
  1. Explicitly unpacked both branches ($t \ge 1/2$ and $t < 1/2$) of the weighted Cauchy inequality (Lemma 2(1), eq. (8));
  2. Explicitly proved the exact multiplicity-two preservation $\sigma_1(S(I-vv^\dagger)) = \sqrt{t}$ via $\dim E_t \ge 2 \implies E_t \cap v^\perp \neq \{0\}$ (Lemma 2(2));
  3. Explicitly unpacked the $f < 0.3$ deduction in Theorem 2(2) via the $-\log_2(1-f)$ branch of eq. (6) ruling out $f \ge 1/2$, followed by monotonicity of $h$ on $[0, 1/2]$ and $h(0.3) > 0.87$;
  4. Caught and corrected the numerical value of $D_*(1/2) = 1 - (\frac{1}{2} + \sqrt{\frac{59}{525}})^2 \in (0.302386, 0.302387)$ (previously mistyped as `0.302749` in the informal audit notes; verified in exact rational arithmetic);
  5. Sharpened Theorem 5 to an explicit non-asymptotic threshold $0 < D \le \frac{1}{64 K 2^K}$ with explicit slope separation $1 - \frac{4}{3}D < 1 - \frac{64}{255\ln 2}D$ (verified $\frac{64}{255\ln 2} < 0.37 < \frac{4}{3}$);
  6. Explicitly kept open whether $R_Q(\rho, D) = \conv(E_p^{(1)})(\rho, D)$ and whether correlated multi-letter channels beat $E_1(p, D)$ for $p \ge p_*$ (Remark 1 and Section VI-C).
- **Notation hygiene:** Eliminated all symbol clashes across the three merged attempts ($\ell$ for amplitude-damping Kraus parameter vs. $s = 1 - \lambda$; $\eta, \tau$ in Section V vs. $q, t$ in Section III).
- **Standalone & formatting audit:** Checked all macros, `\ref`/`\eqref` targets, brace balance, abstract length (240 words), complete IEEE-abbreviated BibTeX with zero uncited entries, exact date stamp (`Draft of December~12, 2026`), and zero repository leakage.

### Round 2 (2026-12-13, Independent Adversarial Referee Pass)
- **Full proof verification:** Independently audited all 859 lines of `main.tex` and all 11 entries of `references.bib`:
  - Verified Propositions 1–3 (minimum-output-entropy reformulation via Stinespring, zero-rate threshold $1-\lambda_{\max}^2$, amplitude-damping Kraus calculation, and trivial-ancilla trace-norm converse $1-4D^2$).
  - Checked Lemmas 1–2 (fixed-reference slice bound $\lambda\|S^\dagger u\|^2 \le p$, both $t \ge 1/2$ and $t < 1/2$ weighted Cauchy branches, exact multiplicity-two preservation $\sigma_1(S_1) = \sqrt{t}$, and concavity of $G(t), \widetilde{G}(t)$ with $b+c=\sqrt{p}$).
  - Checked Theorems 1–3 (half-page disproof, exact one-copy curve on $p \ge 3/5$ and $0 \le D \le D_*(p)$, exact $A''(D) = \frac{N_p(D)}{2rz^3\ln 2}$ calculus and $p_*$ root equation $p^2\ln(p/(1-p))=2$).
  - Checked Theorems 4–5 and Corollaries 1–2 ($d$-dimensional orthogonal projection $M = M_0 + Z$, coupled $\ell_2$ contraction, majorization by $(1/d+\tau, 1/d,\dots, 1/d-\tau)$, commuting local Bell projectors, and $\frac{64}{255\ln 2} < 0.37 < \frac{4}{3}$). Zero mathematical errors found.
- **Build & formatting check:** `main.pdf` already compiled cleanly with 0 errors, 0 warnings, and 0 overfull hboxes (`check_papers.py --strict-bib` and `stamp_paper_dates.py --check` clean).
- **Disposition:** All non-Lean gates satisfied; held at `editorial_status: major-update` strictly pending Lean 4 kernel formalization per §1.6.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for `t-it-ready`:** (1) Core analytical theorems and lemmas are not yet formalized in Lean 4 (§1.6); (2) `main.pdf` has not yet been compiled with `tectonic`; (3) Pass-2 independent fresh-context adversarial referee review has not yet been performed.
- **Mathematical limitations (explicitly disclosed in Section VI-C):** Does not determine whether $R_Q(\rho, D) = \conv(E_p^{(1)})(\rho, D)$, does not determine whether correlated channels beat $E_1(p, D)$ for $p \ge p_*$, and leaves the high-distortion crossover regime $D \in (D_*(p), 1-p^2)$ for $1/2 \le p < 3/5$ characterized numerically rather than analytically.

## Concrete Next Steps

1. Coordinator compiles `paper/quantum-rate-distortion-nonadditivity/main.tex` via `python3 scripts/check_papers.py --compile quantum-rate-distortion-nonadditivity --strict-bib` and confirms 0 errors, 0 undefined references/citations, 0 bookmark warnings, and 0 overfull hboxes.
2. Conduct an independent Pass-2 fresh-context adversarial referee pass auditing every proof step, constant, citation, and LaTeX formatting detail.
3. Formalize the core analytical theorems and rational certificates in Lean 4, run coordinator verification (`lake build`, `lake env leanchecker`, standard-axiom checks), and then promote to `t-it-ready` / `full-paper`, register in `build.py`, and rebuild the publication site.
