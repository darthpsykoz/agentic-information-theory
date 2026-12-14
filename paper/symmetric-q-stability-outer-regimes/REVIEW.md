---
paper: symmetric-q-stability-outer-regimes
editorial_status: major-update
human_contributors: []
target_venue: "IEEE Transactions on Information Theory (Note)"
category: entropy-inequalities
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Passed independent fresh-context Pass-2 adversarial referee audit (all proofs, outward-rounded rational certificates, and bibliography verified line by line, with 9 minor accuracy/exposition catches fixed); ready mathematically as a standalone Note Preprint, held at major-update strictly pending Lean 4 kernel formalization under Section 1.6."
next_steps: "Complete Lean 4 kernel-verified formalization of Theorems 1--5, Propositions 1--2, and Lemmas 1--2 (standard axioms only) and run coordinator verification (lake build, leanchecker, check_papers.py, stamp_paper_dates.py) before promoting to t-it-ready (Note Preprint)."
tags: [symmetric-q-stability, non-interactive-correlation-distillation, boolean-functions, high-noise, rademacher-sums, hypercontractivity]
---

# Peer Review & Editorial Ledger: `symmetric-q-stability-outer-regimes`

## Editorial Verdict

- **Status:** **In review/revision** (`major-update`) — independent Pass-2 adversarial referee audit completed with all mathematical and expository catches resolved; held strictly pending Lean 4 formalization under §1.6.
- **Preprint category:** **Note Preprint** (`IEEE Transactions on Information Theory (Note)`). Contribution-depth justification: the manuscript delivers a sharp, self-contained resolution of both outer high-noise regimes ($q\rho \in (0, 3/2]$ and $q\rho \in [17/5, \infty)$) plus the exact odd-majority phase diagram for a classic 2005 problem beyond $q = 9$, using elementary Fourier, hypercontractive, and exact-rational tools while leaving the intermediate transition window $(3/2, 17/5)$ and the fixed-$\rho$ regime open—matching the scope and depth of a focused Note rather than a Full Paper.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Pass-2 Independent Adversarial Referee):**
  - **Correctness & Rigor:** `4/5` (all analytic steps across Theorems~\ref{thm:expansion}--\ref{thm:dictator-finite-q}, Propositions~\ref{prop:variational}--\ref{prop:single-weight}, and Lemmas~\ref{lem:jensen-entropy}--\ref{lem:dictator-leading} independently verified line by line and all 86 manuscript-specific finite rational checks independently re-executed with strict outward rounding; capped at `4/5` until Lean 4 kernel formalization clears §1.6, which will raise Correctness to `5/5`).
  - **Originality & Technical Novelty:** `3.5/5` (solid Note tier: first dimension-uniform $O(q^{-2})$ expansion in the $\rho = c/q$ scaling with antipodal level-2 cancellation, exact $1 \to 3 \to 5 \to \infty$ odd-majority cascade with single-cutoff exclusion, sharpened adaptive/global fourth-power Rademacher bound $C = 47/100$ coupled with the tight convex-Jensen entropy bound lowering the Gaussian phase to $c \ge 17/5$, and exact finite-$q$ dimension-uniform dictator optimality across $0 < q\rho \le 3/2$).
  - **Significance & Scope:** `3/5` (Note tier: maps out the critical $\rho = c/q$ scaling beyond the sharp $q \le 9$ dictator ceiling and settles both outer regimes, isolating the remaining high-noise question inside $(3/2, 17/5)$ and diagnosing the unsigned-AM--GM barrier at $\sqrt{5\pi/2}$).
  - **Clarity, Conciseness & Exposition:** `4/5` (tightly edited standalone Note with clear sign conventions, Section I prior-art table, proof roadmaps, routine rational certificates relegated to Appendix A, and zero repository leakage).
- **Standalone compliance:** Zero codebase/catalog leakage verified (`check_papers.py`).
- **Build check:** `tectonic -X compile main.tex` and `check_papers.py --compile` — 0 errors, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

> The central open problem of Mossel and O'Donnell (2005) asks whether odd majorities maximize $S_q(g, \rho)$ for $q > 9$ at fixed $\rho \in (0, 1)$, and even within the high-noise scaling $\rho = c/q$ ($q \to \infty$), all three phase transitions ($1 \to 3 \to 5 \to \infty$ at $c \in (2.1225, 2.1765)$) lie inside the unresolved intermediate window $(3/2, 17/5)$. Furthermore, in the Gaussian phase $c \ge 17/5$, the theorem only achieves $U_q(c) - B_q(c) = O_c(q^{-2})$ rather than exact finite-$q$ optimality of majorities, the threshold $q_0$ in Theorem~\ref{thm:dictator-finite-q} is non-explicit (depending on the uniform exponential-moment constant $M_0$ and expansion constant $C_1$), and the core methods are elementary Fourier/hypercontractive arguments rather than new structural machinery. Finally, no Lean 4 formalization exists yet, which is a hard validation gate under §1.6.

**Editorial response:** The missing Lean 4 formalization is a genuine blocking gate, which is why this manuscript is held at `major-update`. Mathematically, however, the scope limitations accurately motivate the **Note** classification rather than rejection: settling *both* outer high-noise regimes uniformly over all dimensions $n \ge 1$—including exact finite-$q$ dictator optimality for all real $q \ge q_0$ on $0 < q\rho \le 3/2$, the sharp $1 \to 3 \to 5 \to \infty$ majority cascade, $O_c(q^{-2})$-tight Gaussian-phase optimality plus $\Omega_{c,A}(q^2)$ Fourier-support rigidity on $q\rho \ge 17/5$, and the sharp diagnosis of the unsigned-AM--GM barrier at $\sqrt{5\pi/2}$—constitutes a substantial, self-contained advance on a classic open problem immediately beyond the 2026 $q \le 9$ breakthrough.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

All finite numerical comparisons are certified by exact rational arithmetic (`fractions.Fraction`, zero floating-point trust) in `attempts/symmetric-q-stability-non-dictator/code/verify_q_stability_audit.py`. Machine-checked Lean 4 formalization of the analytic statements is **pending** (assigned to a separate formalization track); this holds the manuscript at `major-update` per §1.6.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Theorem~\ref{thm:expansion} (dimension-uniform $O(q^{-2})$ expansion) | Pending Lean 4 formalization | `NONE` |
| Theorem~\ref{thm:majority-phases} (odd-majority $1 \to 3 \to 5 \to \infty$ phase diagram) | Analytic part pending Lean 4; 23 finite rational checks certified in `verify_q_stability_audit.py` (`audit_2026_12_13`) | `NUMERIC` (partial) / `NONE` |
| Proposition~\ref{prop:variational} (variational reduction & $3c^2/(K+1)^{1/4}$ Lindeberg bound) | Pending Lean 4 formalization | `NONE` |
| Proposition~\ref{prop:single-weight} (single-macroscopic-weight exclusion) | Pending Lean 4 formalization | `NONE` |
| Theorem~\ref{thm:rademacher} (adaptive $C_{\mathrm{F}}(b_0)$ & global $C = 47/100$ Rademacher bound) | Analytic part pending Lean 4; 6 finite rational checks certified in `verify_q_stability_audit.py` (`certify_theorem1`) | `NUMERIC` (partial) / `NONE` |
| Lemma~\ref{lem:jensen-entropy} (exact convex-Jensen binary entropy bound) | Pending Lean 4 formalization | `NONE` |
| Theorem~\ref{thm:gaussian-phase} (Gaussian phase $c \ge 17/5$, $O_c(q^{-2})$ gap, $\Omega_{c,A}(q^2)$ rigidity) | Analytic part pending Lean 4; 39 finite rational checks certified in `verify_q_stability_audit.py` (`certify_theorem2`) | `NUMERIC` (partial) / `NONE` |
| Lemma~\ref{lem:dictator-leading} (leading-order dictator stability on $0 < c \le 3/2$) | Analytic part pending Lean 4; 18 finite rational checks certified in `verify_q_stability_audit.py` (`certify_theorem3`) | `NUMERIC` (partial) / `NONE` |
| Theorem~\ref{thm:dictator-finite-q} (exact finite-$q$ dictator optimality on $0 < q\rho \le 3/2$) | Pending Lean 4 formalization (uses Lemma~\ref{lem:dictator-leading} + FKN rational check) | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL / source | Equations / theorems checked |
|---|---|---|---|
| Mossel & O'Donnell (2005) | Journal record (`Random Struct. Algorithms` 26(4), pp. 418--436) & author arXiv v1 (`math/0406504`) | `https://arxiv.org/abs/math/0406504` | Thm. 1.6 (fixed-$(n,k)$ high noise), Sec. 5 ($k=10$ $\Maj_3$ beats $\Dict$), Conjecture O |
| Mossel, O'Donnell, Regev, Steif & Sudakov (2006) | Published journal record (`Israel J. Math.` 154, pp. 299--336) & arXiv v1 (`math/0410560`) | `https://arxiv.org/abs/math/0410560` | Thms. 3.2, 4.1 (fixed-$\rho$, $k \to \infty$ Gaussian exponent) |
| Yang (2007) | Published journal record (`Theor. Comput. Sci.` 382(2), pp. 157--166, Aug. 2007) | `https://doi.org/10.1016/j.tcs.2007.03.005` | NICD formulation and impossibility bounds (verified TCS 2007, not IEEE TIT) |
| Borell (1985) | Published record (`Z. Wahrscheinlichkeitstheorie Verw. Geb.` 70(1), pp. 1--13) | Bibliographic & restatement verification | Gaussian noise-stability optimality |
| Mossel, O'Donnell & Oleszkiewicz (2010) | Published record (`Ann. Math.` 171(1), pp. 295--341) | `https://annals.math.princeton.edu/2010/171-1/p05` | Majority Is Stablest / invariance principle |
| Courtade & Kumar (2014) | Published IEEE T-IT 60(8), pp. 4515--4525 | `https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeKumar_TransITAug2014.pdf` | Binary most-informative Boolean function conjecture ($q \to 1$ limit) |
| Samorodnitsky (2016) | Published IEEE T-IT 62(10), pp. 5446--5464 | `https://doi.org/10.1109/TIT.2016.2584625` | High-noise binary entropy bound |
| Ordentlich, Shayevitz & Weinstein (2016) | Published ISIT 2016 pp. 500--504 & arXiv:1505.05794 | `https://arxiv.org/abs/1505.05794` | Confirmed ISIT 2016 proceedings (not IEEE TIT journal) |
| Pichler, Piantanida & Matz (2018) | Published `Ann. Appl. Probab.` 28(5), pp. 3094--3101 | `https://doi.org/10.1214/18-AAP1384` | Two-function mutual information bound |
| Barnes & \"Ozg\"ur (2020) | Published ISIT 2020 pp. 2205--2209 & arXiv:2004.01277 | `https://arxiv.org/abs/2004.01277` | Equivalence of Courtade--Kumar and symmetrized Li--M\'edard |
| Li & M\'edard (2021) | Published IEEE T-IT 67(2), pp. 778--789 & arXiv:1801.04462 | `https://arxiv.org/abs/1801.04462` | One-sided moment $\E[(T_\rho g)^q]$ (confirmed arXiv:1801.04462 / IEEE TIT 2021) |
| Yu (2023) | Published `Probab. Theory Relat. Fields` 186(3--4), pp. 1045--1080 & arXiv:2104.08740 | `https://arxiv.org/abs/2104.08740` | $\Phi$-stability framework and $k \in \{4,5\}$ dictator optimality |
| Yu (2025) | Published IEEE T-IT 71(8), pp. 5836--5867 & arXiv:2402.07660 | `https://arxiv.org/abs/2402.07660` | R\'enyi resolvability, noise stability, and anti-contractivity |
| Javanmard, Mirrokni & Woodruff (2026) | arXiv v1 (`arXiv:2612.11578`, Dec. 2026) | `https://arxiv.org/abs/2612.11578` | Full dictator optimality on $q \in [1/2, 1) \cup (1, 9]$ |
| Bonami (1970); Beckner (1975); Friedgut, Kalai & Naor (2002); O'Donnell (2014) | Standard published journal/monograph records | Verified bibliographic metadata | Hypercontractivity, FKN theorem, Fourier analysis on $\{-1,1\}^n$ |

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 Drafter)
- **Mathematical correctness & outward rounding:** Re-checked every proof step across all five theorems, two propositions, and two lemmas. Three subtleties were caught and corrected during drafting:
  1. **Outward-rounding fix in Theorem~\ref{thm:gaussian-phase} (Regime~3):** Exact rational evaluation of the minimum middle-interval margin in `verify_q_stability_audit.py` gives $0.0007176177\ldots$, which is strictly below $7.18 \times 10^{-4}$ (previously misrounded upward in the attempt prose); corrected to the strictly valid outward-rounded lower bound $> 7.17 \times 10^{-4} c^2$.
  2. **Sharpened Lindeberg constant in Proposition~\ref{prop:variational}:** Proved $\|\phi_\delta^{(4)}\|_\infty = 3\delta^{-3}$ directly and used one-sided smoothing $|x| \le \phi_\delta(x) \le |x| + \delta$ to tighten the approximation error from $8 c^2/(K+1)^{1/4}$ to $3 c^2/(K+1)^{1/4}$ with an elementary two-line proof.
  3. **Exact sign and normalization conventions:** Made the pairing $g : \{-1,1\}^n \to \{0,1\}$ vs. $f = 2g - 1 : \{-1,1\}^n \to \{-1,1\}$ explicit in Section~\ref{sec:prelim} (Remark~\ref{rem:conventions}), distinguishing $S_q(g,\rho)$ cleanly from $\E[|T_\rho f|^q]$ and $\E[(T_\rho g)^q]$.
  4. **Primary-source bibliographic corrections:** Verified exact journal venues/pages for Yang (2007, *Theor. Comput. Sci.*), Ordentlich--Shayevitz--Weinstein (2016, *ISIT*), Li--M\'edard (2021, *IEEE Trans. Inf. Theory* 67(2), arXiv:1801.04462), Yu (2023, *PTRF* 186(3--4)), and Yu (2025, *IEEE Trans. Inf. Theory* 71(8), pp. 5836--5867).
  5. **Golden-ratio numerical value:** Verified $c_{1,3} = 2\arcosh((1+\sqrt{5})/2) \approx 2.122550 \in (2.1225, 2.1226)$ rationally.
- **Standalone & Agentic T-IT formatting check:** Clean IEEEtran 12pt single-column layout, 211-word single-paragraph abstract (no displayed equations, no `\ref`/`\cite`), complete 18-entry `references.bib` with 0 uncited entries, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`, zero repository leakage.

### Round 2 (2026-12-14, Pass-2 Independent Fresh-Context Adversarial Referee)
- **Full line-by-line proof & domain audit:** Independently audited every equation, constant, domain edge case, and proof step across Sections I--VI and Appendix A, re-ran `verify_q_stability_audit.py` (102/102 exact rational checks passing), and ran independent exact-`Fraction` and floating-point checks for all transcendental brackets, outward-rounded margins, and intermediate expressions:
  - **Section II & Theorem~\ref{thm:expansion}:** Verified exact sign identity $S_q(g,\rho) = 2^{1-q}\E[\frac{1}{2}((1+T_\rho f)^q + (1-T_\rho f)^q)]$, reflection symmetry $S_q(g, -\rho) = S_q(g, \rho)$, domain nonnegativity $1 \pm u/q \ge 0$ (and $\log$ invoked only on $|u| \le q/2$), the $q/2 < |u| \le q$ case including when $1 - u^2/(2q) < 0$, antipodal level-2 cancellation $\E[f_2 \sinh L] = 0$ for *all* balanced $f$ (without assuming $f$ is odd), and every hypercontractive remainder constant.
  - **Theorem~\ref{thm:majority-phases}:** Independently verified $c_{1,3} = 2\arcosh((1+\sqrt{5})/2) \approx 2.122550$, $c_{3,5} \approx 2.173363$, $c_{5,\infty} \approx 2.176456$, the polynomial upper bound $\log\cosh x \le x^2/2 - x^4/12 + x^6/45$ on $[0, \infty)$, the $W_m$ recurrence inequalities, and single-cutoff exclusion of all odd $m \ge 7$ at $c_0 = 2.1764$.
  - **Propositions~\ref{prop:variational}--\ref{prop:single-weight}:** Verified odd-LTF attainment of the dual supremum, compactness/attainment of $V_K(c)$, exact fourth derivative $\|\phi_\delta^{(4)}\|_\infty = 3\delta^{-3}$ and every factor in $V(c) - V_K(c) \le 3c^2/(K+1)^{1/4}$, and the monotonicity/no-interior-maximum proof of Proposition~\ref{prop:single-weight}.
  - **Theorem~\ref{thm:rademacher}, Lemma~\ref{lem:jensen-entropy}, and Theorem~\ref{thm:gaussian-phase}:** Verified Tonelli application, all three Fourier integral pieces (including the exact partial-fraction identity for $K_\pi$ and Jacobian/weight powers), concavity on $[5/8, 1]$, strict convexity of $u \mapsto I(\sqrt{u})/u$ on $[0, 1]$, and all three regimes of Theorem~\ref{thm:gaussian-phase}—specifically confirming Regime~3's domain checks ($x_{j+1} \le 76/100 < \mu_{\mathrm{lo}}$, nonnegativity of $\underline{p}_m + \underline{d}_m(\theta - \theta_m)$ on $[\theta_m, \theta_{m+1}]$, worst-case exact margin $0.0007176177\ldots > 7.17 \times 10^{-4}$ at $[0.75, 0.76]$), $(\tanh c)^{-4} Q$ transfer, and $\Omega_{c,A}(q^2)$ rigidity.
  - **Lemma~\ref{lem:dictator-leading} and Theorem~\ref{thm:dictator-finite-q}:** Verified Lemma~\ref{lem:dictator-leading} across all cases and subranges (exact Case-B minimum gap $0.00060233\ldots > 6 \times 10^{-4}$, first-branch gap $0.0618857\ldots > 6 \times 10^{-2}$). Audited Theorem~\ref{thm:dictator-finite-q} for uniformity as $\delta \to 0^+$ and $c \to 0^+$: confirmed $C^4([-q, q])$ regularity of $\Phi_q$ for all real $q \ge 4$, exact $c^2 \delta$ factorization in Case~1 (every constant $12, 81, 162$ verified), the 6-line elementary FKN bound and fourth-order Taylor expansion around $0$ in Case~2a (handling $0 < c \le c_0$ uniformly without needing a $c^2$ factor in Theorem~\ref{thm:expansion}), and the $c_0 \le c \le 3/2$ transfer in Case~2b.
  - **Section VI & Bibliography:** Verified the exact odd-$m$ alternating Fourier-peak calculation ($\frac{\mu}{6m}$ vs.\ $\frac{\mu}{3m}$ giving $\sqrt{3\pi/2} \approx 2.1708$ vs.\ $\sqrt{5\pi/2} \approx 2.8025$) and independently checked primary-source metadata for key references (`Yu25`, `Yu23`, `Yang07`, `LiMedard21`, `PichlerPiantanidaMatz18`, `OrdentlichShayevitzWeinstein16`, `BarnesOzgur20`, `Samorodnitsky16`).
- **Pass-2 catches fixed directly in `main.tex` and `REVIEW.md`:**
  1. **Prior-art uniqueness qualifier (Section~\ref{sec:intro}):** Qualified Javanmard--Mirrokni--Woodruff uniqueness to $0 < |\rho| < 1$ (since $S_q(g, \rho)$ is constant over all balanced $g$ at $\rho \in \{-1, 0, 1\}$).
  2. **Infinite-supremum gap justification (Theorem~\ref{thm:majority-phases}):** Explicitly noted that $h_m(c) \to h_\infty(c)$ ensures $\sup_{m \ne m^*} h_m(c) < h_{m^*}(c)$ strictly (in particular for $m^* = 5$ on $(c_{3,5}, c_{5,\infty})$) and keeps bounded width sequences away from $h_\infty(c)$ for $c > c_{5,\infty}$.
  3. **First-branch margin in Lemma~\ref{lem:dictator-leading}:** Explicitly recorded the exact rational margin $1/\pi < (\log\cosh c_b)/c_b^2 - 6 \times 10^{-2}$ (certified via $1/\pi_{\mathrm{lo}} < \frac{\log\cosh(3/2)}{(3/2)^2} - 6 \times 10^{-2}$) so both Case-B1 branches visibly clear the $6 \times 10^{-4}$ threshold.
  4. **Intra-proof symbol collision in Theorem~\ref{thm:dictator-finite-q}:** Renamed the disagreement indicator in Case~1 from $h$ to $w := \mathbf{1}\{f \ne X_1\}$ ($g_w, w_2$) to eliminate the clash with $h(b_*)$ from \eqref{eq:large-bstar} used in Case~2a.
  5. **Undefined symbol $H(f)$ in Theorem~\ref{thm:dictator-finite-q} (Case~2b) and $\|U\|_8$ cross-reference (Case~2a):** Defined $H(f) := \sum_{i=1}^n \log\cosh(c a_i)$ explicitly at the start of Case~2b and cross-referenced the proof of Theorem~\ref{thm:expansion} for $\|U\|_8 \le c\sqrt{7}$.
  6. **Order-$q^{-2}$ coefficient consistency (Section~\ref{sec:discussion}):** Included the $c^3$ factor on $c^3 \E[f_3 \sinh L]$ alongside $\frac{c^4}{2}\E[f_2^2 \cosh L]$.
  7. **Appendix A & Remark~\ref{rem:verification} completeness:** Included Theorem~\ref{thm:dictator-finite-q} in the list of results using exact rational certification (for the FKN check $\mu_{\mathrm{hi}} + \frac{47}{100}(5/8)^2 < 982/1000$) and clarified the roles of the first-branch and $\tanh(3/2) > 3/4$ checks in Table~\ref{tab:rational-certs}.
  8. **Primary-source DOI typo in `REVIEW.md`:** Corrected Pichler--Piantanida--Matz (2018) DOI from `10.1214/18-AAP1383` to `10.1214/18-AAP1384`.
- **Disposition:** Mathematically sound and cleanly written as a **Note Preprint** (`Correctness 4/5` pending Lean 4, `Novelty 3.5/5`, `Significance 3/5`, `Exposition 4/5`). Held at `editorial_status: major-update` strictly pending Lean 4 formalization under §1.6.

## Known Limitations / Open Points for Lean Formalization

1. **Blocking gate (§1.6):** Lean 4 formalization of the analytic theorems is pending.
2. **Non-explicit $q_0$ in Theorem~\ref{thm:dictator-finite-q}:** The threshold $q_0$ depends on the uniform exponential-moment constant $M_0$ and the uniform expansion constant $C_1$ from Theorem~\ref{thm:expansion}; completely explicit upper bounds on $M_0$ and $C_1$ follow directly from the proof of Theorem~\ref{thm:expansion} if needed during Lean formalization.
3. **Intermediate window $(3/2, 17/5)$ and order-$q^{-2}$ Gaussian gap:** Explicitly left open and documented in Section~\ref{sec:discussion}.

## Concrete Next Steps

1. Formalize Theorems~\ref{thm:expansion}--\ref{thm:dictator-finite-q}, Propositions~\ref{prop:variational}--\ref{prop:single-weight}, and Lemmas~\ref{lem:jensen-entropy}--\ref{lem:dictator-leading} in Lean 4 (standard axioms only) and populate the Paper-to-Lean Verification Map above.
2. Coordinator re-verification of `lake build`, `leanchecker`, `#print axioms`, `stamp_paper_dates.py --check`, and `check_papers.py --compile` before promoting to `t-it-ready` (`paper_type: note`).
