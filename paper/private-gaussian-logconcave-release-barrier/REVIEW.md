---
paper: private-gaussian-logconcave-release-barrier
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: security-privacy
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Mathematically solid, concise Note establishing universal sample-complexity lower bounds for public-seed log-concave perturbation mechanisms in private Gaussian mean estimation with unknown covariance; Pass-2 fresh-context adversarial audit cleared all analytic proofs and fixed two intermediate-inequality defects, held at major-update strictly pending machine-checked Lean 4 formalization under §1.6."
next_steps: "Complete kernel-verified Lean 4 proofs of Proposition 1, Lemmas 1–4, Corollary 1, Theorems 1–2, and Proposition 2 (passing lake build, leanchecker, and standard-axiom checks), then verify exact Lean-to-paper declaration matching before promoting to t-it-ready."
tags: [differential-privacy, gaussian-mean-estimation, unknown-covariance, log-concave-measures, affine-equivariance, sample-complexity]
---

# Peer Review & Editorial Ledger: `private-gaussian-logconcave-release-barrier`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Pass-2 independent adversarial audit complete; held strictly pending Lean 4 formalization under §1.6)
- **Preprint category:** `Note Preprint` — delivers a focused, sharp converse barrier for a well-motivated restricted class of private estimators (public-seed single-perturbation log-concave mechanisms) rather than resolving the unrestricted polynomial-time vs. statistical gap.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`) [Pass-2 Independent Adversarial Referee]:**
  - **Correctness & Rigor:** `3/5` (all analytic proofs, boundary cases, measurability steps, signs, and numerical constants independently verified line by line after Pass-2 fixes; capped below `5/5` strictly until kernel-verified Lean 4 formalization clears §1.6)
  - **Originality & Technical Novelty:** `4/5` (five-line log-concave tail cancellation eliminating $t_L$ in covariance sensitivity, elementary ten-line radial tail/quantile bound, Gaussian scale-mixture doubling corollary, Anderson–Borell trace control, and unified $\mathfrak{gl}_d(\mathbb{R})$ vs. solvable-group Stein score identities)
  - **Significance & Scope:** `3.5/5` (matches all three leading terms of Brown–Hopkins–Smith 2023 and proves no swap to spherical Laplace or ellipsoid noise escapes the $dL/\varepsilon$ penalty; bounded in scope by the public-seed single-perturbation model)
  - **Clarity, Conciseness & Exposition:** `4/5` (tight Note structure with quantitative comparison table in Section I, clear proof roadmaps, routine calculus and constants deferred to Appendices A–C, zero repository leakage)
- **Standalone compliance:** `Zero codebase/catalog leakage verified`
- **Build check:** `python3 scripts/check_papers.py --compile private-gaussian-logconcave-release-barrier` — `0 errors, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 overfull hboxes`

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **Restricted mechanism class (does not settle the unrestricted computational-statistical gap):** The lower bounds apply only to test-and-release mechanisms whose output given a *public* (jointly DP) seed $R$ and passing is a single affine log-concave draw $b(D, R) + S V(D, R)^{1/2}\Xi$. They do not constrain mechanisms that use *hidden* data-dependent mixtures (such as the randomized preprocessing of Kuditipudi–Duchi–Haque 2023), sum-of-squares / robust-to-private reductions, or non-elliptical samplers (such as approximate Tukey depth).
2. **Parameter regime where separation is dramatic:** For moderate $\delta$ with $L = \log(1/\delta) = \mathrm{polylog}(d)$, Brown–Hopkins–Smith already matches the statistical target up to polylogarithmic factors; the stark quadratic-vs-linear separation between $dL/\varepsilon$ and $d/\varepsilon + L/\varepsilon$ appears in the small-$\delta$ regime ($L \gg \mathrm{polylog}(d)$, e.g., $\delta = e^{-d}$).
3. **Logarithmic gap without equivariance:** Dropping affine equivariance loses a $\log^2 L$ factor and requires $d \ge 4\lceil 4\log L\rceil$ and $S \equiv 1$.
4. **Why the objection is overcome for a Note (once Lean-verified):** Within the scope of a concise *IEEE T-IT* Note, matching all three leading sample-complexity terms of the state-of-the-art efficient affine-equivariant algorithm (Brown–Hopkins–Smith 2023) universally across *every* spherically symmetric log-concave noise law—while proving the exact structural source of the $\log^2 L$ non-equivariant gap and contrasting heavy-tailed Cauchy noise—provides a genuine, reusable analytic barrier and clarifies which algorithmic ingredients (hidden randomization or non-elliptical sampling, not noise-tail swaps) are necessary to surpass $dL/\varepsilon$.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

*Lean 4 gating status: **Pending** (§1.6). Another agent owns the Lean 4 formalization; this manuscript is intentionally held at `editorial_status: major-update` until all numbered results below are matched by kernel-verified Lean 4 declarations.*

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition~\ref{prop:const-seed-equiv} (Constant-seed equivariance equivalence) | Pending Lean 4 formalization | `NONE` |
| Lemma~\ref{lem:good-seed} (Conditional good-seed reduction) | Pending Lean 4 formalization | `NONE` |
| Lemma~\ref{lem:tail-cancel} (Log-concave tail cancellation & sensitivity) | Pending Lean 4 formalization; constants cross-checked in `attempts/private-gaussian-mean-unknown-covariance/code/verify_private_gaussian_audit.py` | `NONE` |
| Corollary~\ref{cor:gsm-doubling} (Universal doubling for Gaussian scale mixtures) | Pending Lean 4 formalization | `NONE` |
| Lemma~\ref{lem:radial-tail} (Elementary radial tail & quantile bound) | Pending Lean 4 formalization; tail & cap inequalities cross-checked in `verify_private_gaussian_audit.py` | `NONE` |
| Lemma~\ref{lem:trace-control} (Anderson–Borell trace control) | Pending Lean 4 formalization; constants ($59.96 < 60$, $5615.1 < 5616$) cross-checked in `verify_private_gaussian_audit.py` | `NONE` |
| Theorem~\ref{thm:equivariant} (Affine-equivariant log-concave barrier) | Pending Lean 4 formalization; derivatives & constants cross-checked in `verify_private_gaussian_audit.py` | `NONE` |
| Theorem~\ref{thm:nonequivariant} (Non-equivariant log-concave barriers) | Pending Lean 4 formalization; shear/translation derivatives & block chaining cross-checked in `verify_private_gaussian_audit.py` | `NONE` |
| Proposition~\ref{prop:obstructions} (Gronwall optimality & multivariate Cauchy contrast) | Pending Lean 4 formalization; bounds cross-checked in `verify_private_gaussian_audit.py` | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Dwork & Roth (2014) | *Found. Trends Theor. Comput. Sci.* vol. 9, nos. 3–4, pp. 211–407 | Publisher bibliographic index | Standard $(\varepsilon,\delta)$-DP definition |
| Karwa & Vadhan (2018) | ITCS 2018, LIPIcs vol. 94, pp. 44:1–44:9 | Dagstuhl LIPIcs record | 1D private Gaussian estimation rate |
| Kamath, Li, Singhal & Ullman (2019) | COLT 2019, PMLR vol. 99, pp. 1853–1902 | `proceedings.mlr.press/v99` | Known-covariance $\tilde{\Theta}(d/\alpha^2 + d/(\alpha\varepsilon) + L/\varepsilon)$ rate |
| Kamath, Singhal & Ullman (2020) | COLT 2020, PMLR vol. 125, pp. 2204–2235 | `proceedings.mlr.press/v125` | Heavy-tailed private mean estimation context |
| Brown, Gaboardi, Smith, Ullman & Zakynthinou (2021) | NeurIPS 2021, vol. 34, pp. 7950–7964 & `arXiv:2106.13329` | NeurIPS proceedings & arXiv | Thm. 3.2, Tukey-depth sample complexity~\eqref{eq:tukey-rate} |
| Ashtiani & Liaw (2022) | COLT 2022, PMLR vol. 178, pp. 1075–1076 & `arXiv:2111.11320` | `proceedings.mlr.press/v178` & arXiv | Unknown-covariance private mean estimation rate |
| Kamath, Mouzakis, Singhal, Steinke & Ullman (2022) | COLT 2022, PMLR vol. 178, pp. 544–572 | `proceedings.mlr.press/v178` | Unbounded Gaussian estimation & $d^2$ covariance rate |
| Kothari, Manurangsi & Velingker (2022) | COLT 2022, PMLR vol. 178, pp. 723–777 | `proceedings.mlr.press/v178` | Stabilized convex relaxations for private Gaussian estimation |
| Kamath, Mouzakis & Singhal (2022) | NeurIPS 2022, vol. 35, pp. 24405–24418 (`arXiv:2205.08532`) | NeurIPS proceedings & arXiv | §3.2, generalized fingerprinting / score lower bounds |
| Alabi, Kothari, Tankala, Venkat & Zhang (2023) | STOC 2023, pp. 483–496 (`arXiv:2212.08018`) | ACM DL / arXiv | Thm. 1.2, efficient robust-private Gaussian estimation |
| Hopkins, Kamath, Majid & Narayanan (2023) | STOC 2023, pp. 497–506 | ACM DL / NSF PAR | Robustness-to-privacy reduction for statistical estimation |
| Brown, Hopkins & Smith (2023) | COLT 2023, PMLR vol. 195, pp. 5578–5579 & `arXiv:2301.12250v3` | `proceedings.mlr.press/v195` & arXiv | Thm. 8, Alg. 1, Lemma 15; rate~\eqref{eq:bhs-rate} & public reference set |
| Kuditipudi, Duchi & Haque (2023) | COLT 2023, PMLR vol. 195, pp. 2511–2551 (`arXiv:2301.07078`) | `proceedings.mlr.press/v195` & arXiv | §3.3, randomized preprocessing & $d^{3/2} L/\varepsilon$ term |
| Portella & Harvey (2025) | COLT 2025, PMLR vol. 291, pp. 4640–4667 (`arXiv:2404.17714`) | `proceedings.mlr.press/v291` & arXiv | Tight covariance estimation lower bounds |
| Anderson, Bakshi, Majid & Tiegel (2025) | STOC 2025, pp. 2341–2349 | ETH Research Collection / ACM | Thm. 1.6, poly-time estimator with $d^2/\alpha^2$ + additive $L/\varepsilon$ |
| Brown & Zakynthinou (2025) | `arXiv:2502.18698v1` (Feb. 2025) | `arxiv.org/abs/2502.18698` | §§IV–VI, practical Tukey depth complexity ($n^{O(d^2)}$ / $nk^d$) |
| Bun, Ullman & Vadhan (2018) | *SIAM J. Comput.* vol. 47, no. 5, pp. 1888–1938 | SIAM / DBLP | Fingerprinting lower bounds for approximate DP |
| Steinke & Ullman (2016) | *J. Privacy Confidentiality* vol. 7, no. 2, pp. 3–22 | JPC / arXiv:1501.06095 | Separation between pure and approximate DP |
| Anderson (1955) | *Proc. Amer. Math. Soc.* vol. 6, no. 2, pp. 170–176 | AMS / PAMS bibliographic record | Anderson's inequality for symmetric unimodal densities |
| Borell (1974, 1975) | *Ark. Mat.* vol. 12, pp. 239–252; *Period. Math. Hungar.* vol. 6, pp. 111–136 | Springer bibliographic record | Log-concave measure characterization & Borell's lemma |
| Ball (1997) | *Flavors of Geometry*, MSRI Publ. vol. 31, pp. 1–58 | UChicago lecture notes PDF | Lemma 2.2, spherical cap bound $\exp(-ds^2/2)$ |
| Lovász & Vempala (2007) | *Random Struct. Algorithms* vol. 30, no. 3, pp. 307–358 | Wiley / bibliographic record | Isotropic log-concave geometry & tail bounds (general reference; Borell's lemma proved directly in Appendix~\ref{app:trace-doubling}) |

## Round-by-Round Review Log

### Round 1 (2026-12-14, Wave 19B Pass-1 Manuscript Drafter)
- **Mathematical correctness:** Synthesized and tightened the proofs from `attempts/private-gaussian-mean-unknown-covariance/` (all three attempts + `verify_private_gaussian_audit.py`), fixing four subtle technical details during drafting:
  1. Corrected the scale-mixture sensitivity constant in Lemma~\ref{lem:tail-cancel}(3) from $160/\kappa$ to $320/\kappa$ (reflecting $\psi(t) - \psi(0) \ge \kappa L/32$ and $L \ge 256/\kappa$), and proved Corollary~\ref{cor:gsm-doubling} showing every isotropic log-concave Gaussian scale mixture (including Gaussian and spherical Laplace in all dimensions $d \ge 1$) satisfies doubling with universal $\kappa = 1/5$ via Jensen's inequality on $Q_{\mathcal{N}}(x) \ge Q_{\mathcal{N}}(x/2)^5$ (replacing a loose $\kappa = 2^{-\gamma}$ claim that ignored marginalization in $d > 1$).
  2. Handled the $B_0 \asymp B'_0$ comparability condition rigorously across all log-concave laws when $T_L/L$ is $O(1)$ (e.g., small $d$ or spherical Laplace at $L > d$): in Theorem~\ref{thm:equivariant} Step~4 and Theorem~\ref{thm:nonequivariant}(a), split on $\eta_b \le 1/4$ vs. $\eta_b > 1/4$ (where the Bayes sampling bound $d/\alpha^2$ already dominates); in Theorem~\ref{thm:nonequivariant}(b), introduced fixed trace weight $K_0 = 500$ in $B_A = (\alpha^2 + K_0^2\tr C + \|u_A\|_2^2)^{1/2}$ so $B_A \ge \frac{1}{2} B'_A$ holds unconditionally for all $L \ge 640$ and $d \ge 4\lceil 4\log L\rceil$.
  3. Made Lemma~\ref{lem:radial-tail} completely self-contained at $d = 1$ (via Chebyshev + Borell's lemma giving $t_L \le L/(2\log 3) < 18 L$) and explicitly handled the compact-support boundary case $2r_* \ge B$ so $t_L \le 18\max(\sqrt{L}, L/\sqrt{d})$ holds for all $d \ge 1, L \ge 64$.
  4. Corrected a sign typo in the multivariate Cauchy log-density ratio of Proposition~\ref{prop:obstructions}(2) ($1 - \frac{\eta}{1+\eta} B(y)$ in the denominator of $f_{0,V}/f_{0,I_d}$), proved explicit $\BetaDist(1/2, d/2)$ tail bounds and monotonicity in $\eta$ to cover $\eta \ge 1$, giving the explicit bound $\eta \le 320\varepsilon/\min(d, L)$ for $d \ge 41, L \ge 320$.
- **Novelty & literature check:** Verified exact venues, volumes, and page numbers of all 23 references (correcting informal citations such as Brown et al. NeurIPS 2021 and Brown–Hopkins–Smith COLT 2023). Confirmed zero uncited `.bib` entries.
- **Standalone & Agentic T-IT formatting check:** Drafted strictly from `templates/PAPER_TEMPLATE.tex` with `IEEEtran`, `newtxtext`, no `amsthm`, no `\tableofcontents`, clean `\markboth`, `\thispagestyle{plain}`, `\hypersetup`, `% PAPER-DATE`, required `\thanks` scholarly metadata, honest Lean-pending disclosure, and verbatim Alphabet Inc. personal-capacity employer disclaimer in `\section*{Acknowledgment}`.
- **Issues identified & resolved:** Resolved all four mathematical edge cases above and unified Theorem~\ref{thm:nonequivariant} to standard Borel public seeds via Lemma~\ref{lem:good-seed}.

### Round 2 (2026-12-14, Independent Fresh-Context Adversarial Referee)
- **Independent line-by-line audit & Python verification:** Re-ran `attempts/private-gaussian-mean-unknown-covariance/code/verify_private_gaussian_audit.py` (all checks passed) and executed independent Python verification of every explicit constant and inequality across Proposition~\ref{prop:const-seed-equiv}, Lemmas~\ref{lem:good-seed}--\ref{lem:trace-control}, Corollary~\ref{cor:gsm-doubling}, Theorems~\ref{thm:equivariant}--\ref{thm:nonequivariant}, Proposition~\ref{prop:obstructions}, and Appendices~\ref{app:calculus}--\ref{app:shear-obstructions}:
  - **Verified intact:** Proposition~\ref{prop:const-seed-equiv} polar decomposition (including singular $V$) and covariance identification; Lemma~\ref{lem:good-seed} countable-algebra Carathéodory approximation, monotone convergence, and Markov tail bound; Lemma~\ref{lem:tail-cancel} five-line secant tail cancellation, swap-order preservation ($s' \le s'_{\mathrm{orig}}$), and scale-mixture constants ($320\varepsilon/(\kappa L)$, $64\varepsilon t_L/(\kappa L)$); Corollary~\ref{cor:gsm-doubling} Jensen direction on $Q_{\mathcal{N}}(x) \ge Q_{\mathcal{N}}(x/2)^5$ ($32 e^{-5/2}/\sqrt{2\pi} \approx 1.0479 > 1.04$, numerical minimum ratio $16.0$ on $[0, 20]$) and Gamma scale-mixture representation of spherical Laplace; Lemma~\ref{lem:radial-tail} radial mode bound ($r_* < 5.731\sqrt{d} < 6\sqrt{d}$), Ball's spherical cap inequality (checked numerically across $d \in \{2,3,5,10,50\}$), compact-support boundary $2r_* \ge B$, and $d = 1$ bound; Lemma~\ref{lem:trace-control} constants ($59.965 < 60$, $5614.96 < 5616$); Theorem~\ref{thm:equivariant} and Theorem~\ref{thm:nonequivariant}(a) $\eta_b > 1/4$ split (using explicit hypothesis $\alpha \in (0, 1]$), $\mathfrak{gl}_d(\mathbb{R})$ matrix calculus and dominated convergence, deterministic-release $q_0$ branch, and $(d-1) + \alpha^2/B_0^2 \ge d/62$ for all $d \ge 1$; Theorem~\ref{thm:nonequivariant}(b) $K_0 = 500$ scaling, shear inequality, PSD polarization, and block chaining; Proposition~\ref{prop:obstructions} Gronwall bound, block-count optimization, and multivariate Cauchy density ratio sign, $\BetaDist(1/2, d/2)$ tail lower bound, and $\eta$-monotonicity (verified numerically across $d \in \{41, 50, 100, 500\}$, $L \in \{320, 640, 2000\}$).
- **Substantive catches fixed directly in `main.tex`:**
  1. **False intermediate inequality in Bayes sampling bound (Appendix~\ref{app:calculus}):** The draft claimed $e^x - 1 \le x e^x$ yields $\frac{d}{\log(3e/2)}(3e/2)^{-2/d} > 0.32\,d$ ($d \ge 2$) and $> 0.12\,d$ ($d = 1$), whereas that relaxed lower bound evaluates to only $0.1745\,d$ ($d = 2$) and $0.0428\,d$ ($d = 1$). Replaced with the exact monotonicity argument for $x \mapsto \frac{x}{e^x - 1}$ on $(0,\infty)$, yielding $n\alpha^2 \ge \frac{8}{9e^2 - 4} > 0.127 > 0.12$ ($d = 1$) and $n\alpha^2/d \ge \frac{2}{3e - 2} > 0.324 > 0.32$ ($d \ge 2$).
  2. **False intermediate bound in Theorem~\ref{thm:nonequivariant}(b) $B_A$-comparability (Appendix~\ref{app:shear-obstructions}):** The draft wrote $\|\Delta u_A\|_2/B'_A \le \frac{64\varepsilon T_L}{L K_0}\sqrt{h'_A}$, which fails when $\tr C' \ll \alpha^2$ and $\|u'_A\|_2 < \sqrt{K_0^2 - 1}\,\alpha$. Corrected to use the true bound $K_0\sqrt{\tr C'_{AA}} \le B'_A \implies \|\Delta u_A\|_2/B'_A \le \frac{64\varepsilon T_L}{L K_0} < 1/4$ for $B_A \ge \frac{1}{2} B'_A$, and then $B_A \ge \frac{1}{2} B'_A \ge \frac{1}{2}\sqrt{\alpha^2 + \tr C'}$ (as $K_0 \ge 1$) to obtain $\|\Delta u_A\|_2/B_A \le 128\frac{\varepsilon T_L}{L}\sqrt{h'_A}$ cleanly in the $F - F'$ expansion (preserving all downstream constants unchanged).
  3. **Hypothesis mismatch on $L$ in Lemma~\ref{lem:tail-cancel}:** Section~\ref{sec:model} and Lemma~\ref{lem:radial-tail} invoked Lemma~\ref{lem:tail-cancel} for $L \ge 64$, whereas Lemma~\ref{lem:tail-cancel} stated $L \ge 128$ globally. Relaxed Lemma~\ref{lem:tail-cancel}(1) to $L \ge 64$ (verifying $4\int_{1/2}^\infty u e^{-8-14(u-1/2)}\,du < 10^{-4}$ so $t_L \ge 1/2$ still holds) while keeping $L \ge 128$ in Part~2 and $L \ge \max(128, 256/\kappa)$ in Part~3.
  4. **Singular $C$ gap in Anderson's theorem (Lemma~\ref{lem:trace-control}, Appendix~\ref{app:trace-doubling}):** Added the orthogonal decomposition $u = u_\parallel + u_\perp$ relative to $\mathrm{range}(C^{1/2})$ so $\{x : \|u_\parallel + C^{1/2} x\|_2 \le \alpha\} = K - x_0$ is genuinely a translate of $K$ even when $C \in \Spsd$ is singular.
  5. **Minor precision and citation cleanups:** Clarified the countable generating algebra in Lemma~\ref{lem:good-seed} (algebra generated by rational open boxes and $\{\bot\}$) and joint measurability of the event $\{r \in \mathcal{G}(D, D')\}$; avoided $\infty - \infty$ in Lemma~\ref{lem:tail-cancel}(3) when $(t+h)/S \ge B$; replaced the mismatched `\cite[Lemma~5.17]{LovaszVempala07}` pointer for Borell's lemma in Lemma~\ref{lem:radial-tail} with a direct reference to Appendix~\ref{app:trace-doubling} plus a general citation to~\cite{LovaszVempala07}; clarified the dominated-convergence justification for box-averaged boundary derivatives in Appendix~\ref{app:shear-obstructions}; and aligned `target_venue` to `"Note Preprint"` per §2.
- **Standalone, bibliography, and build verification:** Confirmed 23/23 BibTeX entries cited, zero uncited entries, zero forbidden repository/catalog leakage, abstract length 197 words ($\le 250$, single paragraph, no displayed math or `\ref`/`\cite`), valid `% PAPER-DATE` (`Draft of December~14, 2026`), and clean compilation with 0 errors, 0 undefined refs/cites, 0 hyperref warnings, and 0 overfull hboxes.
- **Remaining blocking issue:** Strictly §1.6 (machine-checked Lean 4 formalization of all numbered results is pending; `editorial_status` remains `major-update`).

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking (§1.6):** Lean 4 formalization is not yet complete; `editorial_status` must remain `major-update` until all numbered results are matched by kernel-verified Lean 4 declarations.
- **Scope limitation (non-blocking for a Note):** Results are restricted to public-seed single-perturbation log-concave mechanisms and do not resolve the unrestricted polynomial-time private Gaussian mean estimation question.

## Concrete Next Steps

1. Formalize Proposition~\ref{prop:const-seed-equiv}, Lemmas~\ref{lem:good-seed}--\ref{lem:trace-control}, Corollary~\ref{cor:gsm-doubling}, Theorems~\ref{thm:equivariant}--\ref{thm:nonequivariant}, and Proposition~\ref{prop:obstructions} in Lean 4, and update the Paper-to-Lean Verification Map with exact declaration names and `MATCH` verdicts.
2. Perform a Lean-correspondence check unfolding every backing Lean declaration against the stated theorems (§1.6).
3. Upon coordinator re-verification (`lake build`, `leanchecker`, `#print axioms`, `stamp_paper_dates.py`, `check_papers.py --compile`), update `\thanks`, Remark~\ref{rem:verification}, and `\section*{Acknowledgment}` to reflect Lean 4 verification and promote to `editorial_status: t-it-ready` with `paper_type: note`.
