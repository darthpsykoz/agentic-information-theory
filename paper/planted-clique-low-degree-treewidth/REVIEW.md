---
paper: planted-clique-low-degree-treewidth
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Pass-2 independent adversarial referee audit complete for this standalone Full-Paper Preprint establishing the exact O(1)-accurate fourth-order low-degree crossover D_* = c(a + ln a + kappa_0)^2 + kappa_1 ln a + O(1) with bounded transition window and strong-separation matching, plus the sharp 5 log_2 b treewidth moment-separation window with hub-graph optimality; seven mathematical/precision catches were fixed and all numerical tables and primary sources independently verified, while editorial status remains major-update strictly pending formal Lean 4 mechanization (§1.6 Lean Gate)."
next_steps: "Formalize all 14 numbered results (Theorems 1--2, Propositions 1--2, Lemmas 1--10) in Lean 4 under InfoTheory.PaperProofs, verify lake build, leanchecker, and standard-axiom checks, update the Paper-to-Lean map and Verification Remark, and promote to t-it-ready (paper_type: full-paper)."
tags: [planted-clique, low-degree-polynomials, treewidth, walsh-fourier, hypothesis-testing, information-computation-gap, statistical-inference]
---

# Peer Review & Editorial Ledger: `planted-clique-low-degree-treewidth`

## Editorial Verdict

- **Status:** **In review/revision** (`major-update`). Both Pass-1 drafting/hardening and an independent fresh-context Pass-2 adversarial referee audit (covering all 14 numbered results line by line, exact $O(1)$ discrete-Laplace verification of $D_*$, all outward-rounded numerical tables, primary-source bibliography, and clean `tectonic` compilation) are complete. Held at `major-update` strictly pending formal Lean~4 mechanization of all numbered results under the **§1.6 Lean 4 Formal Verification Gate**.
- **Preprint category:** **Full-Paper Preprint.** Contribution depth warrants a Full Paper rather than a Note: the manuscript builds a unified Walsh--Fourier and conditional planted-variance framework for relabeling-invariant subgraph-statistics blocks (Section~\ref{sec:blocks}) and resolves two distinct, high-impact structural phase transitions for sub-root planted clique---locating the low-degree polynomial crossover all the way to its exact $O(1)$ transition-window scale with strong-separation matching and exact geometric step ratio $\rho$ (Theorem~\ref{thm:degree}), and establishing the sharp leading-order treewidth threshold $b = \log_2(n/k^2)$ inside a $5\log_2 b$ window for arbitrary-degree statistics together with an intrinsic structural barrier for hub-graph constructions (Theorem~\ref{thm:treewidth} and Proposition~\ref{prop:hub-optimality}).
- **4-Axis *IEEE T-IT* Referee Scores (Round 2 — Independent Fresh-Context Adversarial Referee Audit):**
  - **Correctness & Rigor:** `3/5` *(analytically `5/5` after Pass-2 fixes: every one of the 14 numbered results was audited line by line; seven concrete proof/precision defects caught in Pass 2---including the $\phi'(x) = -x(3-x)/(1-x)^2$ algebraic typo, explicit floor-rounding term $-\beta/(2ca)$ in $\delta$, tightening~\eqref{eq:Lambda-regime} to $\Lambda = a + \ln a + \kappa_0 + o(1)$ with $\kappa_0 < 1$, the empty-supremum convention $\sup\emptyset := 0$ for $D=0, w=0$, the exact $5^{10} > 2^{23}$ margin for $a/v \ge (\ln 2)/4 + 1/20$, removing the redundant ceiling on the integer $w(w+1)/2$, and closing the $w \ll b$ case in Proposition~\ref{prop:hub-optimality}---were fixed directly in `main.tex`, and the exact $O(1)$ limit of $D_* - D^{(4)}(a)$ was independently confirmed via discrete Laplace asymptotics to 4 significant figures ($\approx 1.5101$ plus integer rounding); capped at `3/5` strictly under §1.6 because Lean~4 mechanization is pending).*
  - **Originality & Technical Novelty:** `5/5` (sharpening prior $o((\log n/\log\log n)^2)$ low-degree barriers all the way to an exact fourth-order $O(1)$-accurate formula with exact strong-separation matching via bijection-aligned R\'enyi-$2$ conditioning and strict vertex-profile concavity, alongside the first matching leading-order treewidth threshold for arbitrary-degree Walsh statistics and its hub-graph optimality barrier).
  - **Significance & Scope:** `4/5` (resolves the sharp moment-separation phase transitions for two central restricted-algorithm hierarchies on the canonical planted clique problem, calibrating both the low-degree method and bounded-treewidth subgraph-counting hierarchies in the sub-root regime).
  - **Clarity, Conciseness & Exposition:** `4/5` (quantitative Section~\ref{sec:intro} positioning with Table~\ref{tab:prior-art}, clean modular proof architecture, routine entropy and Stirling/tail lemmas deferred to Appendices~\ref{app:entropy}--\ref{app:stirling}, zero repository leakage, single-paragraph abstract of 221 words, and clean compilation with 0 errors and 0 overfull hboxes).
- **Standalone compliance:** Zero codebase, catalog, internal Lean-path, or agent-log leakage verified in `main.tex` and `references.bib`; single-paragraph abstract (no displayed math, refs, or citations); zero uncited BibTeX entries (`17/17` cited).
- **Build check:** `python3 scripts/check_papers.py --compile planted-clique-low-degree-treewidth --strict-bib` — 0 errors, 0 warnings, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press three substantial objections against this manuscript:

1. **Lean 4 formalization pending (strictly blocking under §1.6).** All 14 numbered results (Theorems~1--2, Propositions~1--2, Lemmas~1--10) currently carry status `NONE` in the Paper-to-Lean map below. Under §1.6, the preprint cannot be validated as `t-it-ready` until kernel-verified Lean~4 proofs pass `lake build`, `leanchecker`, and standard-axiom checks.
2. **Moment separation vs.\ unconditional computational hardness.** Both Theorem~\ref{thm:degree} and Theorem~\ref{thm:treewidth} analyze the two-sided moment-separation ratio $R(\cF)$ rather than arbitrary polynomial-time tests or even arbitrary thresholded low-degree functions (which can be distorted by rare extreme outliers). Moreover, the positive sides of both theorems require quasi-polynomial evaluation time $n^{\Theta(\log n)}$ ($D_* \sim c a^2 = \Theta((\log n)^2)$ and $w \sim b = \Theta(\log n)$), leaving the Planted Clique Hypothesis itself completely open.
3. **Remaining $5\log_2 b$ gap in the treewidth threshold and fixed-size vs.\ binomial model.** Unlike Theorem~\ref{thm:degree}, which pins down $D_*$ to $O(1)$, Theorem~\ref{thm:treewidth} leaves a $5\log_2 b$ gap between the lower bound $b - \log_2 b - \omega(1)$ and upper bound $b + 4\log_2 b + \omega(1)$. Furthermore, the analysis fixes $q = 1/2$ and fixed-size planting $|K| = k$ rather than general $G(n, q)$ or i.i.d.\ Bernoulli planting.

**Editorial Assessment:** Objection~1 is strictly blocking under §1.6 and justifies holding at `major-update`. The Pass-2 fresh-context adversarial referee audit has now been completed with all identified mathematical/precision defects resolved. Objections~2 and~3 reflect inherent, transparently stated scope boundaries of the low-degree and treewidth frameworks and do not diminish the manuscript's Full-Paper depth once Lean~4 formal verification is completed.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

All Lean~4 formalization is deferred to the subsequent mechanization phase. Every numbered result in `main.tex` (14 in total: Lemmas~1--10, Propositions~1--2, Theorems~1--2) is marked `NONE` pending kernel-verified Lean~4 proofs.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma~\ref{lem:chebyshev} (Chebyshev midpoint test, total error $\le 8/r(f)$) | Pending (Lean phase deferred) | `NONE` |
| Lemma~\ref{lem:block-W} (Planted character mean $\binom{k}{v}/\binom{n}{v}$ and non-asymptotic block mass bounds) | Pending (Lean phase deferred) | `NONE` |
| Proposition~\ref{prop:variance} (Exact conditional planted-variance decomposition $\Var_{\PP}(F_{\cB}) = \sum_{r=1}^v V_r$ and dual ratio bounds) | Pending (Lean phase deferred) | `NONE` |
| Lemma~\ref{lem:combine} (Inverse-variance block combination via Minkowski's inequality) | Pending (Lean phase deferred) | `NONE` |
| Lemma~\ref{lem:entropy} (Unique maximizer $p_* \in (1/5, 1/4)$, identities~\eqref{eq:pstar-identities}, and exact integer-certified entropy inequalities~\eqref{eq:entropy-ineqs}) | Pending (Lean phase deferred); 60-digit constants and all 4 exact integer certificates verified in `paper/planted-clique-low-degree-treewidth/code/verify_constants.py` | `NONE` |
| Theorem~\ref{thm:degree} (Sharp low-degree crossover $D_* = c(a + \ln a + \kappa_0)^2 + \kappa_1\ln a + O(1)$, step ratio $\rho$, $R_D = (1+o(1))S_D$, bounded $O(1)$ window) | Pending (Lean phase deferred); finite-$a$ crossings ($a \in \{20, 40, 80, 160, 320, 640\}$) and step ratios verified in `code/verify_constants.py` | `NONE` |
| Lemma~\ref{lem:tw-count} (Labeled bounded-treewidth graph count $N(v, w) \le v![4(w+1)2^w]^v$) | Pending (Lean phase deferred) | `NONE` |
| Lemma~\ref{lem:hub-block} (Minimal $w$-hub block on $v = w(w+1)/2$ vertices: treewidth $\le w$, hub identifiability, $m(v) - m(t) \ge r(w-1)$, $q_r$ bound) | Pending (Lean phase deferred); increment bounds verified in `code/verify_constants.py` | `NONE` |
| Theorem~\ref{thm:treewidth} (Sharp treewidth moment-separation threshold: $R = o(1)$ for $w \le b - \log_2 b - \omega(1)$ and $R \to \infty$ for $w \ge b + 4\log_2 b + \omega(1)$) | Pending (Lean phase deferred) | `NONE` |
| Proposition~\ref{prop:hub-optimality} (Intrinsic $v = \Theta(w^2)$ barrier $\Lambda_{\mathrm{hub}}(v, w) \ge (\frac{e\ln 2}{4} w(w+1))^2 2^{b-w}$ in hub-graph constructions) | Pending (Lean phase deferred); verified numerically in `code/verify_constants.py` | `NONE` |
| Lemma~\ref{lem:isolation} (Isolation probability lower bound $B_{v,j} \ge (1 - v(1-p)^{v-1})\binom{M_v}{j}$) | Pending (Lean phase deferred) | `NONE` |
| Lemma~\ref{lem:envelope} (Universal $\min(x, 1/2)$ entropy envelope for $M_v h(p)$) | Pending (Lean phase deferred) | `NONE` |
| Lemma~\ref{lem:stirling} (Robbins--Stirling two-sided binomial and factorial bounds) | Pending (Lean phase deferred) | `NONE` |
| Lemma~\ref{lem:cum-count} (Uniform cumulative binomial count $(1+o(1))\binom{M_v}{D}\frac{1-x}{1-2x}$) | Pending (Lean phase deferred) | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Jerrum (1992) | Published bibliographic record (*Random Struct. Algor.*, vol. 3, no. 4, pp. 347--359, 1992) | Duke / Wiley metadata (verified Pass 1) | Problem formulation and Metropolis lower bound for planted clique. |
| Ku\v{c}era (1995) | Published bibliographic record (*Discrete Appl. Math.*, vol. 57, no. 2--3, pp. 193--212, 1995) | Charles Univ. / Elsevier metadata (verified Pass 1) | Co-introduction of the planted clique model. |
| Bollob\'as--Erd\H{o}s (1976) | Published bibliographic record (*Math. Proc. Cambridge Philos. Soc.*, vol. 80, no. 3, pp. 419--427, Nov. 1976) | Cambridge / Semantic Scholar metadata (verified Pass 1) | Clique number $2\log_2 n$ concentration of $G(n, 1/2)$. |
| Alon--Krivelevich--Sudakov (1998) | Published bibliographic record (*Random Struct. Algor.*, vol. 13, no. 3--4, pp. 457--466, 1998) | TAU / Wiley metadata (verified Pass 1) | Spectral $\Omega(\sqrt{n})$ planted clique recovery algorithm. |
| Deshpande--Montanari (2015) | Published bibliographic record (*Found. Comput. Math.*, vol. 15, no. 4, pp. 1069--1128, Aug. 2015) | `https://doi.org/10.1007/s10208-014-9215-y` (verified Pass 1) | Nearly linear-time AMP algorithm down to $\sqrt{n/e}$. |
| Feldman--Grigorescu--Reyzin--Vempala--Xiao (2017) | Published bibliographic record (*J. ACM*, vol. 64, no. 2, Art. 8, pp. 8:1--8:37, Apr. 2017) | DBLP / Dagstuhl metadata (verified Pass 1) | Statistical query lower bound for planted clique. |
| Hopkins--Steurer (2017) | Published FOCS 2017 record (*Proc. 58th IEEE FOCS*, pp. 379--390, Oct. 2017) | IEEE Computer Society metadata (verified Pass 1) | Foundational low-degree method for high-dimensional Bayesian inference. |
| Hopkins (2018) | Ph.D. dissertation (Cornell Univ., Aug. 2018) | `https://hdl.handle.net/1813/59618` (verified Pass 1) | Low-degree likelihood ratio and pseudocalibration framework for planted clique. |
| Barak--Hopkins--Kelner--Kothari--Moitra--Potechin (2019) | Published bibliographic record (*SIAM J. Comput.*, vol. 48, no. 2, pp. 687--735, 2019) | BibBase / SIAM metadata (verified Pass 1) | Degree-$d$ SoS lower bound for $k \ll n^{1/2 - O(d/\log n)}$. |
| Brennan--Bresler (2020) | Published COLT 2020 record (*PMLR*, vol. 125, pp. 648--847, Jul. 2020) | `https://proceedings.mlr.press/v125/` (verified Pass 1) | Average-case reductions from the Planted Clique Hypothesis. |
| Kunisky--Wein--Bandeira (2022) | Published Springer chapter (*Springer Proc. Math. Stat.*, vol. 385, pp. 1--50, 2022; `arXiv:1907.11636`) | `https://arxiv.org/abs/1907.11636` (verified Pass 1) | Low-degree likelihood ratio survey and planted clique null-variance bounds. |
| Schramm--Wein (2022) | Published bibliographic record (*Ann. Stat.*, vol. 50, no. 3, pp. 1833--1858, Jun. 2022) | arXiv / IMS metadata (verified Pass 1) | Low-degree polynomial barriers for estimation. |
| Mardia--Verchand--Wein (2024) | Published COLT 2024 record (*PMLR*, vol. 247, pp. 3798--3822, Jul. 2024) | `https://proceedings.mlr.press/v247/` (verified Pass 1) | Low-degree phase transitions for sublinear-time planted clique detection. |
| Wein (2025) | arXiv preprint (`arXiv:2506.10748`, Jun. 2025) | `https://arxiv.org/abs/2506.10748` (verified Pass 1) | Theorem~3.7 low-degree planted clique lower bound $D = o((\log n / \log\log n)^2)$. |
| Kunisky--Mao (2026) | arXiv preprint (`arXiv:2609.24780`, Sep. 2026) | `https://arxiv.org/abs/2609.24780` (verified Pass 1) | Fixed-treewidth signed subgraph-count hierarchy running in $n^{w+1+o(1)}$ time at $k = \lambda\sqrt{n}$. |
| Bodlaender (1998) | Published bibliographic record (*Theor. Comput. Sci.*, vol. 209, no. 1--2, pp. 1--45, Dec. 1998) | Utrecht / Elsevier metadata (verified Pass 1) | Tree decomposition and chordal-completion elimination characterization of treewidth. |
| Robbins (1955) | Published bibliographic record (*Amer. Math. Monthly*, vol. 62, no. 1, pp. 26--29, Jan. 1955) | USC / MAA metadata (verified Pass 1) | Explicit two-sided Stirling remainder $e^{1/(12m+1)} \le m!/(\sqrt{2\pi m}(m/e)^m) \le e^{1/(12m)}$. |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass-1 Drafting, Mathematical Hardening & Self-Audit)
- **Mathematical synthesis & sharpenings beyond prior notes:**
  1. Upgraded the low-degree crossover expansion from $D_* = c(a + \ln a + \kappa_0)^2 + O(\ln a)$ to the **exact fourth-order $O(1)$-accurate formula** $D_* = c(a + \ln a + \kappa_0)^2 + \kappa_1\ln a + O(1)$ with $\kappa_1 = c(2 + \frac{3}{2}h(p_*)) \approx 4.4716423037$, proved cleanly via the universal $\min(x, 1/2)$ entropy envelope (Lemma~\ref{lem:envelope}) and uniform strict concavity $\Psi''(v) < -1/5$ across the local vertex neighborhood (Section~\ref{sec:deg-part1}).
  2. Tightened cross-block planted-variance control in Lemma~\ref{lem:combine} via Minkowski's inequality so no orthogonality assumption between wholly external and mixed characters across blocks is needed.
  3. Made the large-$w$ truncation in Theorem~\ref{thm:treewidth}(2) explicit via $\psi(n) = \min(\omega(1), \log_2 b)$ and subspace monotonicity $R(\cT_w) \ge R(\cT_{w_0})$ so $v^2/k = o(1)$ holds unconditionally for arbitrarily large $w(n)$.
  4. Proved Proposition~\ref{prop:hub-optimality}, establishing rigorously that $\Lambda_{\mathrm{hub}}(v, w) \ge (\frac{e\ln 2}{4} w(w+1))^2 2^{b-w}$ for every $v \ge w$, so $v = \Theta(w^2)$ and the $+4\log_2 b$ overhead are strictly unimprovable within the $w$-hub architecture.
  5. Replaced all floating-point checks of structural inequalities with four one-line exact integer certificates ($4^6 > 5^5$, $3^5 < 4^4$, $5^{10} > 2^{21}$, $27 \cdot 15625^2 > 256 \cdot 4913^2$) and corrected the 7th decimal digit of $\kappa_0$ (`0.4241283514...`, certified via 60-digit bisection in `code/verify_constants.py`).
- **Literature & standalone compliance:** Verified all 17 BibTeX entries against primary bibliographic records (`17/17` cited, 0 uncited); confirmed zero codebase/catalog leakage, proper `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, valid `% PAPER-DATE` (`Draft of December~13, 2026`), required `\thanks` scholarly metadata, and verbatim Alphabet Inc.\ disclaimer in `\section*{Acknowledgment}`.
- **Compilation & lint check:** Verified `python3 scripts/check_papers.py --compile planted-clique-low-degree-treewidth --strict-bib` exits 0 with 0 errors, 0 warnings, and 0 overfull hboxes.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Line-by-line mathematical audit (all 14 results: Lemmas~1--10, Propositions~1--2, Theorems~1--2, Appendices~A--B):**
  - Independently verified the exact fourth-order $O(1)$ expansion $D_* = c(a + \ln a + \kappa_0)^2 + \kappa_1\ln a + O(1)$ with $\kappa_1 = c(2 + \frac{3}{2}h(p_*))$: confirmed that $\Psi''(v_0) = -\ln(1 - p_*) - \frac{2p_*}{1 - p_*} \approx -0.360339 = -\Theta(1)$ (so the discrete sum over $v$ has width $O(1)$ rather than $\Theta(\sqrt{a})$, contributing $O(1)$ rather than $+\frac{1}{2}\ln a$), that $-v_0\ln\Lambda$ contributes $-\frac{2}{h(p_*)}\ln a$ while Robbins--Stirling contributes $-\frac{3}{2}\ln a$, and that the theoretical discrete-Laplace constant predicts $D_* - D^{(4)}(a) \approx 1.5101 + [0, 1)$, matching direct evaluation up to $a = 2560$ (`D_interp - D4 = +1.5734` and decreasing smoothly toward `+1.5101`).
  - **Seven concrete catches fixed directly in `main.tex`, `README.md`, and `code/verify_constants.py`:**
    1. *Algebraic typo in $\Psi''(v) < -x$ proof (Section~\ref{sec:deg-part1}):* Fixed $\phi'(x) = \frac{1}{1-x} - \frac{2}{(1-x)^2} + 1 = -\frac{x(3 - x)}{(1 - x)^2} < 0$ (previously miswritten with $2 - x$ in the numerator; strict negativity and $\Psi''(v) < -1/5$ still hold).
    2. *Floor-rounding error in $\delta$ (Section~\ref{sec:deg-part1}, eq.~\eqref{eq:Lambda-delta}):* Explicitly tracked $\beta := c(a + \ln a + \kappa_0)^2 + \kappa_1\ln a + \theta - D \in [0, 1)$ in $\delta = \frac{\kappa_1\ln a + \theta - \beta}{2ca} + O_\theta((\ln a)^2/a^2)$, since $-\beta/(2ca) = \Theta(1/a)$ shifts $\Psi(v_0)$ by $-\beta\ln\rho = O(1)$ (bounded independently of $\theta$) rather than $o(1)$.
    3. *Quantifier mismatch in tail regime~\eqref{eq:Lambda-regime}:* Tightened~\eqref{eq:Lambda-regime} from $\Lambda = a + \ln a + O(1)$ to $\Lambda = a + \ln a + \kappa_0 + o(1)$ and proved $\kappa_0 < 1$ analytically from $h(p_*) \in (1/2, \ln 2)$, making the large-$v$ bound $\Lambda - a + 1 \le \ln a + 2$ logically airtight.
    4. *Empty-supremum convention at $D = 0, w = 0$ (Section~\ref{sec:intro}):* Added the explicit convention $\sup\emptyset := 0$ for~\eqref{eq:R-intro}--\eqref{eq:S-intro} (and noted $\Var_{\QQ}(f) > 0$ for all $f \notin \mathbb{R}\1$), covering $\cF_0 = \cT_0 = \mathbb{R}\1$.
    5. *Uncertified $+0.10$ margin attributed to Lemma~\ref{lem:entropy} (Section~\ref{sec:deg-part3}):* Replaced the unproved $+0.10$ claim with the exact integer certificate $5^{10} = 9{,}765{,}625 > 8{,}388{,}608 = 2^{23}$, which proves $\frac{h(p_*)}{2} - \frac{\ln 2}{4} > \frac{h(1/5)}{2} - \frac{\ln 2}{4} = \frac{1}{20}\ln\frac{5^{10}}{2^{21}} > \frac{\ln 4}{20} > \frac{1}{20}$ unconditionally.
    6. *Redundant ceiling on $w(w+1)/2$:* Simplified $\lceil w(w+1)/2 \rceil$ to the exact integer $v = w(w+1)/2$ across `main.tex`, `README.md`, `REVIEW.md`, and `code/verify_constants.py` (noting exact equality $m(v)/v = w - 1$).
    7. *Domain & boundary polish:* Clarified $2 \le v \le n$ in Lemma~\ref{lem:block-W}, finite index set and $2 \le v_i \le k$ in Lemma~\ref{lem:combine}, integer sequence $w = w(n) \ge 0$ in Theorem~\ref{thm:treewidth}, closed the $w \ll b$ loophole in Proposition~\ref{prop:hub-optimality} (observing $w \ge 1 \implies \Lambda_{\mathrm{hub}}(v, w) = \Omega(2^{b-w})$ forces $w > b$ and hence $w^4 > b^4$), and upgraded `code/verify_constants.py` to true two-endpoint interval certification across $[p_{\mathrm{lo}}, p_{\mathrm{hi}}]$ and exact complement summation for $D \ge M_v/2$.
- **Independent numerical & primary-source verification:** Independently re-verified all 8 certified 10-digit outward-rounded intervals in Table~\ref{tab:constants} across both bisection endpoints and all 6 rows of Table~\ref{tab:finite-a} with full summation from $v = 2$ (zero digit discrepancies). Independently spot-checked primary bibliographic metadata for all 17 references via web search (`arXiv:2506.10748`, `arXiv:2609.24780`, Barak et al. 2019, Kunisky--Wein--Bandeira 2022, Mardia--Verchand--Wein 2024, Schramm--Wein 2022, Brennan--Bresler 2020, Feldman et al. 2017, Hopkins--Steurer 2017, Hopkins 2018, Deshpande--Montanari 2015, Alon--Krivelevich--Sudakov 1998, Bodlaender 1998, Kucera 1995, Jerrum 1992, Bollobas--Erdos 1976, Robbins 1955): all authors, titles, venues, volumes, pages, and years verified, `17/17` cited, zero uncited entries.
- **Standards & compilation check:** Re-ran `python3 paper/planted-clique-low-degree-treewidth/code/verify_constants.py`, `python3 scripts/check_papers.py --compile planted-clique-low-degree-treewidth --strict-bib`, and `python3 scripts/stamp_paper_dates.py --check`: all pass with 0 errors, 0 undefined refs/citations, 0 bookmark warnings, and 0 overfull hboxes.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for validation (§1.6 Lean Gate):** Formal Lean~4 mechanization of all 14 numbered results is pending.
- **Mathematical scope boundaries (documented in Section~\ref{sec:conclusion}):** The treewidth threshold retains a $5\log_2 b$ transition window; the analysis treats $q = 1/2$ fixed-size planting; and moment-separation lower bounds do not resolve the unconditional Planted Clique Hypothesis.

## Concrete Next Steps

1. Formalize Lemmas~1--10, Propositions~1--2, and Theorems~1--2 in Lean~4 under `lean/InfoTheory/PaperProofs/`, pass `lake build`, `lake env leanchecker`, and standard-axiom verification, update the Paper-to-Lean map and Verification Remark, and promote to `t-it-ready` (`paper_type: full-paper`).
