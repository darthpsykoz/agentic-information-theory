---
paper: entropy-estimation-minimax-constant
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Passed independent fresh-context Round-2 adversarial mathematical, expository, numerical, and bibliography review as a flagship Full-Paper Preprint resolving the exact leading minimax constant for bias-dominated Shannon entropy estimation via Laguerre-Bessel spectral duality and Bernstein's approximation constant (0.226884 < C(infty) < 0.227329); held at major-update solely pending Lean 4 formalization of the analytic theorems per §1.6."
next_steps: "1. Formalize the analytic results (Theorems 1-2, Corollary 1, Propositions 1-2, Lemmas 1-8) in Lean 4 and pass kernel verification (lake build, leanchecker, standard-axiom checks). 2. Run a coordinator Lean-correspondence check and promote from major-update to t-it-ready (Full-Paper Preprint)."
tags: [entropy-estimation, minimax-risk, sharp-constant, laguerre-polynomials, bessel-functions, bernstein-constant, large-alphabet]
---

# Peer Review & Editorial Ledger: `entropy-estimation-minimax-constant`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, `target_venue: "Full-Paper Preprint"`).
- **Preprint category:** `Full-Paper Preprint`. Contribution depth justification (independent of page count):
  - Resolves a major open problem posed explicitly by Valiant--Valiant (2011), Jiao--Venkat--Han--Weissman (2015), and Wu--Yang (2016): the exact leading minimax constant for large-alphabet Shannon entropy estimation across the entire strictly bias-dominated regime $n \gtrsim S/\ln S$, $n (\ln S)^4 / S^2 \to 0$.
  - Introduces a reusable Laguerre--Bessel spectral duality framework that aligns the achievability and converse spectral cutoffs at the exact same threshold $t = 1$, overcoming the fundamental degree-versus-interval decoupling barrier of classical polynomial approximation methods.
  - Exposes the exact $\ln n / \ln S \in [1,2]$ scaling phenomenon across the bias-dominated regime (showing there is no unconditional single limit without fixing $\ln n / \ln S$, with exact range $[C(\infty), 2C(\infty)]$ when $n\ln S / S \to \infty$).
  - Establishes an exact nonasymptotic two-sided Bernstein sandwich $d^2 E_d \le C(\infty) \le (d+1)^2 E_d + \frac{1}{2d(d+2)}$ via a Fejér-weighted periodization and pushforward argument, identifying $C(\infty) = \lim_{d\to\infty} d^2 E_d(x\ln x, [0,1])$ and certifying $0.226884 < C(\infty) < 0.227329$ in exact integer arithmetic.
- **4-Axis *IEEE T-IT* Referee Scores (Round 2, independent fresh-context adversarial pass):**
  - **Correctness & Rigor:** `4/5` (every theorem, proposition, lemma, corollary, proof step, constant, factor of $d$, and outward-rounded inequality was re-derived and audited line by line with zero mathematical gaps; Theorem 3's exact integer-arithmetic script was independently executed and audited against Appendix C with exit 0; held below `5/5` strictly by the §1.6 Lean 4 formalization gate until the analytic theorems are machine-checked in Lean 4).
  - **Originality & Technical Novelty:** `5/5`. Exact $t = 1$ spectral cutoff matching via Laguerre--Bessel duality, the Bargmann--Fock proof of Szegő's bound paired with the fourfold Laguerre ODE integration by parts and heavy polynomial tail for $\chi^2 = o(1/S)$ at every $b > 1$, the complete $\ln n / \ln S \in [1,2]$ phase characterization, and the nonasymptotic Fejér-weighted Bernstein sandwich are deeply original and non-incremental.
  - **Significance & Scope:** `5/5`. Completely determines the sharp leading minimax constant for a flagship statistical information theory benchmark across the entire strictly bias-dominated regime and establishes an exact bridge to Bernstein's classical approximation constant for $x\ln x$.
  - **Clarity, Conciseness & Exposition:** `4.5/5`. Clear Section I quantitative positioning and Table I, transparent proof roadmap, self-contained proofs with routine mollification, effective computability, and integer-arithmetic budgets properly placed in Appendices A--C, zero repository leakage, and clean IEEEtran compilation (minor non-blocking room to add a finite-$a$ numerical plot or table for $C(a)$ in a future revision).
- **Standalone compliance:** Zero codebase/catalog leakage verified manually and via `scripts/check_papers.py`.
- **Build check:** `python3 scripts/check_papers.py --compile entropy-estimation-minimax-constant --strict-bib` — 0 errors, 0 warnings, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 overfull hboxes for `entropy-estimation-minimax-constant`; `python3 scripts/stamp_paper_dates.py --check` passed (exit 0).

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **Blocking Lean 4 formalization gate (§1.6) for deep real/Fourier/special-function analysis:** Under Manuscript Standards §1.6, promotion to `t-it-ready` (`Verified Full-Paper Preprint`) requires every numbered theorem, proposition, lemma, and corollary to match a kernel-verified Lean 4 declaration (or be an explicitly certified finite computation). Currently, only Theorem 3 clears the gate (`NUMERIC` via `attempts/entropy-estimation-minimax-constant/code/entropy_constant.py`), while Theorems 1--2, Corollary 1, Propositions 1--2, and Lemmas 1--8 remain `NONE`. Formalizing Bessel/Laguerre special functions, Bargmann--Fock isometries, 2D radial Fourier mollification, Hahn--Banach duality on $(C_0([0,\infty)), \|\cdot\|_a)$, and Poissonization/multinomial shuffling in Lean 4/Mathlib is a substantial engineering effort.
   - *Disposition of objection:* **Binding for validation (hence retained at `editorial_status: major-update`), not a flaw in the mathematics.** Remark 1, `\thanks`, and the Acknowledgment disclose the exact verification scope honestly with zero overclaiming.
2. **Unresolved boundary scaling $n \asymp S^2 / (\ln S)^4$ and non-closed-form finite-budget $C(a)$:** A demanding *IEEE T-IT* referee could object that (i) the critical bias--variance balance regime $n (\ln S)^4 / S^2 \to \gamma \in (0,\infty)$ is left open, (ii) $C(a)$ for finite $a \in (0,\infty)$ is characterized variationally and shown effectively computable (Proposition 1) without explicit numerical values or structural characterization of extremizers, and (iii) the result applies to Shannon entropy under quadratic loss rather than general additive functionals or Rényi entropies.
   - *Why not fatal:* The core open problem since Valiant--Valiant (2011), Jiao et al. (2015), and Wu--Yang (2016) asks specifically for the sharp leading minimax constant in the bias-dominated regime $n \gtrsim S/\ln S$, $n (\ln S)^4 / S^2 \to 0$, which Theorem 1 and Corollary 1 resolve completely and unconditionally (including the sub-threshold extension $a_S \to 0$ and the exact $\ln n / \ln S$ phase factor). Moreover, proving $C(\infty) = \lim_{d\to\infty} d^2 E_d(x\ln x, [0,1])$ explains structurally why no elementary closed form is expected (just as for Bernstein's classical constant $\beta \approx 0.280169\dots$ for $|x|$), making variational characterization plus certified bounds the strongest exact answer possible.
3. **Overlap with existing Laguerre mixed-Poisson and Bernstein-constant literature:** Comte and Genon-Catalot (2015) previously studied Laguerre projection estimators for mixed Poisson densities, and Bernstein (1938, 1946), Lubinsky (2007), Ganzburg (2008), and Revers (2013) developed general Bernstein-constant limit theorems connecting polynomial approximation on $[-1,1]$ to entire functions on $\R$.
   - *Why not fatal:* Neither Comte--Genon-Catalot (2015) nor the polynomial-approximation entropy papers (Wu--Yang 2016; Jiao et al. 2015) establish a matched-cutoff minimax duality for Shannon entropy or connect its sharp constant to $d^2 E_d(x\ln x, [0,1])$. Furthermore, Theorem 2's nonasymptotic two-sided Fejér-weighted sandwich $d^2 E_d \le C(\infty) \le (d+1)^2 E_d + \frac{1}{2d(d+2)}$ is completely self-contained and directly yields the certified finite-$d$ bracket of Theorem 3 without invoking asymptotic Bernstein-constant theorems. All prior literature is accurately cited and quantitatively positioned in Section I and Table I.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem 1 (Exact minimax asymptotic in bias-dominated regime) | Pending Lean 4 formalization | `NONE` |
| Corollary 1 (Exact $\liminf$, $\limsup$, and scaling regimes) | Pending Lean 4 formalization | `NONE` |
| Theorem 2 (Bernstein sandwich $d^2 E_d \le C(\infty) \le (d+1)^2 E_d + \frac{1}{2d(d+2)}$) | Pending Lean 4 formalization | `NONE` |
| Theorem 3 (Certified bracket $0.226884 < C(\infty) < 0.227329$) | `attempts/entropy-estimation-minimax-constant/code/entropy_constant.py` (exact Python `int`/`Fraction`, $d=1024$, $Q=10^{36}$, re-verified Round 2, exit 0) | `NUMERIC` |
| Proposition 1 (Effective computability of $C(a)$) | Pending Lean 4 formalization | `NONE` |
| Proposition 2 (Hahn--Banach spectral duality) | Pending Lean 4 formalization | `NONE` |
| Lemma 1 (Regularity and global Taylor bound for $J, B$) | Pending Lean 4 formalization | `NONE` |
| Lemma 2 (Smooth compactly supported spectral witnesses) | Pending Lean 4 formalization | `NONE` |
| Lemma 3 (Bessel--entropy kernel identity & properties of $C(a)$) | Pending Lean 4 formalization | `NONE` |
| Lemma 4 (Laguerre--Bessel unbiasedness & Szegő bound) | Pending Lean 4 formalization | `NONE` |
| Lemma 5 (Variance of Laguerre-projected estimator) | Pending Lean 4 formalization | `NONE` |
| Lemma 6 (Hankel inversion & Laguerre--Poisson discrepancy) | Pending Lean 4 formalization | `NONE` |
| Lemma 7 (Laguerre ODE tail bound & $\chi^2$-indistinguishability) | Pending Lean 4 formalization | `NONE` |
| Lemma 8 (One-dimensional cosine-gap identity via Fubini) | Pending Lean 4 formalization | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Wu & Yang (2016) | arXiv:1407.0381v3; published *IEEE Trans. Inf. Theory*, vol. 62, no. 6, pp. 3702--3720, Jun. 2016 (DOI `10.1109/TIT.2016.2548468`); re-verified Round 2 | `https://arxiv.org/pdf/1407.0381` | Thm. 1, Secs. 3--4 (minimax rate $\Theta((S/(n\ln S))^2 + (\ln^2 S)/n)$ and decoupled degree/interval polynomial approximation) |
| Jiao, Venkat, Han & Weissman (2015) | Published *IEEE Trans. Inf. Theory*, vol. 61, no. 5, pp. 2835--2885, May 2015 (PMC open-access copy) | `https://pmc.ncbi.nlm.nih.gov/articles/PMC5786426/` | Minimax quadratic risk for Shannon entropy via polynomial/bias-corrected estimators |
| Valiant & Valiant (2011, 2017) | STOC 2011 pp. 685--694; *J. ACM* vol. 64, no. 6, art. 37, Nov. 2017 (bibliographic record + arXiv preprint metadata) | `https://arxiv.org/abs/1011.5844` | Sample complexity $\Theta(S/\ln S)$ for entropy estimation |
| Paninski (2003) | Published *Neural Comput.*, vol. 15, no. 6, pp. 1191--1253, Jun. 2003 (metadata & author copy verified via web index) | Semantic Scholar / Columbia author copy | Sublinear consistency $n = o(S)$ via polynomial approximation |
| Comte & Genon-Catalot (2015) | Published *Electron. J. Statist.*, vol. 9, no. 1, pp. 1113--1149, 2015 | `https://helios2.mi.parisdescartes.fr/~comte/EJS1028.pdf` | Laguerre projection estimators for mixed Poisson models (no sharp entropy minimax duality) |
| Bernstein (1938, 1946) | Bibliographic records (*Izv. Akad. Nauk SSSR Ser. Mat.* 2(2):169--190, 1938; *Dokl. Akad. Nauk SSSR* 54:479--482, 1946); re-verified Round 2 via open arXiv citations | Math-Net.Ru / arXiv survey citations | Historical origin of Bernstein constants and entire-function limit theorems (cited for context only; Theorem 2 is proved self-contained) |
| Lubinsky (2007); Ganzburg (2008); Revers (2013) | Bibliographic records (*Constr. Approx.* 25(3):303--366, DOI `10.1007/s00365-005-0626-5`; *Mem. AMS* 192(897), ISBN `978-0-8218-4063-4`; *J. Approx. Theory* 165:70--82, DOI `10.1016/j.jat.2012.09.005`); re-verified Round 2 | Publisher / open-access index metadata | Context on Bernstein-type constants and limit theorems (no results relied upon inside proofs) |
| Szegő (1975) | *Orthogonal Polynomials*, 4th ed., AMS Colloq. Publ., vol. 23, 1975 | Standard monograph metadata | Classical Laguerre bound $|L_k(u)| \le e^{u/2}$ and Laguerre ODE (both re-proved self-contained in Lemmas 4 and 7) |
| Acharya, Orlitsky, Suresh & Tyagi (2017) | Published *IEEE Trans. Inf. Theory*, vol. 63, no. 1, pp. 38--56, Jan. 2017 | Bibliographic metadata | Cited in Section I & VIII for Rényi entropy open-problem context only |

## Round-by-Round Review Log

### Round 1 (2026-12-12, drafting pass incorporating line-by-line audit repairs)
- **Mathematical correctness:** Built directly from the audited solution in `attempts/entropy-estimation-minimax-constant/2026-12-12-codex-scheduled.md` and the adversarial line-by-line audit in `attempts/entropy-estimation-minimax-constant/2026-12-12-gemini-4-neon-audit-minimax-constant.md`:
  1. **Repaired Theorem 2 upper bound (replacing buggy lines 173--178 of `2026-12-12-codex-scheduled.md`):** Multiplies $\nu$ by the Fejér weight $w(r/d) \in [0,1]$ *before* pushing forward to $\mathbb{T}$, obtaining exact hat-integral Fourier coefficients $\widehat\tau(k) = \int d(1-|ds-k|)_+ \widehat\nu(s)\,ds$, piecewise-affine density $\Phi_d(s)$ with node height $d^3/[k(k^2-1)] > (k/d)^{-3}$, and exact excess integral $\int_D^\infty (\Phi_d(s) - s^{-3})\,ds = \frac{d}{2(d+1)^2(d+2)}$ (removing the spurious leading $1/d$ factor).
  2. **Direct 4-line Fubini proof of Lemma 8 (Eq. (5)):** Proves $\int B\,d\sigma = \int_1^\infty \widehat\nu(s) s^{-3}\,ds$ unconditionally for every finite signed measure with $H_\sigma = 0$ on $[0,1]$, avoiding unnecessary mollification and fourth-moment assumptions.
  3. **Explicit logarithm-base scaling (Remark 2):** Documents natural-logarithm convention throughout and exact outward-rounded bit-base brackets $(\ln 2)^{-2} C(\infty) \in (0.472229, 0.473156)$ and $(\ln 2)^{-1} C(\infty) \in (0.327324, 0.327967)$.
  4. **Explicit verification of all edge cases:** Verified $M$-cancellation in $-\bigl(\frac{M}{W}-1\bigr)\frac{f(w)}{S} = O_{\mathbb{P}}(L/\sqrt{S})$ for $M \gg S$, global concavity of $\ln^2(x+3)$ ($3 > e$) in Lemma 5, $|P_j(u)-1| \le 3\min(ju,1)$ on $[0,1]$, sub-threshold extension $a_S \to 0$, and exact integer-arithmetic error budget $4N(N+1)^2 + 244 = 4{,}303{,}360{,}244 < 10^{16}$ in Appendix C.
- **Novelty & literature check:** Positioned quantitatively against Paninski (2003), Valiant--Valiant (2011, 2017), Jiao et al. (2015), Wu--Yang (2016), Comte--Genon-Catalot (2015), and Bernstein/Lubinsky/Ganzburg/Revers in Section I and Table I.
- **Standalone & Agentic T-IT formatting check:** Zero repository/catalog leakage in `main.tex` and `references.bib`, single-paragraph abstract ($\le 250$ words, no equations/citations/refs), `IEEEkeywords`, complete IEEE-abbreviated BibTeX with zero uncited entries, proper `\thanks`, verbatim Alphabet Inc. disclaimer in Acknowledgment, `\hypersetup`, clean `\markboth`, `\thispagestyle{plain}`, and plain `% PAPER-DATE` stamp `Draft of December~12, 2026`.

### Round 2 (2026-12-12, independent fresh-context adversarial referee pass)
- **Line-by-line mathematical audit:** Independently re-derived and audited every theorem, proposition, lemma, corollary, and appendix in `main.tex`:
  - *Section IV & Appendix A (Laguerre--Bessel spectral duality):* Re-verified Lemma 1 Taylor constants ($16/24 \cdot 3/8 = 1/4$), Proposition 2 Hahn--Banach duality on the incomplete normed space $(C_0([0,\infty)), \|\cdot\|_a)$ and Riesz representation via $\|g\|_a \le \|g\|_\infty$, Appendix A three-step 2D radial mollification (exact Fourier transform $\varepsilon^{-2}(\widehat{\tilde\sigma}_1 * \chi(\cdot/\varepsilon))$ and Jacobian $2\pi r\,dr = 4\pi\,dy$), and Lemma 3 kernel identity and $C(a)$ regularity properties.
  - *Section V (Achievability):* Re-verified Lemma 4 unbiasedness and Bargmann--Fock isometry proof of Szegő's bound $|P_k(u)| \le e^{u/2}$, exact cancellation in $f(y) - \E[T(K)]$, Lemma 5 hockey-stick Laguerre identity, $|P_j(u)-1| \le 3\min(ju,1)$, Efron--Stein limit for the Poisson Poincaré inequality, global concavity of $\ln^2(x+3)$, Chernoff de-Poissonization, and the sub-threshold extension $a_S \to 0$.
  - *Section VI (Converse & Theorem 1 / Corollary 1):* Re-verified Lemma 6 2D Hankel inversion and generating-function evaluation of~\eqref{eq:poisson-bessel-int}, Lemma 7 Laguerre ODE $A\ell_k = (k+1)\ell_k$ (spot-checked explicitly at $k = 0, 1$), fourfold integration by parts ($O((1+L)^5 S^{-b/2})(k+1)^{-4}$), Gamma-Jensen denominator bound giving $\chi^2(p_+ \| p_-) = O(L^{14} S^{-b}) = o(1/S)$ for every $b > 1$, fixed-$n$ multinomial shuffling channel $\mathcal{K}$, exact $M$-cancellation in $-(\frac{M}{W}-1)\frac{f(w)}{S} = \frac{\Delta}{S}\frac{w}{W}\ln w = O_\Prob(L/\sqrt{S})$, maximal coupling squared-loss bound, and subsequential compactness for Corollary 1.
  - *Section VII (Bernstein sandwich & integer certificate):* Re-verified Lemma 8 Abel inversion and 4-line unconditional Fubini proof of $\int B\,d\sigma = \int_1^\infty \widehat\nu(s)s^{-3}\,ds$; re-verified the cosine series of $x\ln x$ at $\theta = 0, \pi$; re-verified every factor of $d$ in Theorem 2 Part 1 (Fejér periodization lower bound $d^2 E_d \le C(\infty)$) and Part 2 (Fejér-weighted pushforward, hat normalization $d(1-|ds-k|)_+$, convexity domination $\Phi_d(s) > s^{-3}$ on $[D,\infty)$, exact excess $\int_D^\infty (\Phi_d(s) - s^{-3})\,ds = \frac{d}{2(d+1)^2(d+2)}$ checked at $d = 1$ giving $1/6 - 1/8 = 1/24$, and multiplication by $D^2 = (d+1)^2/d^2$ yielding $C(\infty) \le (d+1)^2 E_d + \frac{1}{2d(d+2)}$).
  - *Theorem 3, Appendix C & Remark 2:* Independently executed `attempts/entropy-estimation-minimax-constant/code/entropy_constant.py` (exit 0) and audited every integer recurrence, sign ($r'(x) = \ln x + 1 + 2\sum_{k=1}^N k c_k U_{k-1}(1-2x)$), floor-division error budget ($4N(N+1)^2 + 244 = 4{,}303{,}360{,}244 < 10^{16}$), Rolle derivative sign ($r^{(1025)}(x) = -1023!\,x^{-1024} < 0$), and Taylor margin. Independently verified Remark 2 outward-rounded bit-base brackets to 50-digit decimal precision: $0.226884/\ln 2 = 0.3273244\dots > 0.327324$, $0.227329/\ln 2 = 0.3279664\dots < 0.327967$, $0.226884/(\ln 2)^2 = 0.4722293\dots > 0.472229$, $0.227329/(\ln 2)^2 = 0.4731555\dots < 0.473156$.
- **Precision fixes applied directly to `main.tex` during Round 2:**
  1. *Appendix B (Proposition 1):* Clarified that for a general computable (not necessarily rational) $a \in (0,\infty)$, rational upper bounds are obtained via computable rational upper approximations $\overline{a}_m \downarrow a$ ($u + \overline{a}_m v > C(a)$), rational lower-bound admissibility is certified against computable rational lower approximations $4\underline{a}_m \uparrow 4a$, and recorded the explicit Lipschitz modulus $|\partial_t J(t,y)| \le y$ and $\ln T$ for $B_T(y)$.
  2. *Lemma 7 (Section VI):* Replaced `"Pinsker--Cauchy--Schwarz"` with `"Cauchy--Schwarz"` for the inequality $4\,\TV(P,Q)^2 \le \chi^2(P\|Q)$ (which is direct Cauchy--Schwarz; Pinsker yields the weaker factor $2$).
  3. *Proposition 2 (Section IV):* Made explicit the $L^1(|\sigma|)$ approximation of $\operatorname{sgn}(d\sigma/d|\sigma|)\min(y,M)$ by $g \in C_c([0,\infty))$ in the moment-bound step.
  4. *Notation hygiene (Sections II & IV):* Explicitly defined $\N_0 := \{0,1,2,\dots\}$ in Section II and $e_1 := (1,0) \in \R^2$ at first use in Lemma 3 (writing $g(2\sqrt{y}\,e_1)$ consistently with Lemma 6).
- **Formatting, bibliography & compliance audit:** Abstract verified at 243 words ($\le 250$), single paragraph, no equations/refs/cites; all 13 BibTeX entries verified accurate with 0 uncited entries; zero repository leakage; `python3 scripts/check_papers.py --compile entropy-estimation-minimax-constant --strict-bib` and `python3 scripts/stamp_paper_dates.py --check` both exit 0 with 0 errors, 0 warnings, and 0 overfull hboxes for `entropy-estimation-minimax-constant`.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for `t-it-ready`:** Analytic theorems (Theorems 1--2, Corollary 1, Propositions 1--2, Lemmas 1--8) are not yet formalized in Lean 4 (§1.6 Lean gate). All mathematical, numerical, expository, and literature checks have now cleared Round 2.

## Concrete Next Steps

1. Develop a Lean 4 formalization covering the analytic results (Theorems 1--2, Corollary 1, Propositions 1--2, Lemmas 1--8) and pass `lake build`, `lake env leanchecker`, and standard-axiom verification.
2. Perform a coordinator Lean-to-paper correspondence audit and promote `editorial_status` from `major-update` to `t-it-ready` (`paper_type: full-paper`).
