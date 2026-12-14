---
paper: covert-communication-second-order
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: security-privacy
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Pass-2 fresh-context adversarial referee audit complete: all 6 theorems, 2 propositions, 3 lemmas, Example 1, and Table 2 verified line by line with 7 minor precision, notation, and citation fixes applied and clean tectonic compilation confirmed; held at major-update solely per §1.6 Lean Gate pending Lean 4 mechanization of the numbered results."
next_steps: "1. Formalize quantitative Berry--Esseen infrastructure in Bridge and produce kernel-checked Lean 4 proofs for the binary missed-detection statement (Solutions) and the manuscript theorems (PaperProofs). 2. Re-run coordinator kernel checks (lake build, leanchecker, axiom audit) and check_papers.py --compile once formal proofs land, then promote to t-it-ready and register the slug in build.py."
tags: [covert-communication, square-root-law, second-order-asymptotics, third-order-asymptotics, missed-detection, secret-key, average-error]
---

# Peer Review & Editorial Ledger: `covert-communication-second-order`

## Editorial Verdict

- **Status:** **In review/revision** (`major-update`). Mathematical, expository, standalone, compilation, and primary-source checks all pass after Round 2. The **sole remaining blocking item** for promotion to `t-it-ready` is **Lean 4 formal verification** of the numbered results per §1.6 Lean Gate (11 of 12 rows in the verification ledger remain at `NONE`).
- **Preprint category:** **Full-Paper Preprint.** Contribution depth unambiguously warrants a Full Paper rather than a Note: the manuscript resolves multiple foundational open problems in finite-blocklength covert communication (the Tahmasbi--Bloch missed-detection dispersion conjecture, general finite-input DMC dispersion across KL/TV/MD, exact binary third-order $\frac{1}{4}\1_{V>0}\log n + O(1)$ asymptotics, the complete equal-divergence key-length and keyless phase diagram including $n^{1/4}\log n$ super-dispersion and critical $\sqrt{n/\log n}$ TV-floor scaling, and exact binary average-error first-order KL capacity) via a unified suite of reusable analytical engines.
- **4-Axis *IEEE T-IT* Referee Scores (Round 2 — Fresh-Context Adversarial Audit):**
  - **Correctness & Rigor:** `3/5` *(analytical rigor `5/5` after Round 2 line-by-line audit and 7 minor precision/citation fixes; capped at `3/5` strictly under §1.6 because the Lean 4 verification ledger remains incomplete — cannot reach `5/5` until all numbered results pass Lean 4 verification).*
  - **Originality & Technical Novelty:** `5/5` (orthogonal $L^2$ constant-composition comparison with deterministic ratio control $f_w \le C_1 g_w$, Gaussian-mixture box-swap deconvolution in $g^\perp$, exponential weight-shortfall + ML overlap engine, adaptive output-dependent truncation $T(z^n)=m_0+\log d(z^n)$ paired with histogram transfer achieving $O(w^{-1/2})$ accuracy, and convex Gaussian-mixture LLR Donsker--Varadhan converse).
  - **Significance & Scope:** `5/5` (settles the central second-order, third-order, equal-divergence key/keyless, and average-error first-order open questions in DMC covert communication across KL, TV, and MD).
  - **Clarity, Conciseness & Exposition:** `4/5` (cohesive synthesis built on two core engines in Section~\ref{sec:engine}, crisp quantitative prior-art Table~\ref{tab:prior-art}, high-level roadmaps before intricate proofs, routine reference-law and moderate-deviation mechanics placed in Appendices~\ref{app:ref-laws}--\ref{app:md-kl}, zero repository leakage).
- **Standalone compliance:** Zero codebase, catalog, Lean-path, or agent-log leakage verified in `main.tex` and `references.bib`.
- **Build check:** `python3 scripts/check_papers.py --compile covert-communication-second-order --strict-bib` — 0 errors, 0 warnings, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 overfull hboxes for `covert-communication-second-order`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press four substantive objections against this manuscript:

1. **Incomplete Lean 4 formalization (strictly blocking under §1.6).** The projection geometry proposition has a kernel-checked proof. The asymptotic results and most supporting results still stand at `NONE` in the Paper-to-Lean map below. Mechanizing quantitative Berry--Esseen bounds, triangular-array CLTs, Gaussian-mixture deconvolution, and adaptive output-dependent truncation in Lean 4 is a major engineering undertaking; until those kernel-checked proofs exist, the manuscript cannot be validated as `t-it-ready`.
2. **Scope density / "four-paper compendium" risk.** The manuscript combines four substantial results—multi-input dispersion (Section~\ref{sec:multi}), binary third-order $O(1)$ asymptotics (Section~\ref{sec:third}), equal-divergence key-length and keyless phase transitions (Section~\ref{sec:equal}), and average-error first-order capacity (Section~\ref{sec:avg})—in a single paper. While Sections~\ref{sec:multi}--\ref{sec:equal} are tightly interlocked through maximal-error reliability and the two Section~\ref{sec:engine} engines, Section~\ref{sec:avg} changes both the reliability criterion (average error) and the asymptotic order (first order), and could plausibly stand alone as a companion Note.
3. **Dense prose proofs in the most delicate sections.** Several key proofs—notably the adaptive output-dependent cutoff and histogram transfer in Theorems~\ref{thm:keyless-above}--\ref{thm:tv-floor} and the moderate-deviation tilting arguments in Appendix~\ref{app:md-kl}—pack multi-step quantitative estimates into compact paragraphs. Although Round 2 verified every step line by line and closed every imprecision found, human readers may need careful reading to unpack intermediate uniform-constant dependencies.
4. **Unresolved boundary regimes.** The paper leaves open the exact scaling at the MD detection floor (Theorem~\ref{thm:tv-floor}(2) establishes only an $O(n^{1/3}(\log n)^{2/3})$ upper bound), nonbinary equal-divergence keyless behavior, average-error TV capacity for $\delta \le 1-\varepsilon$, second-order average-error asymptotics, and continuous-input AWGN extensions.

**Referee Assessment:** Objection 1 is **genuinely blocking** under project policy and mandates holding `editorial_status: major-update`. Objection 2 is defensible as written because Section~\ref{sec:avg} also leverages Lemma~\ref{lem:sparse-l2}, Lemma~\ref{lem:binary-rel}(2), and Lemma~\ref{lem:ref-constraints}, and directly resolves the average-error remark of Tahmasbi--Bloch~\cite[Appendix~A]{TahmasbiBloch19}; nevertheless, splitting Section~\ref{sec:avg} during Lean formalization remains a viable modular option if desired. Objections 3 and 4 do not undermine correctness or publication-worthiness: all proofs are complete and verified after Round 2's fixes, and all open regimes are candidly stated in Section~\ref{sec:conclusion}.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Module: `InfoTheory.PaperProofs.CovertCommunicationSecondOrder`. The projection geometry theorem uses Euclidean coordinates obtained by multiplying each coordinate by the square root of the innocent probability. Lean verifies that this preserves the weighted inner product and covers the centered subspace. It encodes the polytope as the exact finite system of linear equalities and inequalities in the manuscript and proves compactness and convexity.

No Lean 4 formalization of the asymptotic theorems exists yet. The frozen catalog statement `InfoTheory.Problems.CovertCommunicationSecondOrder.Statement` encodes the binary missed-detection special case of Theorem~\ref{thm:multi-input}(1) / Theorem~\ref{thm:third-order}(1) (with certificate `InfoTheory.Known.Certificates.CovertCommunicationSecondOrder`), and remains formally open pending a Lean solution.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma~\ref{lem:sparse-l2} (Sparse constant-composition $L^2$, TV, and KL comparison) | None (finite-blocklength algebraic identities sanity-checked in `attempts/covert-communication-second-order/code/check_weight_mixture.py` and `check_covert_composition.py`) | `NONE` |
| Lemma~\ref{lem:binary-rel} (Binary reliability to $O(1)$: exponential shortfall & ML overlap) | None (overlap MGF identity sanity-checked in `code/check_keyless_testing.py`) | `NONE` |
| Proposition~\ref{prop:geom} (Projection geometry and compactness of $F_s$) | `InfoTheory.PaperProofs.CovertCommunicationSecondOrder.channelProjectionGeometry` | `MATCH` |
| Theorem~\ref{thm:multi-input} (Multi-input second-order dispersion & key sufficiency) | None | `NONE` |
| Example~\ref{ex:four-input} (Four-active-input channel with dispersion switching) | Independently verified in Round 2 via Python (`e_1=0.050625`, `e_2=0.056594`, `e_3=0.030377` bits; $\chi^2/\ln 2 \le 0.105197 < 0.11$ bits); also checked in `code/check_covert_composition.py` | `NONE` (example; arithmetic checked) |
| Theorem~\ref{thm:third-order} (Binary third-order $\frac{1}{4}\1_{V>0}\log n + O(1)$ asymptotics) | None | `NONE` |
| Theorem~\ref{thm:key-equal} (Sharp equal-divergence key-length scaling & global KL bound) | None | `NONE` |
| Theorem~\ref{thm:keyless-above} (Keyless detection floor & $n^{1/4}\log n$ super-dispersion) | None (histogram/threshold identities sanity-checked in `code/check_keyless_testing.py`) | `NONE` |
| Theorem~\ref{thm:tv-floor} (Critical $\sqrt{n/\log n}$ TV-floor scaling & MD-floor upper bound) | None | `NONE` |
| Proposition~\ref{prop:phi-mu} (Properties of $\phi_\mu$, bracket, and small-$\delta$ expansion) | None | `NONE` |
| Theorem~\ref{thm:avg-error} (Average-error first-order KL capacity & TV breakdown) | None (Table~\ref{tab:avg-bracket} independently re-verified to 6+ digits via quadrature + Brent root-finding in Round 2) | `NONE` |
| Lemma~\ref{lem:ref-constraints} (Appendix A: Gaussian reference estimates for sparse products) | None | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Bash--Goeckel--Towsley (2013) | Published bibliographic record (*IEEE J. Sel. Areas Commun.*, vol. 31, no. 9, pp. 1921--1930, Sep. 2013) | DOI `10.1109/JSAC.2013.130923` | AWGN square-root law historical context (no theorem/eq. numbers cited). |
| Bloch (2016) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. 62, no. 5, pp. 2334--2354, May 2016) & arXiv copy (`arXiv:1503.08778`) | `https://arxiv.org/abs/1503.08778` | Confirmed title, volume/issue/pages, resolvability framework, first-order DMC square-root law, and keyless regime $D > E$ (no specific theorem numbers cited). |
| Wang--Wornell--Zheng (2016) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. 62, no. 6, pp. 3493--3503, Jun. 2016) & author PDF record | `https://sia.mit.edu/wp-content/uploads/2016/11/2016-wang-wornell-zheng-it.pdf` | Confirmed title, volume/issue/pages, nonredundancy condition $Q_0 \notin \conv\{Q_i\}$, and first-order DMC square-root law (no theorem numbers cited). |
| Tahmasbi--Bloch (2019) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. 65, no. 4, pp. 2190--2212, Apr. 2019) & arXiv v3 (`arXiv:1703.01362v3`) | `https://arxiv.org/abs/1703.01362v3` | Confirmed binary KL $O(\log n)$ expansion, TV & MD open dispersion conjectures with $\Upsilon = Q^{-1}(\alpha)$ and $\Lambda = Q^{-1}(1-\alpha-\delta)$, and Appendix A (average-error non-existence of strong converse / all-zero padding). |
| Bloch et al. (2021) | Published bibliographic record (*IEEE J. Sel. Areas Inf. Theory*, vol. 2, no. 1, pp. 5--22, Mar. 2021) | DOI `10.1109/JSAIT.2021.3062755` | Survey context only (no theorem/eq. numbers cited). |
| Bouette--Luzzi--Bloch (2025) | ISIT 2025 proceedings record (pp. 1--6, Jun. 2025, DOI `10.1109/ISIT63088.2025.11195632`) & `arXiv:2506.14483` | `https://arxiv.org/abs/2506.14483` | Confirmed title, authors, ISIT 2025 pages/DOI, average-error AWGN KL bounds and BPSK + all-zero codeword augmentation (no theorem numbers cited). |
| Bounhar--Sarkiss--Wigger (2025) | ITW 2025 proceedings record (Sydney, Australia, Sep. 2025, pp. 1--6) & author copy | `https://michelewigger.github.io/Tradeoff_ITW2025.pdf` | Confirmed title, authors, venue/location/month/pages, and first-order capacity-key tradeoff context (no theorem numbers cited). |
| Zhang--Zhou--Li (2026) | `arXiv:2609.24675` (Sep. 2026) abstract & technical overview | `https://arxiv.org/abs/2609.24675` | Confirmed binary-input DMC TV second-order asymptotics via smoothed PPM / characteristic-function analysis reducing $O(n^{-1/4})$ to $O(n^{-1/2})$; MD and nonbinary inputs left open. |
| Polyanskiy--Poor--Verd\'u (2010) | Published bibliographic record (*IEEE Trans. Inf. Theory*, vol. 56, no. 5, pp. 2307--2359, May 2010) | DOI `10.1109/TIT.2010.2043769` | Finite-blocklength dispersion context (no theorem numbers cited). |
| Petrov (1975) | Standard textbook reference | — | Berry--Esseen theorem (`[Ch. V]`). |
| Csisz\'ar--K\"orner (2011) | Standard textbook reference (2nd ed.) | — | Finite-alphabet entropy continuity (`[Lemma 2.7]`, cited alongside coupling + Fano's inequality). |

## Round-by-Round Review Log

### Round 1 (2026-12-12, Drafting & Full Synthesis Audit)
- Synthesized six prior attempts (`2026-12-02-codex-open-quantum.md`, `2026-12-06-claude-opus-5-5-audit-missed-detection.md`, `2026-12-03-codex-scheduled.md`, `2026-12-03-codex-attack-covert.md`, `2026-12-06-claude-opus-5-5-average-error-first-order.md`, and `2026-12-12-codex-scheduled.md`) into a unified standalone IEEEtran Full-Paper manuscript.
- Added explicit $|x\log x - y\log y| \le \frac{4}{e}z^{3/4} + \frac{1}{2}z(x+y)$ proof in Lemma~\ref{lem:sparse-l2}(2), tightened MD box-swap continuity set in Theorem~\ref{thm:multi-input}, closed the small-$\delta$ expansion in Proposition~\ref{prop:phi-mu}(3) via $k_4^{(4)}(u) = 2(1+u)^{-3}$, and verified standalone compliance and clean compilation.

### Round 2 (2026-12-12, Independent Fresh-Context Adversarial Referee Audit)
Conducted a full line-by-line mathematical, numerical, bibliographic, and standalone audit of `main.tex`, `references.bib`, and `README.md`.

- **Line-by-line mathematical verification summary:**
  1. **Lemma~\ref{lem:sparse-l2}:** Verified orthogonal subset expansions, sampling-without-replacement collision bound $2\binom{j}{2}/w$, polynomial identity $j^2(j-1)^2 = (j)_4 + 4(j)_3 + 2(j)_2$, elementary KL continuity inequality~\eqref{eq:xlogx-cont}, deterministic ratio $f_w \le C_1 g_w$ for all $z^n$, and $n^{-1+o(1)}$ $\chi^2$ split on $E_0$. No errors.
  2. **Lemma~\ref{lem:binary-rel}:** Verified exponential weight-shortfall converse~\eqref{eq:exp-shortfall} (both $V > 0$ and $V = 0$), unit-interval change-of-measure bound~\eqref{eq:unit-com}, rival overlap bound~\eqref{eq:rival-bound} for $k \le w/2$ and $k > w/2$, hypergeometric MGF bound~\eqref{eq:overlap-mgf}, and ML deletion monotonicity. Removed unused constant $C_2$ from statement of Part~(2).
  3. **Proposition~\ref{prop:geom}, Theorem~\ref{thm:multi-input}, & Example~\ref{ex:four-input}:** Verified hyperplane separation, compactness of $F_s$, threshold-decoder + resolvability + expurgation achievability, one-point compactification weak limit on $H\cup\{\infty\}$, Gaussian-mixture box-swap tests for TV and MD, and dispersion-switching arithmetic in Example~\ref{ex:four-input} (independently confirmed in Python: $e_1 = 0.050625 < 0.051$, $e_2 = 0.056594 < 0.057$, $e_3 = 0.030377 < 0.031$, $\chi^2/\ln 2 \le 0.105197 < 0.11 < 1$ bits, all outward-rounded upward). Refined entropy-continuity citation in Step 1 to explicitly pair coupling + Fano's inequality with `cf.~\cite[Lemma~2.7]{CsiszarKorner11}`.
  4. **Theorem~\ref{thm:third-order}:** Verified KL, TV, and MD $O(1)$ converses via stochastic dominance of $u(Z)$ under $Q_1$ vs.\ $Q_0$, permutation-key achievability (and exact identity $D(F_w\|N)=D(G_w\|N)+D(F_w\|G_w)$), and keyless achievability for $D > E$ and $(D=E, W=0, b>0)$. No errors.
  5. **Theorem~\ref{thm:key-equal} & Appendix~\ref{app:md-kl}:** Verified all moderate-deviation exponents $c_a = \sqrt{3/2 - 2a}$ (KL) and $\sqrt{1 - 2a}$ (TV/MD) across $a \in [0, 1/4]$, the exact inequality $\log(1+e^v) \le \theta^{-1}e^{\theta v}$ for all $\theta \in (0, 1]$, Jensen KL bound~\eqref{eq:kl-jensen}, $W = 0$ scaling, and Part~(3) global KL lower bound. **Fixes applied:**
     - Step 2 (line 807): corrected $\log M_n - w D = O(n^{1/4})$ to the upper bound $\log M_n - w D \le O(n^{1/4})$ (since words near $w = 2w_*$ have negative $\log M_n - w D \approx -A_0 D\sqrt{n}$) and made $w \ge (1-o(1))A_0\sqrt{n}$ explicit.
     - Step 3 (line 825): explicitly defined $Q_q = Q_0(1 + (w/n)u)$ as the exact coordinate-averaged single-letter marginal of every weight-$w$ codebook (previously used undefined on lines 825 and 827), and renamed the dummy scalar $u$ in $\log(1+e^v) \le \theta^{-1}e^{\theta v}$ to $v$ to avoid collision with $u(Z_i)$.
     - Step 4 (line 827): corrected the parenthetical `(or Chebyshev whenever the threshold is \le 0)` to `(or Berry--Esseen, giving probability \frac{1}{2} + O(w^{-1/2}), whenever the threshold is \le 0)`, because Chebyshev does not lower-bound one-sided tails $\Prob(\ell_x > w D)$.
  6. **Theorems~\ref{thm:keyless-above}--\ref{thm:tv-floor} & Lemma~\ref{lem:ref-constraints}:** Independently re-derived $H_s$, $H_r$, keyless converse~\eqref{eq:keyless-conv}, exchangeable histogram-transfer bound~\eqref{eq:l0-rg}, adaptive output-dependent cutoff~\eqref{eq:adaptive-bounds}, $\int_{\mathcal{T}} g|\log d|\,dN = O(1)$ in both compact-$s$ and shrinking-$s$ TV regimes, positive-part fluctuation bound $\E[(\Delta-\xi)_+] - \Delta_+ \le \E[\xi^2]/|\Delta|$, Lemma~\ref{lem:ref-constraints}(3) under $|u|s = O(1)$, exact coefficient of $n^{1/4}\log n$ in~\eqref{eq:keyless-above}, and exact $-5\log\log y + 2\log\frac{h\sqrt{a}}{c\sqrt{2\pi}}$ constant in~\eqref{eq:tv-floor-refine}. **Fix applied:** clarified in Step 3 (line 638) that $\Delta_n = O(n^{1/4}\log n)$ is deduced from $\Delta_n = o(\sqrt{n})$ via the first-order expansion of $H$ before invoking the quadratic remainder.
  7. **Proposition~\ref{prop:phi-mu}, Theorem~\ref{thm:avg-error}, & Table~\ref{tab:avg-bracket}:** Verified Stein-identity monotonicity $\phi_\mu'(a) > 0$, closed Lagrange-remainder proof of $\phi_\mu(a) = \frac{1}{2}\mu^2 a^2 + O_\mu(a^4)$ on $[-\mu, \infty)$, Donsker--Varadhan convex-LLR converse, innocent-padding achievability with $\E_N[g_w^3] \to e^{3a^2}$ uniform integrability, and TV linear-rate breakdown for $\delta > 1-\varepsilon$. Independently verified Table~\ref{tab:avg-bracket} via quadrature + Brent root-finding (`1.490712 / 1.560225 / 1.571348`, `2.000000 / 2.382038 / 2.828427`, `4.472136 / 5.132230 / 14.142136`) and added `, Values Rounded to Four Decimal Places` to the Table~\ref{tab:avg-bracket} caption.
- **Bibliography, metadata, & compilation fixes:**
  - Completed `BouetteLuzziBloch25` (`pages = {1--6}`, `doi = {10.1109/ISIT63088.2025.11195632}`) and `BounharSarkissWigger25` (`address = {Sydney, Australia}`, `pages = {1--6}`, `month = sep`) in `references.bib`.
  - Updated `\thanks` and `\section*{Acknowledgment}` in `main.tex` to reflect independent adversarial referee cross-checking while clearly noting that Lean 4 mechanization remains pending.
  - Verified abstract length (229 words, single paragraph, no displayed equations, no `\ref`/`\cite`), IEEEtran formatting, zero repository leakage, and clean compilation with `check_papers.py --compile covert-communication-second-order --strict-bib`.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for validation (§1.6 Lean Gate):** Eleven of the 12 rows remain `NONE`.
- **Mathematical scope limitations (stated explicitly in Section~\ref{sec:conclusion}):** exact scaling at the MD detection floor, nonbinary keyless equal-divergence regime, average-error TV capacity for $\delta \le 1 - \varepsilon$, second-order average-error asymptotics, and AWGN extensions remain open.

## Concrete Next Steps

1. Build reusable quantitative Berry--Esseen infrastructure in `Bridge/` and formalize the binary missed-detection statement plus `PaperProofs` modules covering Theorems~\ref{thm:multi-input}--\ref{thm:avg-error} and supporting lemmas/propositions.
2. Once Lean kernel verification (`lake build`, `leanchecker`, `#print axioms`) passes on every module, update the verification ledger, `\thanks`, Remark~\ref{rem:verification}, and `\section*{Acknowledgment}`, promote to `t-it-ready` (`paper_type: full-paper`), stamp dates, register `covert-communication-second-order` in `PAPER_PROBLEMS` in `build.py`, and rebuild the site.
