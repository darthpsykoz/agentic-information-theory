---
paper: ldp-independence-interactivity
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: security-privacy
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Self-contained Full-Paper Preprint proving universal collapse of sequential vs. non-interactive public-coin LDP independence testing across all feasible distances, evaluating the Frobenius variational functional outside a narrow k^{1/4} window, determining the exact k=2 curve, and proving a universal d-regular bipartite graph barrier; Pass 2 independent fresh-context adversarial referee audit complete (fixing four localized analytical/constant-dependency defects and several minor polish items), held at major-update strictly pending machine-checked Lean 4 formalization."
next_steps: "Formalize Propositions 1--2, Lemmas 1--7, Theorems 1--4, and Corollary 1 in Lean 4 under lean/InfoTheory/PaperProofs/ and certify with lake build, lake env leanchecker, and standard-axiom guards before promoting to t-it-ready."
tags: [local-differential-privacy, interactivity, independence-testing, hypothesis-testing, martingale-inequalities, bipartite-graph-expansion]
---

# Peer Review & Editorial Ledger: `ldp-independence-interactivity`

## Editorial Verdict

- **Status:** `In review/revision` (`editorial_status: major-update`)
- **Preprint category:** `Full-Paper Preprint` — resolves the sequential vs.\ non-interactive public-coin LDP separation question for independence testing uniformly across all feasible distances (including the extreme near-one regime), introduces a reusable four-swap multivariate Leibniz martingale converse for composite matched-null adaptive LDP protocols, evaluates the governing Frobenius variational functional across five regimes, computes the exact binary $k=2$ variational curve, and proves a universal non-asymptotic $k^{1/4}$ overlap barrier for all simple $d$-regular bipartite graphs (contribution depth clearly warrants a Full Paper rather than a Note).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`):**
  - **Correctness & Rigor:** `4/5` (all 14 numbered results, boundary cases, constants, outward-rounded table entries, primary-source bibliography, and independent numerical checks audited line by line across Pass 1 and fresh-context Pass 2 with all discovered localized defects fixed; held strictly below `5/5` pending machine-checked Lean 4 formalization per §1.6)
  - **Originality & Technical Novelty:** `5/5` (resolves the uniform-in-$\alpha$ NI--SI equivalence via a protocol-independent Frobenius variational functional $R(k,\alpha)$ and a novel four-swap multivariate Leibniz martingale interpolation for composite matched-null adaptive LDP histories, complemented by exact diagonal majorization, nine-pair pseudorandom $d$-matching charging, exact $k=2$ closed form, and a universal deterministic $d$-regular $k^{1/4}$ graph barrier)
  - **Significance & Scope:** `4/5` (closes a central open question on the power of sequential interactivity for natural composite distribution testing under LDP uniformly across the entire feasible parameter space, where prior small-distance reductions failed as $\alpha\to 1$)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean *IEEE T-IT* structure, clear Section I quantitative positioning table, high-level proof roadmaps, routine Chernoff net rounding, martingale induction, nine-pair charging, and telescoping Taylor algebra cleanly separated into Appendices A--D, zero repository leakage, all notation defined prior to use)
- **Standalone compliance:** Zero codebase/catalog leakage verified in Pass 1 and Pass 2
- **Build check:** `check_paper(Path("paper/ldp-independence-interactivity"), do_compile=True)` and raw `tectonic -X compile main.tex` — verified clean (`0` errors, `0` warnings, `0` undefined refs/citations, `0` bookmark warnings, `0` overfull hboxes).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press four substantive objections:

1. **Public-coin restriction excludes private-coin separations and multi-round protocols:** Theorem~1 establishes NI--SI collapse specifically for *public-coin* protocols and *sequential* (one-pass) interactivity. In the absence of shared randomness, private-coin NI vs.\ SI separations already exist for simpler discrete testing tasks (Berrett--Butucea 2020), and fully interactive (multi-round) protocols (Joseph--Mao--Roth 2020) are not ruled out.
2. **Unclosed $\sqrt{\log k}$ transition window in Theorem~2:** While Theorem~1 holds uniformly everywhere (including inside the window), the explicit asymptotic evaluation of $1/R(k,\alpha)$ in Theorem~2 leaves a multiplicative gap between $k$ and $k g$ on the narrow window $c k^{1/4} < g < C k^{1/4}\sqrt{\log k}$.
3. **Asymptotic constants in Theorem~1 and Theorem~2:** Outside the exact results (Proposition~1, Theorem~3 for $k=2$, Theorem~4 and Corollary~1 for $d$-regular graphs), the collapse ratio $C_1/c_1$ in Theorem~1 and the thresholds $K_0, c, C$ in Theorem~2 are non-explicit or large universal constants.
4. **Incomplete Lean 4 formalization:** Theorem 3 and the binary feasibility clause of Proposition 1 have Lean proofs. The remaining scope in the verification map blocks promotion under §1.6.

**Assessment:** Objections 1--3 are candidly acknowledged in Section~I and Section~VIII and do not undermine the core contribution: public-coin NI vs.\ SI is the canonical interactivity model for LDP testing (Joseph--Mao--Neel--Roth 2019; Acharya \emph{et al.}\ 2021, 2022), Theorem~1 resolves the NI--SI equivalence uniformly across *every* feasible $(k,\alpha,\varepsilon)$ (including inside the transition window), the four-swap matched-null martingale method is a genuinely new analytical tool for composite interactive LDP lower bounds, and Theorem~4 structurally explains the $k^{1/4}$ scale with explicit non-asymptotic constants. Objection~4 is **blocking** and holds the manuscript at `editorial_status: major-update` despite a clean Pass 2 mathematical audit.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Exact feasibility boundary $F\ge h(k)$ and envelope of $R$) | `InfoTheory.PaperProofs.LdpIndependenceInteractivity.binary_feasibility` proves the exact nonempty alternative region for $k=2$. The general alphabet boundary, diagonal witness, and variational envelope are open in Lean. | `WEAKER` |
| Theorem 1 (Universal NI--SI collapse $n_{\mathrm{SI}}\asymp n_{\mathrm{NI}}\asymp (\varepsilon^2 R)^{-1}$) | Pending Lean 4 formalization | `NONE` |
| Theorem 2 (Five-regime asymptotic evaluation of $1/R(k,\alpha)$) | Pending Lean 4 formalization | `NONE` |
| Lemma 1 (Reverse-KL chain rule for SI $\varepsilon$-LDP protocols) | Pending Lean 4 formalization | `NONE` |
| Lemma 2 (Uniform-marginal subsquare permutation converse) | Pending Lean 4 formalization | `NONE` |
| Lemma 3 (Large-$F$ variational characterization & SI converse) | Pending Lean 4 formalization | `NONE` |
| Lemma 4 (Marginal row-sum cap and moment bounds for $F\le 100 s$) | Pending Lean 4 formalization | `NONE` |
| Lemma 5 (Layer-cake collision and small-$g$ greedy-pairing bounds) | Pending Lean 4 formalization | `NONE` |
| Lemma 6 (Multivariate Leibniz martingale bound for 4 commuting swaps) | Pending Lean 4 formalization (exact 16-term 2-step adaptive check in `verify_ldp_audit_and_bounds.py`) | `NONE` |
| Proposition 2 (SI converse on $F\le 100 s$, $g\le k^{1/3}$) | Pending Lean 4 formalization | `NONE` |
| Lemma 7 (Pseudorandom $d$-matching overlap bound) | Pending Lean 4 formalization | `NONE` |
| Theorem 3 (Exact global $k=2$ variational curve $R(2,\alpha)=\alpha^2(1+\alpha/2)^2$) | `InfoTheory.PaperProofs.LdpIndependenceInteractivity.binary_variational_curve`, with `optimalLaw_pmf` and `optimalCovariance_mem` for the displayed masses and covariance range | `MATCH` |
| Theorem 4 (Non-asymptotic overlap barrier Bounds A, B, C for simple $d$-regular graphs) | Pending Lean 4 formalization (verified on $\mathrm{PG}(2,q)$ and $k\in\{144,225\}$ in `verify_ldp_audit_and_bounds.py`) | `NONE` |
| Corollary 1 (Universal minimax barrier $L(P_G)\ge k^{1/2}+\frac{1}{4}k^{1/4}-2$ for $k\ge 121$) | Pending Lean 4 formalization (verified in `verify_ldp_audit_and_bounds.py`) | `NONE` |

*(Note: Lemma numbering in `main.tex` is Lemma~1 = Reverse-KL chain rule, Lemma~2 = Subsquare permutation converse, Lemma~3 = Large-$F$ characterization, Lemma~4 = Marginal cap/moments, Lemma~5 = Layer-cake & greedy pairing, Lemma~6 = Four-swap martingale, Lemma~7 = $d$-matching overlap; exact order verified against `main.tex`.)*

### Lean verification pass

- Theorem 3 uses actual binary probability laws, total variation over every product law, and the squared Frobenius norm of the residual from the product of the marginals. The infimum is attained by the displayed symmetric law, and every optimizer is its column permutation. Flipping rows gives the same two representatives.
- Proposition 1 is covered at $k=2$ for feasibility. The checked wording is “For $k=2$ and $\alpha>0$, an alternative exists if and only if $\alpha\le\sqrt{2}-1$.” The general proposition still needs the diagonal majorization argument and variational envelope.
- The remaining operational and asymptotic rows need the transcript law and testing sample complexity, the adaptive KL and martingale arguments, and the finite graph and random matching bounds used to control the variational problem.
- Lemma 6, Equation `eq:MA-L2`, uses $H=1+n\varepsilon^2$. Appendix B derives its score bound using $e^\varepsilon-1\le(e-1)\varepsilon$ on $0<\varepsilon\le1$. State this range in Lemma 6 itself. Theorem 1 and Proposition 2 already state the range.
- For Lemma 7, the proof outline and the first display in the overlap charging step of Appendix C fix a product $a\otimes b$. For that product the left-hand side is $dk\,\mathrm{ov}(P_G,a\otimes b)$. The charging bound is uniform in $a,b$, so taking the supremum after the charging gives the bound on $d L(P_G)$.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv / proceedings metadata) | URL or source | Equations / theorems checked |
|---|---|---|---|
| Warner (1965) | *J. Amer. Statist. Assoc.* 60(309), pp. 63--69, Mar. 1965 (metadata verified) | https://www.jstor.org/stable/2283137 | Binary randomized response mechanism |
| Kasiviswanathan et al. (2011) | *SIAM J. Comput.* 40(3), pp. 793--826, 2011 (metadata verified) | https://arxiv.org/abs/0803.0924 | Formal LDP learning model |
| Duchi, Jordan, Wainwright (2013) | *Proc. IEEE FOCS 2013*, pp. 429--438, Oct. 2013 (metadata verified) | https://doi.org/10.1109/FOCS.2013.53 | Local privacy minimax framework |
| Duchi, Jordan, Wainwright (2018) | *J. Amer. Statist. Assoc.* 113(521), pp. 182--215, 2018 (metadata verified) | https://doi.org/10.1080/01621459.2017.1389735 | No asymptotic SI gain for basic estimation |
| Joseph, Mao, Neel, Roth (2019) | *Proc. IEEE FOCS 2019*, pp. 94--105, Nov. 2019 (metadata verified) | https://arxiv.org/abs/1904.03564 | Exponential NI vs. SI tree-testing separation |
| Joseph, Mao, Roth (2020) | *Proc. ACM--SIAM SODA 2020*, pp. 515--527, Jan. 2020 (metadata verified) | https://doi.org/10.1137/1.9781611975994.31 | Exponential SI vs. fully interactive LDP separation |
| Duchi, Rogers (2019) | *Proc. COLT 2019*, PMLR 99, pp. 1161--1191, Jun. 2019 (metadata verified) | https://proceedings.mlr.press/v99/duchi19a.html | Communication-complexity LDP lower bounds |
| Daniely, Feldman (2019) | *NeurIPS 2019*, vol. 32, pp. 14975--14986, 2019 (metadata verified) | https://proceedings.neurips.cc/paper/2019 | Locally private learning interactivity separation |
| Berrett, Butucea (2020) | *NeurIPS 2020*, vol. 33, pp. 3164--3173, 2020 / arXiv:2005.12601 (metadata verified) | https://arxiv.org/abs/2005.12601 | Faster SI separation rates vs. private-coin NI testing |
| Butucea, Rohde, Steinberger (2023) | *Ann. Statist.* 51(2), pp. 464--486, Apr. 2023 (metadata verified) | https://doi.org/10.1214/23-AOS2256 | Two elbows separating NI vs. SI quadratic functional estimation |
| Acharya, Canonne, Freitag, Tyagi (2019) | *Proc. AISTATS 2019*, PMLR 89, pp. 2067--2076, Apr. 2019 (metadata verified; corrected from 2021) | https://proceedings.mlr.press/v89/acharya19b.html | Optimal locally private distribution testing |
| Acharya, Canonne, Freitag, Sun, Tyagi (2021) | *IEEE J. Sel. Areas Inf. Theory* 2(1), pp. 253--267, Mar. 2021 / arXiv:2101.07981 (verified) | https://arxiv.org/abs/2101.07981 | Public-coin NI/SI independence testing at small $\alpha$ |
| Acharya, Canonne, Liu, Sun, Tyagi (2022) | *IEEE Trans. Inf. Theory* 68(1), pp. 502--516, Jan. 2022 / arXiv:2007.10976 (verified) | https://arxiv.org/abs/2007.10976 | Interactive inference average-information framework |
| Acharya, Canonne, Sun, Tyagi (2022) | *Proc. COLT 2022*, PMLR 178, pp. 1328--1355, Jul. 2022 (metadata verified) | https://proceedings.mlr.press/v178/acharya22a.html | Interactivity in structured estimation |
| Diakonikolas, Kane (2016) | *Proc. IEEE FOCS 2016*, pp. 685--694, Oct. 2016 (metadata verified) | https://arxiv.org/abs/1601.05557 | Non-private independence testing benchmark |
| Paninski (2008) | *IEEE Trans. Inf. Theory* 54(10), pp. 4750--4755, Oct. 2008 (metadata verified) | https://doi.org/10.1109/TIT.2008.928987 | Coincidence-based uniformity testing perturbation |
| Cover, Thomas (2006) | *Elements of Information Theory*, 2nd ed., Wiley, 2006 | ISBN 978-0471241950 | Data processing, Pinsker, KL chain rule |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass 1 drafting agent)
- **Mathematical correctness:** Synthesized, audited, and tightened all proofs from the two source attempts (`2026-12-12-codex-new-r1-e.md` and `2026-12-13-gemini-4-neon-audit-and-regular-barrier.md`), catching and resolving five subtle mathematical and edge-case points:
  1. **Proposition~1 tie-point finiteness:** Explicitly proved $\psi_j''(\theta) < 0$ (strict concavity whenever $p\ne u_k$, as $v_1>0$), guaranteeing the tie set $\mathcal{T}$ has at most $2(k-1)$ points so piecewise-$C^1$ monotonicity is completely airtight.
  2. **Lemma~2 exact constant sharpening:** Derived the exact identity $\mathbb{E}_{\pi,\sigma}[\langle D_{\pi,\sigma}, f\rangle^2] = \frac{\|D\|_F^2\|\tilde{f}\|_F^2}{(l-1)^2} \le \frac{l^2}{4(l-1)^2}\|D\|_F^2 \le \|D\|_F^2$ (improving the factor $4$ to $1$ and giving an exact non-asymptotic $k=2$ lower bound in Remark~\ref{rem:k2-lb}).
  3. **Lemma~3 (Large-$F$) self-contained Frobenius bound & automatic $k\ge 14400$:** Noted that $\alpha\ge 1/6$ and $F\ge 100 s$ automatically force $k\ge 14400$, and proved $R(k,\alpha)\le 660/(kF)$ directly via $\mathbb{E}[\|\hat{P}-\hat{p}\hat{q}^\top\|_F^2]\le 10/M$ (purely variationally, without circularly invoking LDP).
  4. **Lemma~5(2) multi-pair column sharing check:** Explicitly verified that when $p_j\ge 1$ disjoint greedy pairs share the same column $j$, column $j$ contributes at least $(2p_j - 1)t \ge p_j t$, closing a potential overcounting concern.
  5. **Theorem~4 Bound~B small-$k$ boundary bug fixed (Appendix~D):** Caught that the source attempt's assertion "$r\ge s$" fails at $k=7, d=2$ (where $r=\lfloor\sqrt{7}+1/4\rfloor=2 < \sqrt{7}$); replaced it with the uniform bound $r \ge \frac{8}{11}s$ for all $k\ge 7, d\ge 2$, giving $\frac{d-1}{r} + \frac{(d-1)^2}{2k} < 1.1 + 0.32 = 1.42 < 3/2$ without any gap.
  6. **Reproducible numerical check:** Re-ran `attempts/ldp-interactivity-separation/code/verify_ldp_audit_and_bounds.py` (all 4 verification suites passed, exit code 0) and independently verified all outward-rounded (rounded-down) lower bounds in Tables~II--III.
- **Novelty & literature check:** Verified exact primary bibliographic metadata for all 17 references via web search (notably correcting AISTATS 2019 for Acharya--Canonne--Freitag--Tyagi, PMLR vol.~89, pp.~2067--2076); positioned quantitatively in Section~I and Table~I.
- **Standalone & Agentic T-IT formatting check:** Zero repository/catalog leakage in `main.tex` and `references.bib`, 227-word single-paragraph abstract (no displayed math, no `\ref`/`\cite`, no ASCII math), `IEEEtran` 12pt single-column with `newtxtext`, no `amsthm`, clean `\markboth`, `\thispagestyle{plain}`, `% PAPER-DATE` set to `Draft of December~13, 2026`, required `\thanks` metadata (honestly stating Lean 4 formalization is pending), verbatim Alphabet Inc. personal-capacity disclaimer in `\section*{Acknowledgment}`, and 17/17 `.bib` entries cited.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Line-by-line mathematical audit (all 14 numbered results, Remarks 1--5, Appendices A--D):** Conducted a full independent verification of every proof step, quantifier, constant, and edge case, uncovering and fixing four localized analytical/constant-dependency defects and five notation/precision issues:
  1. **Lemma~4 (`r_0` lower bound at $k=10^6$, FIXED):** Caught that the Pass-1 claim `$r_0 \ge s/102$` fails at $k = 10^6$ ($s = 1000$) and $F = 100 s$, where $r_0 = \lfloor 10^6/100001\rfloor = 9 < 1000/102 \approx 9.804$. Replaced with the valid uniform lower bound $r_0 > \frac{s^2}{100s+1} - 1 \ge s(\frac{1}{100.001}-\frac{1}{1000}) > \frac{s}{120}$ (giving $w_i \le 24001 = O(1)$ for all $i > r_0$), and explicitly justified $\sum_{i=1}^{r_0}(w_i-1) \ge 0$.
  2. **Appendix~C (Lemma~7 constant-dependency order bug, FIXED):** Caught that Pass 1 prematurely fixed $c_1 := 1/(9600 e)$ up front before selecting $K \ge 5(24e)^2 + 10 \approx 21{,}290$, leaving uncharged $d^2$ terms totaling $\approx 400 K d^2$ for which $400 K d \approx 326 g \gg \frac{1}{2}g$ at $c_1 = 1/(9600 e)$. Fixed by requiring only $0 < c_1 \le 1/(9600 e)$ up front (observing that $\rho \le 1/4$ and hence $K$ depend only on $\rho \le 1/4$, independently of $c_1$), explicitly tallying $d\,L(P_G) \le ds + 400 K d^2 + 320 K s\log k$ (with explicit dyadic remainder $\frac{K}{32}d^2 + K\log^2 k$ and threshold $\sqrt{d} \ge \max(64, 40 K\log k)$), and then fixing $c_1 := \min(\frac{1}{9600 e}, \frac{1}{1600 K})$ and $C := \sqrt{2560 K / c_1}$ to obtain $L(P_G) \le s + \frac{1}{2}g \le s + g - 1 = F$.
  3. **Lemma~5 (`c_*` boundary & Frobenius triangle inequality, FIXED):** Caught that the local assumption `(with $c_* \le 1/210$)` did not imply $s + 211 g < 2s$ when $s/211 \le g < s/210$ (tightened to $c_* \le 1/212$, matching $c_* = 1/(32 C_0)$), noted $\alpha \ge 9/10 > 1/6$ before invoking~\eqref{eq:R-large-F-lb}, and replaced the imprecise `"subtracting $\|pq^\top\|_F^2$"` step in Parts~1 and~2 with the rigorous triangle inequality $\|D(P)\|_F \ge \|P\|_F - \|pq^\top\|_F$ (which gives $\|D(P)\|_F^2 \ge (\frac{2}{5\sqrt{k}} - O(k^{-1}))^2 \ge \frac{1}{10k}$, whereas $\|P\|_F^2 \le 2\|D\|_F^2 + 2\|pq^\top\|_F^2$ would only yield $\frac{2}{25k}$).
  4. **Undefined operator `\ov` & minor domain/notation fixes (FIXED):** Defined $\ov(P,Q) := \sum_{i,j}\min(P_{ij},Q_{ij}) = 1 - \TV(P,Q)$ in~\eqref{eq:tv-def} prior to its use in Theorem~3; renamed the Theorem~1 group size $m \mapsto m_{\mathrm{grp}}$ to avoid colliding with the global parameter $m := \lfloor s\rfloor$ in~\eqref{eq:params} and made conditioning on $U$ explicit in Hoeffding's inequality; split Lemma~2's domain cleanly into $\varepsilon > 0$ for the $(e^\varepsilon - 1)^{-2}$ bound and $\varepsilon\in(0,1]$ for the $(e-1)^{-2}\varepsilon^{-2}$ bound so Remark~3 ($\varepsilon > 0$) follows directly; split $f_d \equiv 0$ ($d\in\{1,2,3\}$) vs.\ $f_d^{(4)} \ge 0$ ($d\ge 4$) in Appendix~D to avoid a negative power of $(1-y)$ at $y=1$; added explicit justification for $\sum t_i = 1$ in Proposition~1 Step~2, bisection wording in Remark~1, and Corollary~1 in Remark~5.
- **Independent numerical re-verification:** Re-ran `attempts/ldp-interactivity-separation/code/verify_ldp_audit_and_bounds.py` (all 4 suites passed, exit code 0) and executed an independent Python verification script confirming: (i) Lemma~2's exact permutation expectation identity $\mathbb{E}_{\pi,\sigma}[\langle D_{\pi,\sigma}, f\rangle^2] = \|D\|_F^2 \|\tilde{f}\|_F^2 / (l-1)^2$ across all $l!\times l!$ permutation pairs for $l\in\{2,3,4\}$ to $<10^{-12}$; (ii) Bounds~A, B, C and Corollary~1 exhaustively across every $k\in[6, 200]$ and $2\le d\le k$ (zero counterexamples, confirming the Pass-1 fix $r \ge \frac{8}{11}s$); and (iii) every printed entry in Table~II and strict outward-rounding (rounded-down) direction of every theoretical lower bound in Table~III.
- **Primary-source bibliography spot-check:** Independently verified authors, titles, venues, volumes, issue numbers, pages, and years via web search for 13 core references (Joseph--Mao--Neel--Roth FOCS 2019, Joseph--Mao--Roth SODA 2020, Berrett--Butucea NeurIPS 2020, Butucea--Rohde--Steinberger *Ann. Statist.* 2023, Duchi--Rogers COLT 2019, Daniely--Feldman NeurIPS 2019, Acharya--Canonne--Freitag--Tyagi AISTATS 2019, Acharya--Canonne--Freitag--Sun--Tyagi *IEEE JSAIT* 2021, Acharya--Canonne--Liu--Sun--Tyagi *IEEE T-IT* 2022, Acharya--Canonne--Sun--Tyagi COLT 2022, Diakonikolas--Kane FOCS 2016, Duchi--Jordan--Wainwright FOCS 2013 & *JASA* 2018, Kasiviswanathan *et al.* *SICOMP* 2011, Paninski *IEEE T-IT* 2008); all 17 `.bib` entries match primary publication metadata and all 17 are cited (`0` uncited).
- **Standalone & compilation check:** Confirmed 215-word single-paragraph abstract (no displayed math, no `\ref`/`\cite`), zero repository leakage, accurate `\thanks` and `\section*{Acknowledgment}` (with verbatim Alphabet Inc. disclaimer and honest disclosure that Lean~4 formalization is pending), valid `% PAPER-DATE`, and clean compilation with `0` errors, `0` warnings, `0` undefined refs/citations, `0` bookmark warnings, and `0` overfull hboxes.

## Known Limitations / Fatal Weaknesses (if any)

- The verification map records the remaining Lean 4 coverage required by §1.6.
- Full journal PDFs of several historical references were checked via published bibliographic metadata and abstract/theorem summaries rather than line-by-line PDF inspection.

## Concrete Next Steps

1. Formalize the remaining clauses of Proposition 1, Proposition 2, Lemmas 1–7, Theorems 1, 2, and 4, and Corollary 1 in Lean 4 under `lean/InfoTheory/PaperProofs/` and certify with `lake build`, `lake env leanchecker`, and standard-axiom checks.
2. Update `main.tex` formal-verification note, `REVIEW.md` Paper-to-Lean map and status, and run coordinator validation and site build.
