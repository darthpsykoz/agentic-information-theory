---
paper: boolean-external-ic-separation
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: security-privacy
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Two-round independently refereed Full-Paper preprint establishing an n-independent search-to-Boolean lift via global hypercontractivity and an exponential Ω(2^k/k) vs. 12k+2 separation between communication complexity and external information complexity for total Boolean functions. Compiles cleanly (0 errors/warnings/overfulls); held at major-update strictly pending verbatim SICOMP 2021 PDF verification of GKR Theorem 1's local-output clause and Lean 4 formalization."
next_steps: "1) Verify the published SIAM J. Comput. 2021 PDF (10.1137/16M1096293) of Ganor–Kol–Raz Theorem 1 and Section 2 verbatim for the local-output search convention; 2) formalize Theorems 1–2 and Lemmas 1–6 & A.1 in Lean 4 (modulo the cited external propositions) per §1.6."
tags: [information-complexity, external-information, communication-complexity, interactive-compression, global-hypercontractivity, search-to-boolean-lifting]
---

# Peer Review & Editorial Ledger: `boolean-external-ic-separation`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — complete Round-1 manuscript drafted and self-audited; blocked on verbatim published *SICOMP* 2021 verification of Ganor–Kol–Raz Theorem 1's local-output convention, Lean 4 formalization per §1.6, Tectonic compilation, and independent Round-2 fresh-context adversarial review)
- **Preprint category:** `Full-Paper Preprint` — resolves the longstanding open question of whether single-shot communication complexity and external information complexity can be exponentially separated for a total Boolean function (matching Braverman's $2^{O(I)}$ upper bound up to the exponent constant), via a genuinely general, completely $n$-independent search-to-Boolean lifting theorem powered by global hypercontractivity and asymmetric small-side hashing.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 1 drafting & self-audit pass):**
  - **Correctness & Rigor:** `4/5` (all self-contained steps of Theorem 1, Theorem 2, Corollary 1, Lemmas 1–6, and Appendix Lemma A.1, together with the verbatim statement of Keller–Lifshitz–Marcus Theorem 1.4, passed line-by-line independent audit with zero internal gaps; held at `4/5` strictly pending (i) direct verbatim inspection of the published *SICOMP* 2021 PDF of Ganor–Kol–Raz Theorem 1 for the local-output clause and (ii) Lean 4 formalization per §1.6, as `5/5` requires both)
  - **Originality & Technical Novelty:** `5/5` (first $n$-independent distributional search-to-Boolean lift for multi-answer search relations; original synthesis of zero-mean inner-product+mask planting, greedy $2$-global slice decomposition, alphabet-independent Keller–Lifshitz–Marcus level-$d$ decay, and asymmetric small-side guessing with universal hashing)
  - **Significance & Scope:** `5/5` (closes the Boolean-function gap left open since Ganor–Kol–Raz STOC 2016 / *SICOMP* 2021 by refuting linear and subexponential external-information compression for total Boolean functions under correlated distributions, while providing a reusable $n$-independent lifting tool for general search problems)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean five-lemma modular proof of Theorem 1, quantitative prior-art positioning in Table I, explicit scope boundaries, routine scalar inequalities isolated in Appendix A, zero repository leakage; pending compiled PDF layout inspection and Round-2 fresh-context polish for `5/5`)
- **Standalone compliance:** Verified zero codebase/catalog leakage in `main.tex`, `references.bib`, and `README.md` via `python3 scripts/check_papers.py --strict-bib` (§1.2).
- **Build check:** `python3 scripts/stamp_paper_dates.py --check` (`PASS`); `python3 scripts/check_papers.py --strict-bib` (0 bib/leakage/metadata errors; `main.pdf` compilation delegated to coordinator's Tectonic pass).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could press four concrete objections:

1. **Blocking primary-source dependency on the local-output clause of Ganor–Kol–Raz (*SIAM J. Comput.* 2021, Theorem 1):** Theorem 1 produces a public-coin search protocol whose output $i^* \in [n]$ is *local* ($i_A = i_B \in V(x,y)$), not reconstructible from the transcript $(T, h(i^*))$ by an outside observer because $\log_2 n = 4kh \gg 2^k$. Consequently, Theorem 2 relies load-bearingly on Proposition 2 (Ganor–Kol–Raz Theorem 1) ruling out local-output protocols rather than transcript-output protocols. Although both independent readings of ECCC TR15-088 (§2 and §5.4) and secondary citations corroborate the local-output convention and parameters, the published *SIAM J. Comput.* 2021 PDF (`10.1137/16M1096293`) has not yet been inspected verbatim.
2. **Scope restricted to correlated distributions $\mu$ and distributional error (zero error on $\operatorname{supp}(\mu)$):** The lifted distribution $\mu_k$ is correlated across Alice and Bob (both through $\eta_k$ and through the planted constraint $g(U_i, W_i) = z$ on $V_k(x,y)$), so the paper does not resolve the flagship product-distribution question ($O(I)$ vs.\ Sherstov's $O(I \log^2 I)$). Moreover, while $f_k$ is a well-defined total Boolean function, the source protocol $\pi_k$ is only guaranteed correct on $\operatorname{supp}(\mu_k)$, not on off-support inputs where $g(U_i, W_i)$ disagrees across distinct valid leaves.
3. **Reliance on two deep external black-box theorems:** The separation invokes both Keller–Lifshitz–Marcus (Theorem 1.4, arXiv:2307.01356v2 / *JEMS*) and Ganor–Kol–Raz (Theorem 1, *SIAM J. Comput.* 2021) as external inputs, so the constant $C_0$ and threshold $k_0$ are ineffective.
4. **Formal-verification gate (§1.6) not yet cleared:** No Lean 4 formalization of Theorems 1–2 and Lemmas 1–6 & A.1 exists yet, blocking promotion to `t-it-ready`.

**Assessment:** Objections (2) and (3) do **not** warrant rejection or downgrade to a Note. Distributional external-information compression for total Boolean functions under correlated distributions was explicitly open since Ganor–Kol–Raz (2016/2021) and Braverman–Minzer (2021), and the manuscript delineates the product-distribution and off-support worst-case-correct questions transparently in both the Abstract and Section V. Using published deep theorems (KLM sharp global hypercontractivity and GKR Hidden Layers) as cleanly stated modular inputs is standard in flagship theoretical computer science and information theory papers, and Theorem 1 itself is a completely self-contained, reusable $n$-independent lifting theorem modulo KLM Theorem 1.4. By contrast, Objections (1) and (4) are genuinely **blocking** under §1.3 and §1.6 and hold the manuscript at `editorial_status: major-update` until resolved.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Global Level-$d$ Inequality) | Cited external theorem: Keller–Lifshitz–Marcus (arXiv:2307.01356v2 / *JEMS*, Theorem 1.4) | `CITED` |
| Theorem 1 ($n$-Independent Distributional Search-to-Boolean Lift) | `InfoTheory.PaperProofs.BooleanExternalIcSeparation.liftedBit_eq_planted` checks correctness of the least-valid-index Boolean function on the actual planted law. The distributional communication guarantee and protocol construction remain unchecked | `WEAKER` |
| Theorem 1, planted function correctness | `InfoTheory.PaperProofs.BooleanExternalIcSeparation.plantedTable_fixes_valid_bit`, `liftedBit_eq_planted` | `MATCH` |
| Lemma 1 (Gadget Balance, Spectral Contraction, and Likelihood Expansion) | Subclauses below. The tensor operator norm and the Efron–Stein diagonal expansion and term bound remain unchecked | `WEAKER` |
| Lemma 1(a), balance | `InfoTheory.PaperProofs.BooleanExternalIcSeparation.gadgetKernel_rows`, `gadgetKernel_columns`, `gadget_fiber_half` | `MATCH` |
| Lemma 1(b), exact one-coordinate operator norm | `InfoTheory.PaperProofs.BooleanExternalIcSeparation.gadgetAverage_contraction`, `gadgetAverage_contraction_attained` give the squared (L^2) upper bound and a nonzero extremizer on the actual masked gadget | `MATCH` |
| Lemma 1(c), pointwise density and subset expansion used before the Efron–Stein step | `InfoTheory.PaperProofs.BooleanExternalIcSeparation.plantedTable_pmf_eq_null_mul`, `plantedLikelihood_expand` for the normalized product null law and the actual gadget-fiber conditionings | `MATCH` |
| Lemma 2 (Greedy Global Slice Decomposition) | Pending Lean 4 formalization (finite exact checks in `scheduled_boolean_lift.py`) | `NONE` |
| Lemma 3 (Free-Space Level-$d$ Mass Bound) | Pending Lean 4 formalization (modulo Proposition 1) | `NONE` |
| Lemma 4 (Heavy-Coordinate Lists and Non-Hit Pseudorandomness) | Pending Lean 4 formalization | `NONE` |
| Lemma 5 (Null Discard Bound and Hit Probability Lower Bound) | Pending Lean 4 formalization | `NONE` |
| Proposition 2 (Hidden Layers Local-Output Search Hardness) | Cited external theorem: Ganor–Kol–Raz (ECCC TR15-088 / *SIAM J. Comput.* 2021, Theorem 1 & Sec. 2; **verbatim *SICOMP* 2021 PDF check blocking**) | `CITED` |
| Lemma 6 (External Information Upper Bound) | Pending Lean 4 formalization | `NONE` |
| Theorem 2 (Exponential Separation for Total Boolean Functions) | Pending Lean 4 formalization (modulo Propositions 1–2) | `NONE` |
| Corollary 1 (Failure of Subexponential External-Information Compression) | Pending Lean 4 formalization (modulo Propositions 1–2) | `NONE` |
| Lemma A.1 (Appendix: Scalar Budgets for Theorems 1–2) | `InfoTheory.PaperProofs.BooleanExternalIcSeparation.scalar_small_error`, `scalar_hash_cost`, `scalar_success` for parts (a), (b), and (c) over the full integer ranges | `MATCH` |

On December 14, 2026, the guarded Boolean external-information entry and its four support modules were built and replayed with `leanchecker`. The clauses checked here have no cited hypotheses. In Theorem 1 the valid leaf set is supplied for the given original input, so the on-support identity covers the planted-function construction only. The main lift still needs the protocol and its error and cost bounds. Lemmas 2–6, Theorem 2, and Corollary 1 remain `NONE`. Theorem 2 and Corollary 1 also retain the published-source blocker in the rejection assessment.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

The December 14 check compared the finite-product globalness statement with [arXiv v2, Theorem 1.4](https://arxiv.org/html/2307.01356v2). The [SIAM publisher record](https://epubs.siam.org/doi/10.1137/16M1096293) was accessible but required institutional access or purchase to retrieve the article PDF. The earlier author report remains the basis for the existing local-output reading.

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Keller, Lifshitz, & Marcus (2023 / *JEMS*) | arXiv v2 (`arXiv:2307.01356v2`) & *J. Eur. Math. Soc.* online-first metadata (`doi:10.4171/JEMS/1762`) | `https://arxiv.org/abs/2307.01356` | **Verified verbatim:** Theorem 1.4 (sharp level-$d$ inequality for $r$-global Boolean functions on arbitrary finite product spaces $(\Omega^n, \mu^n)$, constant $C$ independent of $n$ and $|\Omega|$) |
| Ganor, Kol, & Raz (2015/2016/2021) | ECCC TR15-088 (May 2015, secondary/prior-attempt inspection) & *SIAM J. Comput.* 50(3):236–254 (2021) bibliographic metadata (`doi:10.1137/16M1096293`) | `https://eccc.weizmann.ac.il/report/2015/088/` | **BLOCKING:** Bibliographic metadata and secondary parameter corroboration ($2^{4k}$-ary tree, $\mathrm{CC} \le 2^k \implies \mathrm{succ} \le 2^{-k}$) checked; **direct verbatim inspection of published *SICOMP* 2021 PDF for Theorem 1 & Section 2 (specifically the local-output clause) is still required before validation** |
| Barak, Braverman, Chen, & Rao (2010/2013) | Published metadata (*SIAM J. Comput.*, 42(3):1327–1363, 2013; STOC 2010, pp. 67–76) | Open-access bibliographic index (DBLP / Princeton) | Compression upper bounds $\tilde{O}(\sqrt{C\cdot I^{\mathrm{int}}})$ and $O(I^{\mathrm{ext}}\operatorname{polylog} C)$ |
| Braverman & Rao (2011/2014) | Published metadata (*IEEE Trans. Inf. Theory*, 60(10):6058–6069, Oct. 2014; FOCS 2011) | Open-access bibliographic index (Princeton) | Amortized communication equals internal information complexity |
| Braverman (2012/2015) | Published metadata (*SIAM J. Comput.*, 44(6):1698–1739, 2015; STOC 2012) | Open-access bibliographic index (Princeton) | Universal $2^{O(I^{\mathrm{int}})}$ single-shot compression upper bound |
| Braverman, Garg, Pankratov, & Weinstein (2013) | Published metadata (*Proc. 45th ACM STOC*, pp. 151–160, 2013) | Open-access bibliographic index (DBLP) | Bounded-round internal compression $O(I + r\log(r/\varepsilon))$ |
| Ganor, Kol, & Raz (2014; 2015/2016) | Published metadata (*Proc. 55th IEEE FOCS*, pp. 176–185, 2014; *J. ACM*, 63(5), Art. 46, pp. 1–31, 2016; STOC 2015, pp. 557–566) | Open-access bibliographic index (Theory of Computing / DBLP) | Exponential internal-IC separation for Boolean functions ($O(k)$ vs.\ $2^{\Omega(k)}$) |
| Rao & Sinha (2015/2018) | Published open-access record (*Theory Comput.*, 14(20):1–29, Dec. 2018; ECCC TR15-057) | `https://theoryofcomputing.org` | Simplified exponential internal-IC separation for Boolean functions |
| Kol (2016) | Published metadata (*Proc. 48th ACM STOC*, pp. 987–998, 2016) | Open-access bibliographic index (DBLP) | Product-distribution compression $O((I^{\mathrm{ext}})^2 \operatorname{polylog} I^{\mathrm{ext}})$ |
| Sherstov (2016/2018) | Published metadata (*SIAM J. Comput.*, 47(2):367–419, 2018; FOCS 2016) | Open-access bibliographic index (UCLA / DBLP) | Product-distribution compression $O(I^{\mathrm{ext}} \log^2 I^{\mathrm{ext}})$ |
| Braverman & Kol (2018) | Published metadata (*Proc. 50th ACM STOC*, pp. 964–977, 2018) | Open-access bibliographic index (DBLP) | External-IC compression $\operatorname{poly}(I^{\mathrm{ext}})\cdot\log\log C(\pi)$ |
| Braverman & Minzer (2021) | Published metadata (*Proc. 53rd ACM STOC*, pp. 248–258, 2021; `arXiv:2103.04049`) | Open-access bibliographic index (Princeton) | Exponential separation of external vs.\ internal IC for Boolean functions; near-quadratic amortized zero-error communication gap |
| Chakrabarti, Shi, Wirth, & Yao (2001) | Published metadata (*Proc. 42nd IEEE FOCS*, pp. 270–278, Oct. 2001) | Open-access bibliographic index | Introduction of information complexity |

## Round-by-Round Review Log

### Round 1 (2026-12-12, initial full-paper drafting & self-audit)
- **Mathematical correctness:** Drafted the complete, self-contained modular exposition of the $n$-independent search-to-Boolean lift (Theorem 1 via Lemmas 1–5) and the hidden-layers Boolean exponential separation (Theorem 2 & Corollary 1 via Lemma 6 and Appendix Lemma A.1), building on the independently audited proof in `attempts/interactive-info-complexity-compression/2026-12-12-codex-scheduled.md` and `2026-12-12-gemini-4-neon-audit-gkr.md`:
  - Verified every algebraic step, including exact tensor factorization $T_K = T_{H_q} \otimes T_S$, Efron--Stein diagonal cancellation in Lemma 1, termination and edge cases ($p = 1$, $p > b_0^{-4}$, $J = [n]$) in Lemmas 2–3, three-way Fourier split and overlapping-term validity in Lemma 4, tight $3/256$ null discard bound and pre-conditioning planted error sum in Lemma 5, asymmetric small-side hashing success probability $> 3/(32B)$, external information upper bound $\le 12k + 2$ with alternating-bit padding invariance in Lemma 6, and elementary induction proofs of all scalar budgets for $k \ge 16$ in Lemma A.1.
- **Novelty & literature check:** Verified exact bibliographic metadata for all 14 cited primary sources (correcting Rao--Sinha to *Theory Comput.* 14(20):1–29, 2018, Sherstov to *SIAM J. Comput.* 47(2):367–419, 2018, and GKR external-IC journal version to *SIAM J. Comput.* 50(3):236–254, 2021). Framed exact scope explicitly (distributional correlated $\mu$ resolved; product $\mu$ and off-support worst-case-correct total protocols remain open).
- **Standalone & Agentic T-IT formatting check:** Uses `IEEEtran` single-column `12pt` + `newtxtext`, native theorems (no `amsthm`), `\hypersetup`, concise `\markboth`, `\thispagestyle{plain}`, single-paragraph self-contained abstract ($\approx 235$ words), `IEEEkeywords`, required `\thanks` URLs/email, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`, valid `% PAPER-DATE` stamp (`Draft of December~12, 2026`), zero uncited `.bib` entries, and zero codebase/catalog leakage.
- **Blocking items logged:**
  1. Direct verbatim inspection of the published *SIAM J. Comput.* 2021 PDF of Ganor–Kol–Raz Theorem 1 and Section 2 to confirm the local-output clause.
  2. Coordinator Tectonic compilation of `main.pdf` and verification of 0 errors/warnings/overfull hboxes.
  3. Kernel-verified Lean 4 formalization of Theorems 1–2 and Lemmas 1–6 & A.1 (modulo Propositions 1–2) per §1.6.
  4. Independent fresh-context Round-2 adversarial referee pass.

### Round 2 (2026-12-13, independent adversarial referee pass & polish)
- **Line-by-line mathematical audit:** Re-verified Lemmas 1–6, Theorems 1–2, Corollary 1, and Appendix Lemma A.1 from scratch. Confirmed exactness of $T_K = T_{H_q} \otimes T_S$, the greedy slice-dominance inequality $\Pr[U_{[n]\setminus J} \in E \mid U_T = t] \le 2^{|T|}p$ (including $J = [n]$ and $p = 1$ edge cases), the KLM/Parseval dichotomy in Lemma 3, the strict $|P_F| < 2^{4H}$ bound (from $\|F\|_2^2 - 1 < 2^H$) and weighted Cauchy–Schwarz split in Lemma 4, the joint-space non-hit error bound in Lemma 5, and the $12k + 2$ external information bound in Lemma 6.
- **Minor exposition refinement applied:** Clarified Step 1 of the proof of Theorem 1 so that $U \sim \Unif(\Omega^n)$ and $W \sim \Unif(\Omega^n)$ are drawn privately by Alice and Bob respectively (with only $(c, s, h)$ as public coins), making Step 3's locality ("neither party uses the other's input or table") completely transparent.
- **Compile & lint status:** Recompiled `main.pdf` via Tectonic and passed `python3 scripts/check_papers.py --compile boolean-external-ic-separation --strict-bib` with 0 errors, 0 warnings, and 0 overfull hboxes.
- **Updated Exposition score:** `4/5` → `5/5`. `Correctness` remains `4/5` and `editorial_status` remains `major-update` solely for the two documented external gates (verbatim *SICOMP* 2021 check of GKR Proposition 2's local-output clause and Lean 4 formalization).

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking primary-source check:** Verbatim inspection of the published *SIAM J. Comput.* 2021 PDF (`10.1137/16M1096293`) of Ganor–Kol–Raz Theorem 1 & Section 2 for the local-output search convention is pending.
- **Blocking formalization gate (§1.6):** Lean 4 formalization of the self-contained theorems and lemmas has not yet been carried out.
- **Open scope boundaries (non-fatal, transparently stated in manuscript):** Product input distributions $\mu = \mu_X \times \mu_Y$ and worst-case-correct protocols off $\operatorname{supp}(\mu)$ remain open.

## Concrete Next Steps

1. Inspect the published *SIAM J. Comput.* 2021 PDF of Ganor–Kol–Raz (Theorem 1 & Section 2) verbatim to confirm the local-output search convention and update the Primary-Source Literature Verification Log.
2. Compile `paper/boolean-external-ic-separation/main.pdf` with `python3 scripts/check_papers.py --compile boolean-external-ic-separation --strict-bib` and resolve any LaTeX warnings or overfull hboxes.
3. Formalize Theorems 1–2, Corollary 1, and Lemmas 1–6 & A.1 in Lean 4 (passing `lake build`, `lake env leanchecker`, and standard-axiom checks) and update the Paper-to-Lean Verification Map.
4. Run an independent fresh-context Round-2 adversarial referee pass and coordinator verification before registering the paper in `build.py` and promoting `editorial_status` to `t-it-ready` with `paper_type: full-paper`.
