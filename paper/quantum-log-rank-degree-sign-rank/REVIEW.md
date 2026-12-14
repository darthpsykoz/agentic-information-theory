---
paper: quantum-log-rank-degree-sign-rank
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: quantum-info
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Passed Pass-2 independent fresh-context adversarial mathematical, numerical, and primary-source audit (6 defects caught and fixed); held at major-update strictly pending Lean 4 kernel verification per §1.6."
next_steps: "Formalize Lemmas 1-3, Theorems 1-3, and Corollaries 1-2 in Lean 4 under lean/InfoTheory/PaperProofs/, pass lake build and leanchecker with standard axioms only, sync verify_quantum_log_rank_audit.py to generate Table II and 1<=d<=100, and run coordinator verification."
tags: [quantum-log-rank, communication-complexity, low-degree-polynomials, approximate-sign-rank, parseval-identity, chebyshev-polynomials]
---

# Peer Review & Editorial Ledger: `quantum-log-rank-degree-sign-rank`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Pass 2 fresh-context adversarial referee audit completed; held strictly pending Lean 4 formalization gate §1.6)
- **Preprint category:** `Full-Paper Preprint` — confirmed in Pass 2 on contribution depth (not page count): synthesizes four cohesive analytical advances on a central open problem in quantum communication complexity: (i) a general quantum list-sampling POVM architecture removing XOR symmetry together with a pointwise-free derivative projection-error doubling recurrence, (ii) Parseval last-step collapse saving a quantum round and sharpening the $L^2$ tolerance $4\times$ (plus a zero-error exact-rank protocol and exact $d=1$ threshold), (iii) a quadratic $1/\gamma$ margin speedup for $\gamma$-approximate sign rank via an explicit Chebyshev-integral polynomial, and (iv) a matching exponential $2^{1-d}$ inner-product obstruction bracketing the critical threshold within a factor of $128$.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Pass 2 independent fresh-context adversarial referee):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs, POVM/communication accounting, hybrid telescoping, Chebyshev integral bounds, inner-product obstruction, and Table II numerical entries independently verified line by line after fixing 6 Pass-2 catches; held below `5/5` solely because Lean 4 kernel verification per §1.6 is pending)
  - **Originality & Technical Novelty:** `4/5` (removes XOR symmetry via random-list POVM + pointwise-free $L^2$ error doubling + Parseval last-step collapse + explicit Chebyshev-integral sign-rank speedup + tight $2^{1-d}$ threshold bracket)
  - **Significance & Scope:** `4/5` (advances the quantum log-rank conjecture to all one-sided degree $d=O(\log\log r)$ without XOR symmetry and delineates the sharp $L^2$ boundary separating tractable low-degree approximate rank from the refuted general quantum log-approximate-rank conjecture)
  - **Clarity, Conciseness & Exposition:** `4/5` (accurate quantitative Section I prior-art table after Pass-2 attribution fixes, clear proof roadmaps, routine concentration and integral algebra cleanly placed in Appendices A--B, exact rational $\varepsilon$ entries in Table II, zero repository leakage)
- **Standalone compliance:** `Zero codebase/catalog leakage verified (Pass 2)`
- **Build check:** `check_paper(Path("paper/quantum-log-rank-degree-sign-rank"), do_compile=True)` and raw `tectonic -X compile main.tex` — verified clean (0 errors, 0 warnings, 0 undefined refs/citations, 0 hyperref bookmark warnings, 0 overfull hboxes).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE Transactions on Information Theory* Associate Editor could mount two substantive objections:
1. **Exponential $2^{d-1}$ dependence on degree $d$:** The quantum communication bound $O(2^{d-1}\log(R+2))$ only proves the quantum log-rank conjecture up to $d = O(\log\log(r+2))$, leaving even $d = \Theta(\log r)$ unresolved, and mirrors the $2^d$ factor already present in Zhang's 2014 XOR protocol. Thus a skeptical referee could argue that the work belongs in a **Note Preprint** unless the removal of XOR symmetry, the $L^2$/sign-rank robustness, and the matching $2^{1-d}$ obstruction collectively meet the Full-Paper bar.
2. **Classic Chebyshev sign-approximation roots:** The $\Theta(\gamma^{-1}\log(1/\varepsilon))$ degree for uniform polynomial approximation of $\operatorname{sgn}(u)$ on $[-1,-\gamma]\cup[\gamma,1]$ is well known in approximation theory (Eremenko--Yuditskii 2007, Sherstov 2013), so Lemma 3's value lies in providing an elementary, self-contained explicit construction rather than a new approximation-theoretic optimum.

**Why this objection is overcome (Pass 2 referee assessment):**
- Removing XOR symmetry is genuinely non-trivial: as Remark 2 proves via quadratic bent functions, row translates can span $2^{2m}$ dimensions even at $d=2, R=1$, so Zhang's Fourier-support sampling breaks completely. Designing the Markov-truncated Frobenius-concentrated list-sampling POVM, proving the pointwise-free $L^2$ error-doubling identity, collapsing the final quantum round via Parseval's identity (yielding exact $\tau^*(1)=1$, $4\times$ sharper $L^2$ tolerance, and Las Vegas zero-error exact-rank evaluation), deriving the unified $\gamma$-margin sign-rank bound in sharp contrast to the refuted general quantum log-approximate-rank conjecture, and matching the $2^{-d}$ threshold up to a factor of $128$ via the inner-product witness form a cohesive multi-theorem architecture that clears the `Full-Paper Preprint` bar (`Novelty 4/5`, `Significance 4/5`, `Exposition 4/5`) once Lean 4 formalization raises `Correctness` to `5/5`.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Lean entry module is `InfoTheory.PaperProofs.QuantumLogRankDegreeSignRank`.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Quantum List-Sampling POVM) | Pending (`attempts/quantum-log-rank-conjecture/code/verify_quantum_log_rank_audit.py` numerical check only) | `NONE` |
| Lemma 2 (Derivative-Projection Recurrence) | `derivativeProjectionRecurrence` proves the dimension bound, degree drop including constant rows, and exact normalized projection-error recurrence for the actual binary cube. | `MATCH` |
| Theorem 1 (Parseval Last-Step Collapse) | The final Walsh-list argument is verified. The sequence of quantum measurements, hybrid probability estimates, and communication accounting remain to be formalized. | `WEAKER` |
| Theorem 1, Parseval mass and candidate list | `walshProjectionMass_sum`, `walshList_card_le`, and `walshList_mem_iff_error` prove the exact projected mass on the Walsh basis, the cardinality bound at the one-half cutoff, and the criterion for the signed row to be listed. | `MATCH` |
| Corollary 1 (Exact-Rank Zero-Error and degrees one and two) | The finite classical protocol in part (2) is verified. Its bit-length encoding, quantum comparison, and the quantum claims in parts (1) and (3) remain to be formalized. | `WEAKER` |
| Corollary 1(2), deterministic affine-row protocol | `degreeOne_publicList_protocol` gives an exact one-way encoder and decoder for every degree-one Boolean row using a public message alphabet of size at most $2R/(1-\tau)$. | `MATCH` |
| Lemma 3 (Chebyshev-Integral Sign Polynomial) | Pending (`attempts/quantum-log-rank-conjecture/code/verify_quantum_log_rank_audit.py` numerical check only) | `NONE` |
| Theorem 2 ($\gamma$-Approximate Sign Rank) | Pending | `NONE` |
| Corollary 2 ($\delta$-Approximate Real Rank) | Pending | `NONE` |
| Theorem 3 (Inner-product obstruction) | The positive gate-width rank-one calculation and input restriction are verified. Degree, the zero gate-width distance case, the quantum lower bound, and the threshold bracket remain to be formalized. The manuscript cites Cleve et al. for the quantum inner-product lower bound. | `WEAKER` |
| Theorem 3, witness distance for $d\ge 2$ and restriction to inner product | `gatedSignRow_error` and `gateComplementLine_rank_one` give the exact squared distance $2^{1-d}$ on the stated rank-one line. `gatedInnerProduct_restrict` gives the exact input restriction. | `MATCH` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Lovász--Saks (1988) | Published FOCS 1988 metadata | OpenAlex / Semantic Scholar | Log-rank conjecture formulation, pp. 81--90 |
| Paturi--Simon (1986) | Published *J. Comput. Syst. Sci.* vol. 33, no. 1, pp. 106--123 | Open bibliographic index | Unbounded-error communication vs. sign rank |
| Cleve--van Dam--Nielsen--Tapp (1999) | Published LNCS vol. 1509, pp. 61--74 / arXiv `quant-ph/9708019` | `https://arxiv.org/abs/quant-ph/9708019` | Bounded-error entanglement-assisted $Q^*(\mathrm{IP}_m)=\Omega(m)$ |
| Buhrman--de Wolf (2001) | Published CCC 2001, pp. 120--130 | Open bibliographic index | Quantum communication log-rank lower bound |
| de Wolf (2002) | Published *Theor. Comput. Sci.* vol. 287, no. 1, pp. 337--353 | Open bibliographic index | Entanglement-assisted quantum communication model & survey |
| Forster (2002) | Published *J. Comput. Syst. Sci.* vol. 65, no. 4, pp. 612--625 | Open bibliographic index | Sign-rank lower bound for inner product |
| Eremenko--Yuditskii (2007) | Published *J. Anal. Math.* vol. 101, pp. 313--324 | Open bibliographic index | Optimal polynomial degree for uniform $\operatorname{sgn}(x)$ approximation |
| Lee--Shraibman (2009) | Published *Found. Trends Theor. Comput. Sci.* vol. 3, no. 4, pp. 263--399 | DOI `10.1561/0400000040` | Approximate rank & log-approximate-rank conjecture |
| Nielsen--Chuang (2010) | 10th Anniversary Ed., Cambridge Univ. Press | Publisher catalog | POVMs, Kraus operators, shared entanglement |
| Sherstov (2011) | Published *SIAM J. Comput.* vol. 40, no. 6, pp. 1969--2000 | Open bibliographic index | Pattern matrix method and sign/approximate rank |
| Sherstov (2013) | Published *Theory Comput.* vol. 9, art. 18, pp. 593--615 | `https://theoryofcomputing.org` | Polynomial approximation of sign/step functions |
| Tsang--Wong--Xie--Zhang (2013) | Published FOCS 2013, pp. 658--667 | DBLP / open proceedings | Fourier sparsity and XOR log-rank |
| Zhang (2014) | Published SODA 2014, pp. 1878--1885 / author PDF | `https://www.cse.cuhk.edu.hk/~syzhang/papers/QbyLogrank.pdf` | Exact XOR bound $Q_E(g\circ\oplus)=O(2^d\log\|\hat{g}\|_0)$ |
| Gavinsky--Lovett (2014) | Published ICALP 2014, LNCS vol. 8572, pp. 514--524 | DBLP / arXiv | Log-rank reductions and equivalent formulations |
| Lovett (2016) | Published *J. ACM* vol. 63, no. 1, art. 1, pp. 1--9 | Open bibliographic index | $D(f)=O(\sqrt{r}\log r)$ |
| Hatami--Hosseini--Lovett (2018) | Published *SIAM J. Comput.* vol. 47, no. 1, pp. 208--217 | DOI `10.1137/17M1136869` | Structure of protocols for XOR functions |
| Sinha--de Wolf (2019) | Published FOCS 2019, pp. 966--981 | DOI `10.1109/FOCS.2019.00062` / arXiv | Refutation of quantum log-approximate-rank conjecture |
| Anshu--Boddu--Touchette (2019) | Published FOCS 2019, pp. 982--994 | DBLP / arXiv | Refutation of quantum log-approximate-rank conjecture |
| Chattopadhyay--Mande--Sherif (2020) | Published *J. ACM* vol. 67, no. 4, art. 23, pp. 23:1--23:28, Aug. 2020 | DBLP / ACM DL metadata (verified Pass 2) | Refutation of classical log-approximate-rank conjecture |
| Hatami--Hosseini--Meng (2023) | Published STOC 2023, pp. 463--471 | arXiv / ACM proceedings | Borsuk--Ulam lower bound for sign-rank |
| Sudakov--Tomon (2025) | Published *Math. Program.* vol. 212, no. 1--2, pp. 567--579 | DOI `10.1007/s10107-024-02117-9` | $D(f)=O(\sqrt{r})$ via matrix discrepancy |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass 1 drafting and self-audit)
- **Mathematical correctness:** Audited every lemma, theorem, boundary case ($d=1$, $d=2$, $\gamma=1$ vs. $\gamma\in(0,1)$, $e_0=0$ vs. $e_0>0$, $\mathcal{K}=\emptyset$, $D=1$), POVM validity, hybrid telescoping step, and outward-rounding direction.
- **Issues identified & resolved during Pass 1 drafting:**
  1. Tightened the classical Parseval message bit-count ceiling in Theorem 1 from the loose $+2$ without ceiling to the exact $\lceil \log_2(4 D_{d-1})\rceil \le \lceil 2^{d-1}\log_2(R+1)\rceil + 2$, and confirmed that no extra abort symbol is needed in Phase 2 (since $0\in\mathcal{L}_{d-1}$ is nonempty and $e_{d-1}>1/2$ is already counted as an error).
  2. Strengthened the $d=1$ boundary case in Corollary 1(2): Parseval's identity yields a deterministic one-way classical protocol of $\lceil\log_2(2R/(1-\tau))\rceil$ bits for *every* $\tau\in[0,1)$, proving the exact threshold $\tau^*(1)=1$ in Theorem 3.
  3. Clarified the $d=1$ obstruction in Theorem 3 using the genuine $1$-dimensional subspace $V=\operatorname{span}\{\mathbf{1}\}$ (avoiding $R=0$ from the zero function) and proved exact minimization at $c=1$ for $d\ge 2$.
  4. Verified that in the exact-rank case ($e_0=0$), $e_k=0$ holds deterministically for *all* shifts (not just in expectation), making the protocol strictly zero-error (Las Vegas) with abort probability $<0.01$.
  5. Replaced the loose Hoeffding baseline ($121$ at $d=10, \gamma=0.5$) in Table II with the tightest fair same-target Hoeffding majority degree $L_{\mathrm{H}}(\gamma,\varepsilon)=\min\{L\text{ odd}:2e^{-L\gamma^2/2}\le\varepsilon\}$ at identical $\varepsilon=2^{-d/2}/8$, rounding all printed upper bounds up and speedup ratios down.
- **Standalone & Agentic T-IT formatting check:** Confirmed zero repository leakage, single-paragraph 200-word abstract, `IEEEkeywords`, exact `\thanks` and Alphabet Inc. Acknowledgment metadata, honest pending-Lean disclosure, and 21/21 cited verified BibTeX entries.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
- **Line-by-line mathematical verification:** Audited Definition 1, Lemmas 1--3, Theorems 1--3, Corollaries 1--2, Remarks 1--3, and Appendices A--B in full:
  - **Lemma 1 & Appendix A:** Verified exact unit normalization $\frac{1}{2}+\frac{1-e}{2}+\frac{e}{2}=1$ of $|\psi_s\rangle$ in $\mathcal{H}=(\mathbb{C}^2\otimes\mathbb{C}^D)\oplus\mathbb{C}|\mathrm{fail}\rangle$ ($\lceil\log_2(2D+1)\rceil$ qubits), POVM validity on $\mathcal{E}_{\mathrm{pass}}$ (including $e=0$ and $\mathcal{K}=\emptyset$), exact Born probabilities $(1+b\,p(z_i))^2/(4m(1+\eta))$, classical reply cost $\lceil\log_2(2\lceil D^2/\eta^4\rceil+1)\rceil$ bits, Frobenius concentration $\Pr(\neg\mathcal{E}_{\mathrm{pass}})\le\eta$, and extended-space coupling $\TV(P_{\mathrm{actual}},P_{\mathrm{ideal}})\le 3\eta+\sqrt{2e}$.
  - **Lemma 2:** Verified $\mathbf{1}\in W_t$, $\dim(W_t)\le D^2$, degree drop over $\mathbb{F}_2^n$, and exact error-doubling identity $\mathbb{E}_t[e(t)]\le 1-(1-e)^2\le 2e$.
  - **Theorem 1 & Corollary 1:** Verified hybrid telescoping via data processing and Jensen's inequality, exact error budget $\frac{1}{64}+\frac{1}{100}+\frac{\sqrt{2}+1}{8}=0.3274017\ldots<0.32741<1/3$, classical Parseval message size $\lceil\log_2(4D_{d-1})\rceil\le\lceil 2^{d-1}\log_2(R+1)\rceil+2$ (confirming no $+1$ abort symbol is needed in Phase 2), and $d=1$ deterministic one-way Parseval bound $\lceil\log_2(2R/(1-\tau))\rceil$.
  - **Lemma 3, Appendix B, Theorem 2, & Corollary 2:** Verified $\cosh(\gamma)<1+\frac{3}{2}\gamma^2$ for $\gamma\in(0,1)$, $I_0>\frac{\gamma}{4}e^{m\gamma}$, $|I_1|\le 1-\gamma<1$, Hadamard-power rank bound $\sum_{j=0}^m a_\gamma^{2j+1}\le(a_\gamma+1)^{2m+1}$ (including $a_\gamma=1$), and $\gamma=(1-\delta)/(1+\delta)$ scaling for $\rank_\delta(S)$.
  - **Theorem 3 & Remark 2:** Verified $\max_x\dist_2(S_x,V)^2=2^{1-d}$ for both $d\ge 2$ (unique minimizer $c=1$) and $d=1$ ($V=\operatorname{span}\{\mathbf{1}\}$), $Q^*(f_{d,m})\ge Q^*(\mathrm{IP}_m)=\Omega(m)$ via Cleve--van Dam--Nielsen--Tapp (1999), and the $2^{2m}$-dimensional pairwise-orthogonal translate span of quadratic bent functions.
- **Defects caught and fixed directly in `main.tex` and `references.bib`:**
  1. **False prior-art statement for $Q^*(f)$ (Section I & Table I, row 2):** Pass 1 erroneously attributed $Q^*(f)=\Omega(\log\rank_{1/3}(S))$ to Buhrman--de Wolf (2001). That inequality is false with unlimited entanglement (e.g., $\mathrm{EQ}_n$ has $Q^*(\mathrm{EQ}_n)=O(1)$ via shared randomness from EPR pairs while $\log\rank_{1/3}(I_{2^n})=\Omega(\log n)$). Corrected Section I and Table I to state Buhrman--de Wolf's actual bounds ($Q_E^*(f)\ge\frac{1}{2}\log r$ and unentangled $Q(f)=\Omega(\log\rank_{1/3}(S))$) and Lee--Shraibman's approximate $\gamma_2$-norm lower bound for $Q^*(f)$.
  2. **Historical misattribution (Table I, row 3):** Pass 1 credited Forster (2002) and Hatami et al. (2023) for $U(f)=\Theta(\log\rank_{\pm}(S))$. Corrected Table I to credit Paturi--Simon (1986) for $U(f)=\log\rank_{\pm}(S)\pm O(1)$ and Forster (2002) / Hatami et al. (2023) for sign-rank lower bounds.
  3. **BibTeX bibliographic error (`ChattopadhyayMandeSherif20`):** Corrected `pages = {21:1--21:28}, month = jul` to the published *J. ACM* vol. 67, no. 4 record `pages = {23:1--23:28}, month = aug` (and standardized `M. A. Nielsen` in `CleveVanDamNielsenTapp99`).
  4. **Abort-output inconsistency between Theorem 1 and Corollary 1(1):** Theorem 1 had Bob output $0$ upon a Phase 1 abort, contradicting Corollary 1(1)'s claim that the same protocol is Las Vegas zero-error (never outputting an incorrect bit). Fixed Theorem 1 and Corollary 1(1) to state explicitly that Bob outputs $0$ on abort for bounded-error $Q^*(f)$ and outputs $\bot$ on abort for zero-error (Las Vegas) evaluation.
  5. **Domain, induction, and notation edge cases:** Added nonempty $\mathcal{X}$ guard in Section II and in the definition of $\tau^*(d)$; generalized Lemma 2(2) to $\deg_{\mathbb{F}_2}(g_t)\le\max(\deg_{\mathbb{F}_2}(g)-1,0)$ so early degree-$0$ collapse in Theorem 1's $(d-1)$-fold induction is seamless; made Phase 2's fallback deterministically $(0,+1)\in\mathcal{L}_{d-1}\times\{\pm 1\}$ and noted fresh shared EPR pairs per round; defined $D_{\mathrm{1\text{-}way}}(f)$ explicitly in Corollary 1(2); disambiguated $\mathbf{1}^{d-1}\in\mathbb{F}_2^{d-1}$ from constant $\mathbf{1}\in\mathbb{R}^G$ in Theorem 3; guarded $\log\log(\rank_{1/3}(S)+2)$ in Remark 1; and aligned the strict inequality on $[-1,-\gamma]$ in Appendix B.
  6. **Table II exact targets:** Replaced rounded decimal targets (`1.563e-2`, `3.907e-3`) with exact rational fractions (`1/16`, `1/64`, `1/256`).
- **Independent numerical re-verification:** Re-ran `attempts/quantum-log-rank-conjecture/code/verify_quantum_log_rank_audit.py` (pass) and executed an independent Python/NumPy check verifying all 12 rows of Table II (exact $m$, $D_{\mathrm{Cheb}}$, $L_{\mathrm{H}}$, outward-rounded-down speedup ratios, outward-rounded-up Lemma 3 bounds, and 400-point Gauss--Legendre quadrature diagnostics) and the finite-sum error budget for $1\le d\le 100$. Note: `verify_quantum_log_rank_audit.py` currently tests $1\le d\le 24$ and $\gamma\in\{0.5,0.25,0.1\}$; extending that script to emit Table II and $1\le d\le 100$ directly is logged in Concrete Next Steps.
- **Standalone & compilation verification:** Confirmed 0 repository/catalog/agent leakage, 186-word single-paragraph abstract, 21/21 cited verified BibTeX entries, clean `check_paper(..., do_compile=True)`, and 0 errors / 0 warnings / 0 overfull hboxes from raw `tectonic -X compile main.tex`.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking for validation (`t-it-ready`):** The Lean gate remains open. The ledger lists the verified recurrence and finite Walsh arguments, and identifies the outstanding quantum and Chebyshev steps. Per `paper/MANUSCRIPT_STANDARDS.md` §1.6, the manuscript must remain at `editorial_status: major-update` until all numbered results (other than the cited Cleve et al. 1999 inner-product lower bound) have kernel-verified Lean 4 proofs under `lean/InfoTheory/PaperProofs/`.
- **Minor reproducibility sync (non-blocking prior to Lean gate):** `attempts/quantum-log-rank-conjecture/code/verify_quantum_log_rank_audit.py` should be extended to also print Table II (including $\gamma=0.05$ on 400 grid points) and check $1\le d\le 100$ directly.
- **Mathematical limitation (non-blocking, openly discussed):** The exponential $2^{d-1}$ dependence on $d$ restricts polylogarithmic quantum communication to $d=O(\log\log(r+2))$; closing the factor-$128$ gap in $\tau^*(d)$ for $d\ge 2$ also remains open.

## Concrete Next Steps

1. Formalize Lemmas 1--3, Theorems 1--3 (taking Cleve et al. 1999's inner-product lower bound as an explicit hypothesis or cited theorem), and Corollaries 1--2 in Lean 4 under `lean/InfoTheory/PaperProofs/`.
2. Verify all Lean 4 modules with `lake build`, `lake env leanchecker`, and standard-axiom guards, and update the Paper-to-Lean map and verification disclosures in `main.tex` and `REVIEW.md`.
3. Extend `attempts/quantum-log-rank-conjecture/code/verify_quantum_log_rank_audit.py` to regenerate Table II verbatim and check $1\le d\le 100$, then run coordinator verification (`stamp_paper_dates.py`, `check_papers.py --compile`, `build.py`).
