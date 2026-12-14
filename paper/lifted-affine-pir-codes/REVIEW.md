---
paper: lifted-affine-pir-codes
editorial_status: major-update
human_contributors: []
target_venue: "IEEE Transactions on Information Theory (Note)"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-14
verdict_summary: "Self-contained Note preprint that passed fresh-context Pass-2 adversarial review with rigorous proofs, independent computational verification, and verified primary-source citations; strictly improves asymptotic binary k-PIR redundancy upper bounds across all odd prime powers q >= 3, held at major-update strictly pending Lean 4 formalization (§1.6)."
next_steps: "Complete Lean 4 formalization of Theorems 1–6, Corollary 1, Proposition 1, and Lemmas 1–2 under §1.6; verify theorem-to-Lean correspondence; run coordinator kernel and site-build checks."
tags: [pir-codes, coding-theory, affine-geometry, redundancy-bounds, distributed-storage]
---

# Peer Review & Editorial Ledger: `lifted-affine-pir-codes`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, strictly pending Lean 4 formalization under §1.6; Pass-2 independent adversarial review completed)
- **Preprint category:** `Note Preprint` — delivers a focused, cohesive set of explicit upper bounds, a sharp restricted converse, and structural lower-bound / graph-extension barriers for fixed-$k$ binary PIR code redundancy without resolving the flagship open constant $\alpha_5 \in [\sqrt{2}, \sqrt{6}]$. Contribution depth fits a crisp *IEEE Transactions on Information Theory* Note rather than a Full Paper.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Pass-2 Confirmed):**
  - **Correctness & Rigor:** `4/5` (all proofs audited line by line in Pass 2 with minor technical/bibliographic defects fixed, and finite instances/witnesses independently re-verified; held below `5/5` strictly because Lean 4 kernel verification under §1.6 is still pending)
  - **Originality & Technical Novelty:** `4/5` (universal $\mu_{q-1}$-transversal lifted $AG(d, q)$ construction with elementary two-prime density beating packing-design constants for every odd prime power $q \ge 3$, matching sharp restricted converse, exact $k(k-3)/2$ exterior-square kernel theorem, induced $4$-PIR shared-$\tau$ sharpening, cyclomatic barrier, and SAT-free affine-subspace lower bound for Problem (P))
  - **Significance & Scope:** `3/5` (strictly improves the best published asymptotic constants for $k = 5, 6, 7, 8, 9, 10, 11, 12, \dots$ by a full additive $-1$, e.g., $-29.3\%$ at $k \in \{5, 6\}$ and $-18.4\%$ at $k \in \{7, 8\}$; does not yet close the unrestricted $[\sqrt{2}, \sqrt{6}]$ gap at $k = 5$ or improve the unconditional Rao–Vardy $\sqrt{2}$ lower bound)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean Note structure, quantitative Section I comparison table, clear roadmaps, routine number-theoretic lemmas and finite witnesses placed in Appendices A–B, zero repository/catalog leakage)
- **Standalone compliance:** Zero codebase/catalog leakage verified in `main.tex` and `references.bib`.
- **Build check:** `python3 scripts/check_papers.py --compile lifted-affine-pir-codes` — verified clean (0 errors, 0 undefined refs/citations, 0 hyperref warnings, 0 overfull hboxes).

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE T-IT* Associate Editor could argue for rejection on three grounds:
1. **The flagship open problem remains open:** Determining $\alpha_5 = \lim_{s \to \infty} r_{\mathrm{PIR}}(s, 5)/\sqrt{s}$ (closing $[\sqrt{2}, \sqrt{6}]$) and proving existence of $\alpha_k$ for $k \ge 5$ are completely unresolved.
2. **Additive constant improvement:** Improving the classical packing-design upper bound $\sqrt{(q+1)q}$ to $\sqrt{q(q-1)}$ saves an additive $1 + o(1)$ in the leading constant (a relative reduction of $29.3\%$ at $k \in \{5, 6\}$ and $18.4\%$ at $k \in \{7, 8\}$, decaying as $O(1/k)$ for large $k$), while leaving the large gap to the $\sqrt{2}$ lower bound untouched. Moreover, for $k = 5$ the general architecture of replacing one single-parity recovery by a global-parity recovery was already proposed as Property $S_5$ in Lin and Rosnes (2018), albeit without an explicit infinite asymptotic family.
3. **Restricted lower bounds:** Theorem 2 applies only to systematic codes with at least $q$ single-parity recoveries per bit; Theorems 3–4 establish exact algebraic kernel structure without yet converting it into an unconditional constant $> \sqrt{2}$; and Proposition 1 and Theorems 5–6 apply only to star-retaining extensions of graph codes.

**Assessment of the objection:** This objection is decisive against classification as a *Full Paper*, and we explicitly classify the manuscript as a *Note*. For a *Note*, the objection is overcome: the $\mu_{q-1}$-transversal lifted $AG(d, q)$ construction gives the first explicit infinite family beating packing designs across all odd prime powers $q \ge 3$ ($k = 5, 6, 7, 8, 9, 10, \dots$) via an elementary self-contained proof, matches an exact restricted converse, and is paired with clean structural theorems (Theorems 3–6) that map out exactly why both natural lower-bound and graph-extension attacks stall. Once Lean 4 verification (§1.6) and coordinator kernel checks are completed, the contribution clears the *Note* bar (`5/4/3/4`).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Lean 4 formalization is **pending** (assigned to a separate Lean track; no Lean modules are claimed yet). Finite computational checks in `attempts/pir-code-redundancy-constant/code/verify_pir_redundancy_audit.py` provide supplementary finite verification only and do **not** satisfy the §1.6 Lean gate.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Theorem~\ref{thm:lifted-ag} (Universal lifted $AG(d, q)$ construction & asymptotic bounds) | Pending Lean 4 formalization (§1.6); finite instances ($q \in \{3, 4, 5, 7\}$) checked in `attempts/pir-code-redundancy-constant/code/verify_pir_redundancy_audit.py` | `NONE` |
| Corollary~\ref{cor:k5-finite} (Explicit $O(s^{1/4})$ bound for $k \in \{5, 6\}$) | Pending Lean 4 formalization (§1.6) | `NONE` |
| Theorem~\ref{thm:converse} (Exact sharp restricted converse for single-parity recoveries) | Pending Lean 4 formalization (§1.6) | `NONE` |
| Theorem~\ref{thm:kernel-dim} (Exact exterior-square kernel dimension $k(k-3)/2$, $k \ge 4$) | Pending Lean 4 formalization (§1.6); finite rank checks ($4 \le k \le 8$) in `attempts/pir-code-redundancy-constant/code/verify_pir_redundancy_audit.py` | `NONE` |
| Theorem~\ref{thm:shared-tau} (Sharpened shared-$\tau$ bound via induced $4$-PIR subcode) | Pending Lean 4 formalization (§1.6) | `NONE` |
| Proposition~\ref{prop:max-deg} (Max-degree quadratic-rank obstruction $\binom{h}{2} \ge \Delta$) | Pending Lean 4 formalization (§1.6) | `NONE` |
| Theorem~\ref{thm:cyclomatic} (Cyclomatic barrier $r > (3/\sqrt{2})\sqrt{s}$) | Pending Lean 4 formalization (§1.6); finite minimum verified for $1 \le s \le 5000$ in `attempts/pir-code-redundancy-constant/code/verify_pir_redundancy_audit.py` | `NONE` |
| Theorem~\ref{thm:problem-p} (Reduction to Problem (P), two-sided bounds, exact $h_P(2..6)$) | Pending Lean 4 formalization (§1.6); grid upper bound ($n \le 20$) and explicit witnesses checked in Python | `NONE` |
| Lemma~\ref{lem:crt-omega} (Two primes $\equiv 1 \pmod{q-1}$ and CRT lift of $\omega$) | Pending Lean 4 formalization (§1.6) | `NONE` |
| Lemma~\ref{lem:kronecker} (Elementary two-prime density) | Pending Lean 4 formalization (§1.6) | `NONE` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Fazeli, Vardy & Yaakobi (2015) | ISIT 2015 proceedings metadata & arXiv:1505.06241 abstract/summary | `https://arxiv.org/abs/1505.06241` | Definition of $k$-server PIR codes, $r \le k\sqrt{s}(1+o(1))$, Steiner-system constructions, even-$k$ $+1$ relation |
| Vardy & Yaakobi (2023) | IEEE JSAIT vol. 4, pp. 286–301, 2023 (author PDF / bibliographic record) | `https://yaakobi.net.technion.ac.il/files/2024/02/84_Coded_PIR_JSAIT23.pdf` | Thm. 5 (PIR emulation), Thm. 7 & Eq. (27) (packing/Steiner constructions; four-point packing constant $\sqrt{12}$) |
| Rao & Vardy (2017) | arXiv:1605.01869v2 (Feb. 2017) | `https://arxiv.org/abs/1605.01869` | Normalization $G' = AG = [I_s \mid P]$, exterior-square span argument, Thm. 3 ($r(r-1) \ge 2s$), exact $k \in \{3, 4\}$ redundancy |
| Vajha, Ramkumar & Kumar (2017) | IEEE ISIT 2017, pp. 2648–2652 (arXiv/proceedings metadata) | `https://arxiv.org/abs/1705.03978` | Binary shortened projective Reed–Muller PIR codes, $\Theta(\sqrt{s})$ scaling |
| Lin & Rosnes (2018) | IZS 2018, pp. 113–117 & full version arXiv:1707.03495 | `https://arxiv.org/abs/1707.03495` | Def. 4 (Property $S_t$ / $S_5$), Lemma 3, Thm. 2, Sec. V short $5$-PIR codes ($s \le 32$) |
| Skachek (2018) | Book chapter in *Network Coding and Subspace Designs*, Springer, pp. 427–442 (arXiv:1611.09914) | `https://arxiv.org/abs/1611.09914` | Survey of PIR, batch, and locally repairable codes |
| Asi & Yaakobi (2019) | *IEEE Trans. Inf. Theory*, vol. 65, no. 2, pp. 947–964, Feb. 2019 (arXiv:1701.07206) | `https://arxiv.org/abs/1701.07206` | Asymptotic PIR and batch code redundancy for fixed and growing $k$ |
| Blackburn & Etzion (2019) | *IEEE Trans. Inf. Theory*, vol. 65, no. 10, pp. 6136–6145, Oct. 2019 | `https://arxiv.org/abs/1607.02040` | PIR array codes and virtual server rate bounds |
| Zhang, Wang, Wei & Ge (2019) | *IEEE Trans. Inf. Theory*, vol. 65, no. 9, pp. 5565–5573, Sep. 2019 | `https://doi.org/10.1109/TIT.2019.2920635` | Minimum server count for optimal-rate PIR array codes |
| Kurz & Yaakobi (2021) | *Des. Codes Cryptogr.*, vol. 89, no. 3, pp. 559–587, Mar. 2021 (arXiv:2001.03433) | `https://arxiv.org/abs/2001.03433` | Eq. (5) puncturing lower bound $\lceil\sqrt{2s+1/4}+1/2\rceil + k - 3$; non-systematic optimality ($P(6, 8) = 19$) |
| Holzbaur, Polyanskaya, Polyanskii, Vorobyev & Yaakobi (2021) | *IEEE Trans. Inf. Theory*, vol. 67, no. 12, pp. 8051–8069, Dec. 2021 | `https://arxiv.org/abs/1912.01993` | Lifted Reed–Solomon and lifted multiplicity codes for PIR/batch recovery |
| Hollmann & Luhaäär (2023) | WAIFI 2022, LNCS vol. 13638, pp. 159–168, 2023 (arXiv:2208.14552) | `https://arxiv.org/abs/2208.14552` | Packing-design construction for linear $5$-PIR codes (arXiv:2208.14552) |
| Boruchovsky, Gruica, Niemann & Yaakobi (2026) | arXiv:2601.04041 (Jan. 2026) | `https://arxiv.org/abs/2601.04041` | Sec. 1–2 on all-symbol PIR/batch codes and small-server bounds |

*(Note: Where IEEE Xplore / Springer journal PDFs were behind paywalls, the corresponding arXiv / author versions and open bibliographic metadata were inspected per §1.3; checking final journal pagination/equation numbering where only arXiv versions were read in full is a non-blocking optional note.)*

## Round-by-Round Review Log

### Round 1 (2026-12-14, Pass-1 Manuscript Drafter)
- **Mathematical correctness:** Audited every proof line by line before and after drafting. Excluded the refuted $3/\sqrt{2}$ asymptotic upper bound claim from `attempts/pir-code-redundancy-constant/2026-12-13-codex-scheduled.md` (which contained a fatal $d/2$ division error in $r_{\mathrm{blue}}/N$). Verified all finite instances and algebraic identities by re-running `attempts/pir-code-redundancy-constant/code/verify_pir_redundancy_audit.py` (exit 0).
- **Subtle bugs caught and fixed during Pass-1 self-audit:**
  1. In Lemma~\ref{lem:crt-omega}(2), ensured the oddness of every prime factor $p_i \equiv 1 \pmod{q - 1}$ is justified via $p_i \ge q \ge 3$ (valid for both even and odd prime powers $q \ge 3$, whereas invoking evenness of $q - 1$ would fail at $q = 4, 8, \dots$).
  2. In Lemma~\ref{lem:kronecker}, fixed the step count around $\R/\Z$ from $K = \lceil 1/\delta \rceil$ to $L = \lceil 1/\min(\gamma, 1 - \gamma) \rceil$ so the sequence $\{j h \theta \bmod 1 : 0 \le j \le L\}$ genuinely spans the full circle even when $\gamma \ll \delta$.
  3. In Corollary~\ref{cor:k5-finite}, fixed the $s = 1$ strict-inequality edge case by using $s^{1/4} < 3^d \le 3 s^{1/4}$ and derived the explicit constant $(6 + 3\sqrt{6}/4) s^{1/4} + 1$ valid for every $s \ge 1$.
  4. In Table~\ref{tab:comparison}, corrected the percentage reduction at $q = 5$ ($k \in \{7, 8\}$) from $18.3\%$ to $18.4\%$ ($1 - \sqrt{20/30} = 18.3503\%$), and clarified the exact comparison for even vs.\ odd prime powers $q$.
  5. In Appendix~\ref{app:witnesses}, constructed and independently verified an explicit $n = 6, h = 5$ witness ($15$ distinct edge points in $\F_2^5$), making the exact small values $h_P(2..6) = 2, 3, 4, 4, 5$ completely SAT-free.
  6. In Theorem~\ref{thm:kernel-dim} Case 2, used the unordered fundamental triangle basis $\Delta_{\alpha\beta}$ ($\{\alpha, \beta\} \subseteq \{2, \dots, k\}$) to make the $4$-cycle spanning proof concise and index-order-free.
- **Standalone & formatting check:** Confirmed zero codebase/catalog/agent leakage, single-paragraph abstract within 150–250 words, `IEEEtran` single-column `12pt` layout with `newtxtext`, no `amsthm`, no `\tableofcontents`, complete `\hypersetup`, required `\thanks` metadata, verbatim Alphabet Inc. disclaimer in `\section*{Acknowledgment}`, and zero uncited BibTeX entries (`13/13` cited).

### Round 2 (2026-12-14, Fresh-Context Adversarial Referee)
- **Line-by-line mathematical audit:** Independently audited Theorems~\ref{thm:lifted-ag}--\ref{thm:problem-p}, Corollary~\ref{cor:k5-finite}, Proposition~\ref{prop:max-deg}, Lemmas~\ref{lem:crt-omega}--\ref{lem:kronecker}, Remarks~\ref{rem:verification}--\ref{rem:problem-p-gap}, Tables~\ref{tab:comparison}--\ref{tab:finite}, and Appendix~\ref{app:witnesses}. Verified all odd and even prime-power cases of Theorem~\ref{thm:lifted-ag}, the free $\mu_{q-1}$-action and odd-hitting-set parity sums, the exact even-server identity~\eqref{eq:even-ext}, the Kronecker circle-stepping argument in Lemma~\ref{lem:kronecker} for both $\gamma \le 1/2$ and $\gamma > 1/2$, Corollary~\ref{cor:k5-finite} for all $s \ge 1$ (including $s = 1$), the single-parity converse of Theorem~\ref{thm:converse} (including replication parities and repeated parity vectors), both cases of Theorem~\ref{thm:kernel-dim}, both $d_1 = 0$ and $d_1 \ge 1$ cases of Theorem~\ref{thm:shared-tau}, the strict cyclomatic inequality in Theorem~\ref{thm:cyclomatic}, and the reduction, lower bounds, and $4\lceil\sqrt{n}\rceil$ grid construction of Theorem~\ref{thm:problem-p}.
- **Independent computational re-verification:** Re-ran `attempts/pir-code-redundancy-constant/code/verify_pir_redundancy_audit.py` (exit 0) and executed independent in-memory Python verification scripts checking: (i)~Theorem~\ref{thm:lifted-ag} end-to-end across odd and even prime powers ($q \in \{3, 4, 5, 8, 9\}$), composite and prime-power moduli ($m \in \{1, 3, 5, 7, 15, 17, 25, 29\}$), and random sub-designs ($s < s_{\max}$); (ii)~Corollary~\ref{cor:k5-finite} strictly for all $1 \le s \le 5000$; (iii)~all five Appendix~\ref{app:witnesses} witnesses for Problem~(P), including exhaustive verification of the $n = 6, h = 5$ witness ($15$ distinct points in $\F_2^5$, all $90$ pairs $(y, e)$); and (iv)~all Table~\ref{tab:comparison} and Table~\ref{tab:finite} entries.
- **Defects caught and fixed in Pass 2:**
  1. **Lemma~\ref{lem:crt-omega}(1) completeness:** The statement claimed *infinitely many* primes $p \equiv 1 \pmod{q - 1}$, while the Pass-1 proof stopped after constructing two primes ($t = 2$ and $t = 2p_1$). Completed the Euclid step for an arbitrary finite set $\{p_1, \dots, p_k\}$ via $t = 2\prod_{i=1}^k p_i$.
  2. **Remark~\ref{rem:kernel-obstruction} subspace-confinement slip:** Pass 1 claimed that $\tau_i \in U$ ($\dim U = O(\log r)$) confines $\sum_i (\tau_i \wedge U_i)$ to $\Lambda^2 U$ of dimension $O(\log^2 r)$ without defining $U_i$ or justifying $U_i \subseteq U$. Fixed to define $U_i := \spn\{t_{i,1}+t_{i,2}, t_{i,1}+t_{i,3}\}$ and bound the confinement rigorously inside $U \wedge \F_2^r$ of dimension at most $r \dim U = O(r \log r) = o(s)$ for $r = O(\sqrt{s})$.
  3. **Theorem~\ref{thm:shared-tau}(2) precision:** Replaced *"contains a $4$-server PIR code"* with *"admits a linear row-projection $B M_\tau \in \F_2^{d_1 \times |\tau|}$ that forms a binary $4$-server PIR generator matrix"* to match the proof's left-projection $B M_\tau$ exactly.
  4. **Theorem~\ref{thm:lifted-ag} notation disambiguation:** Renamed the $q$ ring evaluation points from $p_0, \dots, p_{q-1}$ to $\xi_0, \dots, \xi_{q-1}$ to eliminate notation overloading with the vertex-star parities $p_w$ ($w \in V$).
  5. **Table~\ref{tab:finite} caption, Theorem~\ref{thm:converse}, and Theorem~\ref{thm:kernel-dim} polish:** Tightened Table~\ref{tab:finite}'s caption to reflect that it displays full-design instances (moving the random sub-design verification note to prose), clarified pairwise disjointness in the definition of $\rpir^{\mathrm{sp}}(s, q + 2)$, and noted that disjoint basis-element pairs in Case~1 of Theorem~\ref{thm:kernel-dim} arise specifically for $k \ge 5$.
  6. **Bibliography corrections (`references.bib`):** Corrected `KurzYaakobi21` from `month = jun` (missing issue) to `number = {3}, month = mar` (*Des. Codes Cryptogr.*, vol. 89, no. 3, Mar. 2021), and updated `HollmannLuhaaar22` LNCS vol. 13638 publication year from `2022` to `2023`.
- **Standalone, rubric & status verdict:** Verified zero codebase/catalog/agent leakage, 235-word single-paragraph abstract, 13/13 `.bib` entries cited, verbatim Alphabet Inc. disclaimer, required `\thanks` metadata, and `% PAPER-DATE` `Draft of December~14, 2026`. Confirmed 4-axis *Note* rubric scores (`4/4/3/4`) and Strongest Case for Rejection. Retained `editorial_status: major-update` strictly pending Lean 4 formalization under §1.6.

## Known Limitations / Fatal Weaknesses (if any)

- **Lean 4 formalization gate (§1.6) not yet cleared:** All numbered theorems, corollaries, propositions, and lemmas currently have verdict `NONE` in the Paper-to-Lean map and must be formalized and kernel-verified before promotion to `t-it-ready`.
- **Open mathematical gaps:** The unrestricted leading constant $\alpha_5 \in [\sqrt{2}, \sqrt{6}]$ and the existence of $\alpha_k$ for $k \ge 5$ remain open.

## Concrete Next Steps

1. Formalize Theorems~\ref{thm:lifted-ag}--\ref{thm:problem-p}, Corollary~\ref{cor:k5-finite}, Proposition~\ref{prop:max-deg}, and Lemmas~\ref{lem:crt-omega}--\ref{lem:kronecker} in Lean 4 under `lean/InfoTheory/PaperProofs/` with standard-axiom guards, audit theorem-to-Lean correspondence (§1.6), and update the Paper-to-Lean map in `REVIEW.md`.
2. Complete coordinator kernel verification (`lake build`, `leanchecker`, `#print axioms`), stamp dates (`stamp_paper_dates.py`), register `lifted-affine-pir-codes` in `build.py`, and rebuild the site.
