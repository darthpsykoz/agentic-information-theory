---
paper: non-grs-mds-schur-classification
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: coding-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Pass 2 independent adversarial referee audit resolved 11 mathematical, characteristic-p, and dependency-discipline defects across Lemmas 1--4 and Theorems 1--7; manuscript is mathematically sound and standalone-compliant, held at major-update strictly pending Lean 4 formalization under §1.6."
next_steps: "Formalize the unconditional core theorems (Lemma 1, Theorem 2, Lemma 2, Lemma 3, Theorem 6, Theorem 7(a)--(b)) in Lean 4 under lean/InfoTheory/PaperProofs/, update the Paper-to-Lean map, and verify exact printed theorem/lemma numbers inside the full PDFs of arXiv:2610.31460v4 and arXiv:2612.14978 before promotion."
tags: [mds-codes, reed-solomon, schur-product, elliptic-codes, finite-geometry, rational-normal-curves]
---

# Peer Review & Editorial Ledger: `non-grs-mds-schur-classification`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`, Pass 2 independent adversarial referee audit complete; held strictly pending Lean 4 formalization under §1.6)
- **Preprint category:** `Full-Paper Preprint` — synthesizes multiple cohesive advances across finite projective geometry, arithmetic of elliptic curves, additive combinatorics, and algebraic-geometry coding theory (secant-avoidance projection, Waterhouse trace correction, exact-size monotone coupling, all-$k$ sharpness construction, Fan-free classifications at $k = 4$ and length $q + 1$, and the $h(C) = 2k + 1$ surface-vs-curve/genus-$2$ dichotomy) that materially advance the classification of long non-GRS MDS codes.
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Pass 2 Independent Adversarial Referee Assessment):**
  - **Correctness & Rigor:** `4/5` (all hand proofs, characteristic-$3$ and positive-characteristic subtleties, Waterhouse congruence conditions, catalecticant-minor hull identity, outward-rounding directions, infinite-tail calculus bounds, and exact finite-field checks independently audited and repaired in Pass 2; held below `5/5` strictly due to pending Lean 4 formalization per §1.6 and pending full-PDF line verification of the 2026 preprints)
  - **Originality & Technical Novelty:** `4/5` (Secant-Avoidance Projection + singular plane-cubic reduction, Exact-Size Monotone Coupling, all-$k$ imaginary-chord sharpness with explicit catalecticant hull proof, Waterhouse parity-branch catch, and Lang-isogeny genus-$2$ coset obstruction are substantial new ingredients)
  - **Significance & Scope:** `4/5` (slashes classification and length-$(q+1)$ thresholds by orders of magnitude, removes deep-hole dependencies in three core regimes, corrects a subtle arithmetic error in contemporary elliptic-code literature, and maps the $h(C)=2k+1$ frontier)
  - **Clarity, Conciseness & Exposition:** `4/5` (transparent unconditional-vs-conditional tagging via four named hypotheses with zero footnote leakage after Pass 2, quantitative Section I prior-art table, routine threshold/small-field mechanics cleanly placed in Appendices)
- **Standalone compliance:** Zero codebase/catalog leakage verified (`scripts/check_papers.py`).
- **Build check:** `python3 scripts/check_papers.py --compile non-grs-mds-schur-classification` — `0 errors, 0 undefined refs/citations, 0 bookmark warnings, 0 overfull hboxes`.

## Strongest Case for Rejection (Mandatory Adversarial Check)

A strict *IEEE Transactions on Information Theory* Associate Editor could argue for rejection or downgrade to a Note on three grounds:
1. **Reliance on unrefereed 2026 preprints for the headline classification theorems:** While Lemmas~1--4 and Theorems~2, 6, and~7 are now completely unconditional, the $k = 4$ classification (Theorem~3) still depends on Hypothesis~(HR3), the Fan-free length-$(q+1)$ obstruction (Theorem~4) additionally depends on Li--Yuan's quadratic-hull preprint (Hypothesis~(LY)), and the full arbitrary-$k$ classification (Theorem~5) additionally depends on Fan's deep-hole preprint (Hypothesis~(Fan)) and Han--Ren's odd-order restricted sumset preprint (Hypothesis~(HR-Odd)). If any constant or edge case in those unrefereed preprints were later revised, the corresponding conditional thresholds would shift.
2. **Remaining open gap in the intermediate regime and unrestricted $(q+1)$-arc problem:** The original Segre rigidity question for arbitrary $(q+1)$-arcs over non-prime odd fields remains open because Theorem~4(a) pushes putative counterexamples to $h(C) \ge 2d + 1$ rather than ruling them out completely, and Secant-Avoidance Projection loses one curve point per step so it does not yet eliminate Hypothesis~(Fan) in $(q+7)/2 \le n < (q+2k-1)/2$ when $k \gg \sqrt{q}$. Moreover, in Theorem~7(b), ruling out non-reflexive / strange integral hulls with $p \le \deg(X)$ remains open when the general hyperplane section fails linear general position.
3. **Incomplete Lean 4 formalization:** The quadratic-evaluation clauses listed below have kernel-checked proofs. The full numbered statements still require formal verification under §1.6.

**Why this objection is overcome mathematically (while properly blocking promotion until Lean 4):** Objection~(3) is strictly enforced by holding the manuscript at `editorial_status: major-update`. Mathematically, Objections~(1)--(2) do not diminish the manuscript's Full-Paper depth because (a) every external preprint dependency is now strictly isolated as an explicit named hypothesis in Definition~1 and tagged on every theorem statement (with Theorem~7 now 100% unconditional after moving Chen's genus-$2$ bound to Remark~3), (b) the paper delivers a substantial core of completely unconditional theorems (Secant-Avoidance Projection in arbitrary characteristic, Waterhouse trace correction across both parity branches, Exact-Size Monotone Coupling, uniform all-$k$ sharpness at $(q+5)/2$ with full catalecticant hull proof, and the $h(C) = 2k + 1$ surface/genus-$2$ dichotomy) plus genuinely reusable methods that completely remove the heaviest external dependency (Fan's deep-hole theorem) in three central regimes and lower thresholds by up to $40\times$--$4800\times$, and (c) the remaining gaps are stated candidly in Section~I and Section~VIII.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Lemma 1 (Secant-Avoidance Projection Lemma) | Pending Lean 4 (`verify_audit_and_extensions.py` checks $R_3$ DFS; Pass 2 independently verified char-$3$ $R_3$ chord partition on $\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}$) | `NONE` |
| Theorem 1 (Fan-Free $R_{r-1}$ Extension Bound) | Pending Lean 4 (threshold $q \ge 205$, $R_3$ sharpness, and char-$3$ cusp $t_1+t_2+t_3=c$ checked in Python) | `NONE` |
| Theorem 2 (Maximum Even Elliptic Order $2M(q)$) | Pending Lean 4 (Waterhouse witnesses, $M(q)$ codes over $10$ fields, and $\mathbb{F}_{25}, \mathbb{F}_{49}$ trace lists checked in Python) | `NONE` |
| Lemma 2 (Exact-Size Monotone Coupling) | Pending Lean 4 (Kaas--Buhrman median inequality exact-rational checked for $1 \le m \le a \le 60$) | `NONE` |
| Lemma 3 (Complete Intersection Hull at $k = 4$) | `InfoTheory.PaperProofs.NonGrsMdsSchurClassification.quadric_dimension_two` proves $\dim I_2(C)=2$ using `quadraticEvaluation_range_eq_schurSquare`. | `WEAKER` (dimension clause only, no common-factor or complete-intersection conclusions) |
| Lemma 4 (Singular Genus-$1$ Normalization Lift) | Pending Lean 4 | `NONE` |
| Theorem 3 (Fan-Free $k = 4$ Classification, $q \ge 205$) | Pending Lean 4 (inequalities checked in `verify_audit_and_extensions.py`) | `NONE` |
| Proposition 1 (Small-Field Elliptic Maximum, $q \ge 289$) | Pending Lean 4 | `NONE` |
| Theorem 4 (Fan-Free Length-$(q+1)$ & $M(q)$ Bound) | Pending Lean 4 (all $N$ in Hasse intervals $305 \le q \le 1001$ exhaustively checked in Pass 2) | `NONE` |
| Proposition 2 (Smooth Elliptic Inverse-Sum, $q \ge 3415$) | Pending Lean 4 (all even $N$ in Hasse intervals $3415 \le q \le 6001$ exhaustively checked in Pass 2) | `NONE` |
| Theorem 5 (General-$k$ Classification, $q \ge 24583$) | Pending Lean 4 (Fan threshold $q \ge 24583$ checked in `verify_audit_and_extensions.py`) | `NONE` |
| Theorem 6 (Uniform Sharpness at Every $k \ge 4$) | `InfoTheory.PaperProofs.NonGrsMdsSchurClassification.quadraticHull_sample_curve_and_chord` and `quadraticEvaluation_rank_sample_curve_and_chord` prove the point-set hull and $h=2k$ for the normalized curve-plus-chord sample, with $d=k-1$. `generatedCode_ne_of_schur_rank` proves the Schur-rank obstruction for rational-normal-curve evaluation codes. | `WEAKER` (sample algebra in the endpoint-chord coordinates, pending the finite-field construction, MDS proof, coordinate transport and scheme-theoretic hull) |
| Theorem 7 (Dichotomy at $h(C) = 2k + 1$) | `InfoTheory.PaperProofs.NonGrsMdsSchurClassification.quadric_dimension_one` and `quadraticHull_single_quadric` prove the unique-quadric clause of part (a), on vector representatives. | `WEAKER` (the finite-field examples and parts (b)–(c) still await Lean proofs) |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Segre (1955) *Can. J. Math.* | Published metadata verified via scholarly index | `Can. J. Math. 7 (1955), 414-416` | Oval = conic theorem for odd $q$ |
| Segre (1955) *Ann. Mat. Pura Appl.* | Published metadata verified via scholarly index | `Ann. Mat. Pura Appl. (4) 39 (1955), 357-379` | Rational normal curves and arcs |
| Glynn (1986) | Published metadata + exact construction verified computationally | `Discrete Math. 59 (1986), 43-51` | Non-classical $10$-arc in $\mathrm{PG}(4,9)$ |
| Roth & Lempel (1989) | Published metadata verified via scholarly index | `IEEE Trans. Inf. Theory 35(6) (1989), 1314-1319` | Non-GRS MDS codes via Cauchy matrices |
| Ball (2012) | Published metadata verified via EMS Press / scholarly index | `J. Eur. Math. Soc. 14(3) (2012), 733-748` | Prime-field MDS conjecture & GRS uniqueness |
| Ball & De Beule (2012) | Published metadata verified via scholarly index | `Des. Codes Cryptogr. 65(1-2) (2012), 5-14` | Non-prime MDS bound $k \le 2p-2$ |
| Ball & Lavrauw (2019) | Published metadata verified via UPC / scholarly index | `EMS Surv. Math. Sci. 6(1-2) (2019), 133-172` | Arc rigidity survey |
| Mirandola & Zémor (2015) | Published metadata verified via IEEE/ResearchGate | `IEEE Trans. Inf. Theory 61(9) (2015), 4928-4937` | Product Singleton bound $h(C) \ge 2k-1$ |
| Beelen, Puchinger & Rosenkilde (2022) | Published journal metadata verified via IEEE | `IEEE Trans. Inf. Theory 68(5) (2022), 3047-3061` | Twisted Reed--Solomon codes |
| Waterhouse (1969) | Published journal version (Numdam) verified in Pass 2 | `https://archive.numdam.org/item/10.24033/asens.1183.pdf` | Thm. 4.1 (exact congruence conditions $p \not\equiv 1 \pmod 3, 4$ restored in Pass 2) |
| Arbarello, Cornalba, Griffiths & Harris (1985) | Published book metadata verified | `Springer Grundlehren 267 (1985)` | Ch. III: Castelnuovo's lemma and Castelnuovo genus bound |
| Eisenbud & Harris (1987) | Published proceedings metadata verified via Cambridge/AMS | `Proc. Symp. Pure Math. 46, pt. 1 (1987), 3-13` | Varieties of minimal degree |
| Rathmann (1987) | Published journal metadata & theorem scope verified in Pass 2 | `Math. Ann. 276(4) (1987), 565-579` | General/uniform position in char. $p$ (corrected false `"p >= 5"` claim in Pass 2) |
| Kaas & Buhrman (1980) | Published journal metadata & Theorem 1 verified in Pass 2 | `Stat. Neerl. 34(1) (1980), 13-18` | Binomial median bounds $\lfloor np\rfloor \le M \le \lceil np\rceil$ |
| Han & Ren (2023) | Published journal metadata verified in Pass 2 | `IEEE Trans. Inf. Theory 69(2) (2023), 819-822` | Tight upper bound for MDS elliptic codes |
| Han & Ren (2024) | Published journal metadata verified via IMRN DOI `10.1093/imrn/rnad271` | `Int. Math. Res. Not. 2024(11), 9036-9043` | Maximal length of MDS elliptic codes close to $q/2$ |
| Chen, Hu, Huang & Zhao (2026) | arXiv v2 metadata & statements verified in Pass 2 | `https://arxiv.org/abs/2605.29439` | Lemma 8 (`|S| > max(0.4|G|, 12|G[2]|+54)`), Thms. 23 and 31 |
| Han & Ren (2026) | arXiv metadata & Theorem 1.1 verified verbatim in Pass 2 | `https://arxiv.org/abs/2610.14496` | Thm. 1.1 (odd-order $N > 605$, $|A| > N/3 + 1$ covering for $4 \le k \le |A|-4$) |
| Fan (2026) | arXiv v4 metadata & abstract verified in Pass 2 | `https://arxiv.org/abs/2610.31460` | Ch. 1, Thm. 1.1(v) and Lemma 2.1 (RS deep-hole extension; exact full-PDF line check pending) |
| Chen (2026) | arXiv metadata & abstract verified verbatim in Pass 2 | `https://arxiv.org/abs/2610.39364` | Genus-two MDS bound $n < (2q + 10\sqrt{q} + 16)/3$ (Haojie Chen) |
| Li & Yuan (2026) | arXiv metadata & abstract verified in Pass 2 | `https://arxiv.org/abs/2612.14978` | Thm. 1.1 (quadratic hull classification at $h(C) = 2k$, $k \ge 5$; exact full-PDF line check pending) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Pass 1 Drafting & Source Audit)
- **Mathematical correctness:** Synthesized the full proofs from `attempts/non-grs-mds-codes/2026-12-12-codex-new-r1-b.md` and `attempts/non-grs-mds-codes/2026-12-13-gemini-4-neon-audit-and-extensions.md`, strengthening three arguments during drafting:
  1. Made Proposition~1 (small-field elliptic maximum length for $q \ge 289$, $3 \le k \le (q+1-2\sqrt{q})/10$) completely self-contained from Theorem~2 and Hypothesis~(HR3) via an explicit parity-choice argument, removing any dependency on Lemma~10(i) of Chen--Hu--Huang--Zhao.
  2. Verified Lemma~2 (Exact-Size Monotone Coupling) rigorously using the binomial median theorem of Kaas--Buhrman (1980) rather than conflating binomial mode with median, and added explicit infinite-tail calculus proofs in Appendix~A covering all $q \ge 1001$ (Theorem~4(a)), all $q \ge 6001$ (Proposition~2), and all $q \ge 24583$ (Theorem~5), paired with exhaustive Hasse-interval verification on the finite ranges.
  3. Made Theorem~7(b) (minimal-degree Hilbert lower bound $h_Y(2) \ge (r+1)(k - r/2)$) and Theorem~7(c) (Lang-isogeny pullback $\wp = F - 1$ for unramified double covers $\tilde{X}, \tilde{X}'$ of genus $3$) completely self-contained and characteristic-free.
- **Novelty & literature check:** Verified all 21 BibTeX entries via web search; corrected two bibliographic details relative to earlier notes (Mirandola--Zémor 2015 is vol.~61, no.~9, pp.~4928--4937; the genus-two bound `arXiv:2610.39364` is authored by Haojie Chen). Every reliance on a 2026 preprint is isolated in Definition~1 as an explicit named hypothesis.
- **Standalone & Agentic T-IT formatting check:** Zero repository/catalog leakage, 100% cited `.bib` entries (21/21), clean IEEEtran single-column typography with `newtxtext`, valid `% PAPER-DATE`, required `\thanks` metadata, and verbatim Alphabet Inc. employer disclaimer.
- **Issues identified & resolved:** Fixed author list separator (`and`) in `BeelenPuchingerRosenkilde22`, verified exact Hasse-interval coverage across all $N$ (not just endpoints), and verified all compilation checks with `tectonic` and `scripts/check_papers.py`.

### Round 2 (2026-12-13, Independent Fresh-Context Adversarial Referee Audit)
Conducted a full line-by-line mathematical, positive-characteristic, numerical, primary-source, and standalone compliance audit, catching and fixing **11 concrete defects** directly in `main.tex` and `README.md`:
1. **Characteristic-$3$ and $3 \mid (q \pm 1)$ orbit/target bugs in Theorem~1:** Pass~1 falsely claimed that tangent, real-secant, and imaginary-chord points form three $\mathrm{PGL}(2,\mathbb{F}_q)$-orbits, that cusp collinearity always normalizes to $t_1 + t_2 + t_3 = 0$, and that split-node collinearity always normalizes to $t_1 t_2 t_3 = 1$. In characteristic $3$, tangent points split into two orbits and $Q' = [0:0:1:c]$ ($c \ne 0$) gives $t_1 + t_2 + t_3 = c$ (one cannot divide by $3$); whenever $3 \mid (q-1)$, non-cube $c \in \mathbb{F}_q^\times$ cannot be normalized to $1$. Verified the $R_3$ disjoint chord partition in characteristic $3$ ($\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}$) and cusp determinant law on $\mathbb{F}_9$ directly in Python, and fixed Theorem~1's proof to use the general constant target $c \in U$ in all three cases.
2. **Characteristic-$p$ confluent Vandermonde gap in Lemma~1:** Replaced the appeal to the confluent Vandermonde determinant (which fails for ordinary higher derivatives in small characteristic) with the completely characteristic-free polynomial-divisibility kernel proof ($F \cdot H^0(\mathbb{P}^1, \mathcal{O}(r-5))$ has dimension $r - 4$ for any degree-$4$ subscheme $Z' = V(F)$, giving rank $4$ in every characteristic).
3. **Misstated Waterhouse Theorem~4.1 "if and only if" in Theorem~2(a):** Pass~1 omitted the mandatory congruence conditions $p \not\equiv 1 \pmod 3$ (for $t = \pm\sqrt{q}$) and $p \not\equiv 1 \pmod 4$ (for $t = 0$) in even degree $m$. Verified directly by exhaustive elliptic-curve enumeration over $\mathbb{F}_{25}$ ($t = 0$ absent) and $\mathbb{F}_{49}$ ($t = \pm 7$ absent) and restored the exact Waterhouse statement.
4. **False "non-GRS" claim in Theorem~2(b) at $k = M(q) - 1, M(q) - 2$:** Pass~1 asserted existence of a *non-GRS* $[M(q), k]_q$ elliptic MDS code for all $3 \le k \le M(q) - 1$, which is false at $k = M(q) - 1$ and $k = M(q) - 2$ (every $[n, n-1]_q$ and $[n, n-2]_q$ MDS code with $n \le q + 1$ is GRS). Tightened Theorem~2(b) to assert MDS for all $3 \le k \le M(q) - 1$ and $h(C) = 2k$ (hence non-GRS) whenever $M(q) > 2k$.
5. **False `"or p >= 5"` Rathmann claim and characteristic-free genus proof in Theorem~7(b):** Pass~1 claimed general hyperplane sections are in linear general position whenever $p \ge 5$, refuted by the explicit strange Frobenius curve $t \mapsto [1 : t : t^p : t^{p^2} : t^{p^3}] \subset \mathbb{P}^4$ (whose general hyperplane section has $p$ collinear points for every prime $p \ge 5$). Replaced with the exact condition ($p > \deg(X)$ or $(k-1)$-transitive sectional monodromy, cf.\ Rathmann 1987), strengthened the Bertini step to $Y' := (Y \cap H)_{\mathrm{red}}$, fixed the forward-difference range to $2 \le r \le k - 3$, and replaced the char-$0$ Castelnuovo citation with a self-contained 2-line characteristic-free Hilbert-polynomial proof of $p_a(X) \le d - (k - 1) \le 2$.
6. **Dependency-discipline violation in Theorem~7(c) and Table~I:** Moved the citation of Chen's unrefereed 2026 preprint (`arXiv:2610.39364`) out of Unconditional Theorem~7(c) into Remark~3, making Theorem~7 strictly 100% unconditional and removing the `Unconditional^\dagger` footnote from Table~I.
7. **Missing proof of $V(I_2(C)) = R_{k-1} \cup \ell$ for $k \ge 5$ in Theorem~6:** Added an explicit 4-line catalecticant-minor proof showing that every $P \in V(I_2(C)) \setminus R_{k-1}$ lies on $\ell$, and independently verified Theorem~6 exhaustively over non-prime odd fields $\mathbb{F}_{25}$ (char~$5$, including $u = -1$) and $\mathbb{F}_{27}$ (char~$3$) for $k = 4, 5, 6$.
8. **Unproved sharpness/maximality range $q \ge 13$ in Theorem~1 and Appendix~B:** Corrected Theorem~1 to claim sharpness of $b \le (q+1)/2$ for all odd $q \ge 205$ (where the upper bound is proved), noting separately that the matching $((q+3)/2)$-arc exists for all odd $q \ge 3$ and is verified maximal at $p = 13, 17$ in Table~IV (eliminating the unproved maximality claim on $19 \le q \le 199$).
9. **Proof precision fixes across Lemmas~2 & 4, Theorems~3, 4(a), 5(b), and Proposition~1:** Added the omitted target shifts ($t \mapsto t - 4a$ in Theorem~3, $t \mapsto t - ka$ in Proposition~1), fixed the membership typo `avoids t \in \Sigma_d(A)` in Theorem~4(a), removed overlapping `cases` branches in Lemma~2, noted Riemann--Roch nondegeneracy in Lemma~4, and cleanly separated $n = q + 1$ from $n \le q$ in Theorem~5(b).
10. **Table~I & Table~III labeling/caption errors:** Fixed Table~I Row~1 from `"Max even elliptic order"` to `"Max elliptic coset length M(q)"` (matching $(q+1)/2 + s$) and removed the copy-paste `"and Exact R_3 Max Extendable Sizes"` suffix from Table~III's caption.
11. **Independent numerical & primary-source verification:** Re-ran `verify_audit_and_extensions.py` (all checks passed), ran exact-rational verification of Kaas--Buhrman's median inequality for $1 \le m \le a \le 60$, exhaustively verified all $N$ across every Hasse interval in Appendix~A ($305 \le q \le 1001$ and $3415 \le q \le 6001$), verified all 21 `.bib` entries (0 uncited), and trimmed the abstract to comfortably under 250 words.

## Known Limitations / Fatal Weaknesses (if any)

- **Blocking (Formal verification):** The paper-to-Lean map records partial verification of Lemma 3 and Theorems 6–7. Full numbered statements still need kernel-checked proofs.
- **Non-blocking (External preprint line-audit):** While abstracts, arXiv IDs, and theorem statements of the five 2026 preprints were verified against arXiv metadata (and verbatim for `arXiv:2605.29439`, `arXiv:2610.14496`, `arXiv:2610.39364`), a direct line-by-line check of the exact printed theorem/lemma numbers inside the full PDFs of `arXiv:2610.31460v4` and `arXiv:2612.14978` should be logged prior to any future validation.

## Concrete Next Steps

1. Formalize the unconditional core (Lemma~1, Theorem~2, Lemma~2, Lemma~3, Theorem~6, Theorem~7(a)--(b)) in Lean 4 under `lean/InfoTheory/PaperProofs/` and update the Paper-to-Lean map.
2. Perform a full-PDF line check of the cited theorem/lemma numbers in `arXiv:2610.31460v4` and `arXiv:2612.14978`.
3. Re-run `python3 scripts/check_papers.py --compile non-grs-mds-schur-classification` and `python3 scripts/stamp_paper_dates.py --check` prior to any promotion.
