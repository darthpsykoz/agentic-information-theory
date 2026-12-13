---
paper: witsenhausen-certified-lower-bound
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: statistical-info-theory
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Note track, held at major-update after drafting Pass 0/1: certified J*(0.2,5) >= 37903/250000 = 0.151612 for Witsenhausen's counterexample (ratio 1.1008 to the best reported policy cost 0.166897, against ~4.9 for the best published lower bound evaluated at the benchmark); the final evaluation is NUMERIC (directed rounding, re-run by the drafter in 256 s), but the analytic lemmas (genie, cumulative-weight link bound, supermodular split, mesh, rounding, curvature, envelopes, finite reduction, two-point ceiling) are proved only in the text (Lean verdict NONE)."
next_steps: "(1) Fresh-context adversarial referee pass (Pass 2). (2) Lean 4 formalization of Lemmas 1-7 and Propositions 1-2 under a new PaperProofs module, or an explicit editorial ruling. (3) Optional: check the TAC journal version of Grover-Park-Sahai (2013) against the arXiv v1 formulas evaluated for Table I, and the original Witsenhausen (1968) Thm 3 against its Wu-Verdu restatement. (4) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug, rebuild site."
tags: [witsenhausen-counterexample, decentralized-control, nonclassical-information, mmse, genie-aided-bounds, lower-bounds, computer-assisted-proof, certified-computation]
---

# Peer Review & Editorial Ledger: `witsenhausen-certified-lower-bound`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update`), after drafting Pass 0/1 only.
- **Preprint category:** `Note Preprint`. The contribution is one focused, certified bound at the founding benchmark of decentralized control, plus a short structural explanation (Proposition 2) of why the classical two-point genie cannot reach it. The method (lattice-residue genie, cumulative-weight chain relaxation, supermodular split, DP) is reusable for any $(k,\sigma)$, but the paper evaluates it at one parameter pair and does not determine $J^*$ or any structural property of optimal policies, so it is not a Full Paper.
- **4-axis self-scores by the drafting agent (not a referee verdict):**
  - **Correctness & Rigor:** `4/5`. Every proof step was re-derived during drafting (log below), and the certified computation was re-run unchanged. It cannot be `5/5` under §1.6 while the analytic lemmas on which Theorem 1 depends have no Lean backing (verdict `NONE`).
  - **Originality & Technical Novelty:** `4/5`. Genie-aided lower bounds go back to Witsenhausen (reveal $|X_0|$) and Wu–Verdú (two-point scale mixtures). Revealing the residue modulo a lattice, the cumulative-weight link bound (Lemma 2) and the supermodular split of $ab/(a+b)$ (Lemma 3) appear new in this context; none was found in the sources searched (log below).
  - **Significance & Scope:** `3/5`. The upper/lower ratio at the benchmark drops from about 4.9 (best published lower bound we could evaluate, 0.0343) to 1.1008. That is a material change for a 58-year-old problem. Against this, it is one parameter pair and a computer-assisted number.
  - **Clarity, Conciseness & Exposition:** `4/5`. Roadmap in Section I (barrier, ingredients, sharpness). Analytic lemmas in Sections III–IV with short proofs; curvature proof and certification mechanics in the appendices. 15 pages single-column.
- **Standalone compliance:** no repository paths, agent names or internal file names in `main.tex` / `references.bib`. The code directory is referred to only as "the supplementary code". (`check_papers.py` result recorded below.)
- **Build check:** see Round 1 log.

## Strongest Case for Rejection (Mandatory Adversarial Check)

- **It is one number.** The paper certifies a lower bound at a single parameter pair, by a heavy computation (≈ 2100 CPU-seconds of tables and DP). It does not determine $J^*$, does not prove any property of optimal policies, and the method itself saturates near $0.158$ at $d\approx2.5$ (floating-point exploration, Section VI), so it cannot close the gap without new ideas.
- **The analytic ingredients are elementary.** Lemma 2 is a projection/telescoping argument, Lemma 3 is supermodularity of the harmonic mean, Lemmas 4–6 are concavity and Taylor bounds. A referee could argue that the paper is "a careful numerical relaxation", not a theory.
- **Trust base.** The certificate trusts IEEE-754 binary64 correct rounding, Python's `decimal`, and the correspondence between ~300 lines of NumPy code and the mathematics (audited by two agents and cross-checked numerically, not formally).
- **Why it is (probably) overcome for a Note.** (a) The prior state at this benchmark is a factor ≈ 4.9 gap that has stood since the first numerical policies (2001); reducing it to 1.10 with a fully rigorous bound is a qualitative change, and it shows the 25-year-old numerical policies are near-optimal. (b) Proposition 2 explains precisely why the classical genie route is capped at 0.1156 for every $\sigma$ at $k=0.2$, so the chain/lattice genie is a necessary new ingredient, not a refinement. (c) The pipeline applies verbatim to any $(k,\sigma)$. If a referee rates Novelty or Significance `<= 2`, the honest fallback is archival of the manuscript with the result kept in the attempt log.
- **Loophole risk.** None: the bound is over all Borel policy pairs; no regularity assumption is added (monotone rearrangement is a reduction, not an assumption).

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (residue genie, incl. monotone rearrangement and evenness in $r$) | none; complete proof in text (Tonelli + pointwise minimization) | `NONE` (Lean queue) |
| Lemma 2 (cumulative-weight link bound) | none; complete proof in text (disjoint-interval projection argument) | `NONE` (Lean queue) |
| Corollary 1 (four-level relaxation) | immediate from Lemma 2 + monotonicity of $\psi$ | `NONE` (Lean queue) |
| Lemma 3 (supermodular split) | none; two-line proof | `NONE` (Lean queue) |
| Proposition 2 (two-point ceiling $V^{(2)}\le0.1156$ at $k=0.2$) | none; elementary proof with explicit constants ($e^{4.5}>89$, $\sqrt{\pi/2}\le1.2534$); uses Wu–Verdú (40)–(42) (cited) for the form of the bounds | `NONE` + `CITED` |
| Lemma 4 (residue mesh) | none; complete proof | `NONE` (Lean queue) |
| Lemma 5 (curvature $F''\le6\sqrt{ab}$) | none; proof in Appendix A (constant $<5.12$) | `NONE` (Lean queue) |
| Lemma 6 (grid rounding) | none; complete proof | `NONE` (Lean queue) |
| Lemma 7 (monotone integrands) | none; complete proof | `NONE` (Lean queue) |
| Proposition 1 (finite reduction, deduction $(k^2/4+3/4)h^2$) | none; complete proof | `NONE` (Lean queue) |
| Theorem 1 ($J^*(0.2,5)\ge37903/250000$) | `code/certify_lower_bound.py` (50-digit `decimal` Gaussian values stepped 2 ulp outward; one-ulp `nextafter` per table operation; summation factor $1-2^{-30}$; DP factor $1-10^{-12}$; exact `Fraction` assembly; $\sqrt{2\pi}<2.506629$). Conditional on the `NONE` rows above. | `NUMERIC` |
| Table I values for Witsenhausen ($\approx0.021$), GPS ($\approx0.028$, $\approx0.034$), float ceiling $\approx0.1072$ | `code/prior_bounds_float.py` (floating point, footnoted as such; not numbered results) | — |
| Section VI exploration numbers ($\approx0.144$, $\approx0.158$) | `code/explore_genie_value.py` (floating point, explicitly "not certified" in text) | — |

### Reproduction commands and runtimes (run by the drafting agent on 2026-12-13; Apple M4, 10 cores, Python 3.14.3, NumPy 2.4.4, SciPy installed)

Run from `paper/witsenhausen-certified-lower-bound/code/`:

| Command | Output (key line) | Wall time |
|---|---|---|
| `python3 certify_lower_bound.py --procs 10` | `rigorous lower bound J*(0.2,5) >= 0.15161297`, `i.e. J*(0.2,5) >= 37903/250000`; all 18 per-node DP values identical to the earlier independent referee run | 255.6 s (2145 s CPU) |
| `python3 -W ignore cross_checks.py` | lemma slack $\ge -1.4\times10^{-14}$; split slack $+9.1\times10^{-15}$; DP = brute force on two 5-point chains; F0 tables $\ge0.12\%$ below quadrature, D envelopes $\ge5.7\%$ below; $\sup F''/\sqrt{ab}\approx1.000$ | 12 s |
| `python3 prior_bounds_float.py` | Witsenhausen $\approx0.02090$; ceiling $\approx0.10725$ at $\xi=1.670$; GPS Thm 2 $\approx0.02760$; GPS Thm 3 $\approx0.03431$ | 19 s |
| `python3 explore_genie_value.py full 2.5` | single-weight relaxation $0.1406$; exact-chain local-search upper estimate $0.15776$ | 218 s |
| `python3 explore_genie_value.py edge 1.6 2.0 2.6 3.4 4.0 4.08 4.12 4.25 5.0` | max $0.14364$ at $d=4.08$ (see `explore_edge_scan.out.txt`) | 99 s |

Trusted base of Theorem 1: IEEE-754 binary64 with round-to-nearest for `+,*,/` (NumPy elementwise and reductions), `numpy.nextafter`, CPython `decimal` (exp/sqrt correctly rounded at 50 digits), `fractions.Fraction`. numpy's `exp` is not used in the certified path.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Tseng, Tang (CDC 2017) | Published proceedings PDF (IEEE CDC 2017 header, pp. 5014–5019), author site | `https://people.ece.cornell.edu/atang/pub/17/CDC17.pdf` | Table I (k = 0.2, σ = 5): 0.166897 (theirs), 0.16692291 (Mehmetoglu et al.), 0.16692462 (Karlsson et al.), 0.1670790 (Li et al.), 0.1701 (Baglietto et al.), 0.40425320 (Witsenhausen); reference list used for bibliographic data of [BPZ01, LLH01, LMS09, KGOS11, MAR14, PT86, MS99] |
| Wu, Verdú (CDC-ECC 2011) | Published proceedings PDF, pp. 5732–5737 | `https://skoge.folk.ntnu.no/prost/proceedings/cdc-ecc-2011/data/papers/1145.pdf` | eqs. (24)–(25) (transport formulation); Lemma 1(f); eq. (40) ($J^*(k^2,\sigma^2,B)$, $b^2\mathrm{mmse}(B,b^2)$ formula); Thm 4, eqs. (41)–(42), and the sentence "choosing the coupling Y' = −Y in (42) recovers the lower bound in [1, Theorem 3]" |
| Grover, Park, Sahai (2013) | arXiv:1003.0514v1 (2 Mar 2010, preprint title "The finite-dimensional Witsenhausen counterexample"); TAC 58(9):2189–2204 version **not accessed** (metadata from bibliographic records) | `https://arxiv.org/pdf/1003.0514v1` | Abstract ("factor of 8"); Sec. I (Witsenhausen's Sec. 7 bound "loose" for small k, large σ); Thm 2 (κ formula, eq. (5)); Thm 3 and eq. (7) (evaluated at m = 1 for Table I); Table I (benchmark costs 0.1673132, 0.1670790) |
| Grover, Wagner, Sahai (2015) | arXiv:1306.5018v1 (20 Jun 2013); T-IT 61(4):1539–1549 metadata via bibliographic records | `https://arxiv.org/pdf/1306.5018` | Abstract/introduction only (factor 1.3 for the asymptotic vector problem) |
| Witsenhausen (1968) | **Not accessed** (SIAM paywall). Thm 3 is cited through the Wu–Verdú restatement; the two-level quantizer cost through Tseng–Tang Table I. | — | — |
| Baglietto et al. (2001); Lee et al. (2001); Li et al. (2009); Karlsson et al. (2011); Mehmetoglu et al. (2014) | Not re-read; values taken from Tseng–Tang Table I and GPS Table I (secondary, consistent with each other). An earlier attempt-level check read the Karlsson et al. ACC PDF (Tables I–II, 0.16692462). | — | cost values only |
| Mitter, Sahai (1999) | Not read; metadata from the Springer chapter record (doi 10.1007/BFb0109735); pages from Tseng–Tang ref. [2] | — | cited generically |
| Papadimitriou, Tsitsiklis (1986) | Not read; metadata from Tseng–Tang ref. [8] | — | cited generically (NP-completeness of a discrete version) |
| Telsang, Djouadi, Charalambous (2020) | arXiv:2009.13680v1 abstract page | `https://arxiv.org/abs/2009.13680` | cited generically as recent numerical work |

**Problem-statement figures not used.** The figure $0.03708$ sometimes quoted as the best lower bound at the benchmark could not be traced to a source; our evaluation of Witsenhausen's bound gives $0.0209$ and of GPS Thms 2–3 (arXiv v1, $m=1$) $0.0276$ and $0.0343$. The figure $0.166922310$ quoted as the best upper bound matches no published digit string; the closest is Mehmetoglu et al.'s $0.16692291$, and the smallest reported value is Tseng–Tang's $0.166897$. The manuscript uses only the sourced values.

**Novelty search (2026-12-13).** Web searches: "Witsenhausen counterexample lower bound k=0.2 sigma=5 numerical lower bound optimal cost"; "Witsenhausen counterexample 2020..2025 neural network learning optimal controller cost 0.1669 OR lower bound new"; "Witsenhausen counterexample lower bound convex relaxation / semidefinite / polynomial optimization / moment 2018–2024"; plus the searches recorded at attempt level (genie + dynamic programming, scalar lower bound 2023–2026, Kulkarni–Coleman convex relaxation, Le Treust–Oechtering genie-aided outer bounds for the vector/coordination version). Recent numerical work (Telsang et al. 2020, 2025; Mehmetoglu et al. arXiv 2016) reports policy costs only. No scalar lower bound above about $0.04$ at the benchmark, and no lattice/residue genie with a chain relaxation, was found.

## Round-by-Round Review Log

### Round 1 (2026-12-13, drafting agent, Pass 0/1)

- **Sources.** Built from the genie framework (residue genie, single-weight link bound, mesh and rounding devices) of the first attempt, the cluster-chain attempt (cumulative-weight lemma, supermodular split, box envelopes, pair-state DP) and the referee attempt that re-implemented the certificate with directed rounding and confirmed every step. All referee repairs applied: the certificate is the directed-rounding one (not the float64-with-margins one); the constant $0.151612$ (not $0.15159$) comes from $\sqrt{2\pi}<2.506629$; the float scan numbers are labelled non-certified; the monotonicity of the genie value along $d,d/2,\dots$ is stated with its one-line proof in Section VI; the upper bound used is Tseng–Tang's $0.166897$.
- **Mathematical correctness (re-derived while writing).**
  - Lemma 1: rewritten as a direct pointwise-minimization argument (no conditional-mmse formalism). Checked Tonelli, truncation direction, $p(x_i)=w_i/(\sigma\sqrt{2\pi})$, measurability of $V_n$ (u.s.c.), evenness by $\tilde s_i=-s_{-i}$.
  - Lemma 2: replaced the telescoping proof by a shorter one: for $v\ge s_j$ the nondegenerate intervals $[s_i,p_i]$, $i\ge j$, have disjoint interiors inside $[s_j,v]$, so $\sum(p_i-s_i)^2\le(\sum(p_i-s_i))^2\le(v-s_j)^2$; the $i<j$ terms vanish. Mirror case checked.
  - Lemma 3: increment identity re-derived: $(A+A_1)B/(A+A_1+B)-AB/(A+B)=A_1B^2/((A+A_1+B)(A+B))$.
  - Lemma 4: re-derived with the condition $|x_i(r)|\le\sigma^2$ (here $21.76\le25$) and $q\le1$ so that $|z|\le1$; $e^z\le1+z+z^2$ on $|z|\le1$; mean of $\delta^2$ is $(r-r_j)(r_{j+1}-r)\le q^2/4$. Applied directly to $G=\inf_uT_4$ (concave, nondecreasing, 1-homogeneous), which is cleaner than the expectation-inside form; the second inequality (weights) controls the $h^2$ deduction.
  - Lemma 5: re-derived $\ell''\le0$, $g'\le g|z|/2$ (uses $t\ge0$), $g''\le g(t/4+|z|/2)^2$; maxima $1,2/\sqrt e,16/e^2,2/e$ at $t=0,2,4,2\sqrt2$; sum $5.114<5.12<6$.
  - Lemma 6: two-point unbiased rounding; gap rounding $\lfloor a+V\rfloor-\lfloor b+V\rfloor\in\{\lfloor a-b\rfloor,\lceil a-b\rceil\}$ with mean $a-b$; $d/h=128$ exactly in binary; deduction $k^2/4+3/4=0.76$.
  - Lemma 7 and Appendix B: directions of every envelope factor re-checked against the code (`Amax`, `Bmin` in $D^L$; `Amin`, `Bmax`, `B1` in $D^R$; `(t^-)^2`; $\phi(0)$ when the interval straddles 0, needed only for the $B_{\max}$ factor).
  - Proposition 1: deduction integrates to $\le(k^2/4+3/4)h^2$ using $\sum_jc_jw_i(r_j)\le(1+q^2/4)\int w_i$ and $\int_0^{d/2}\sum_iw_i\le\sigma\sqrt{2\pi}/2$; overflow charge needs $M\le(S+1)h$ ($4.5\le4.52$); dropped $D$ terms and order constraints only lower the DP; DP indexing ($D^L_i$ on $(t_{i-1},t_i)$, $D^R_{i-1}$ on $(t_{i-1},t_i)$) matches the code.
  - Proposition 2 (new in the manuscript, from the first attempt's Claim 3, re-proved): $h(a)\le a\sqrt{\pi/2}e^{-a^2/2}$; three cases; $0.0676+0.0423<0.1156$. Normalization against Wu–Verdú (9), (40): $J^*(k^2,\sigma^2|Y-Y'|^2/4,B)=V^{(2)}(\sigma|Y-Y'|/2)$. Float sup $0.10725$ consistent.
  - Outward rounding of printed constants: $0.15161297\ldots\to0.151612=37903/250000$ (down); ratio $0.166897/0.151612=1.10082\to$ "factor $1.1008$", "within 10.1 percent"; ceiling $0.1156$ is an upper bound printed exactly.
- **Novelty & literature check.** See the log above.
- **Standalone formatting.** IEEEtran 12pt one-column, `newtxtext`, no `amsthm`, `\IEEEPARstart`, short-title `\markboth`, `\thispagestyle{plain}`, abstract one paragraph of 248 words without displays, cites or refs, `IEEEkeywords`, `\thanks` and Acknowledgment following the exemplar pattern (the Acknowledgment states the lemmas are not Lean-formalized). 13 bib entries, all cited.
- **Compile.** `tectonic -X compile main.tex`: 0 errors, 0 undefined references/citations, 0 overfull hboxes (two underfull boxes in the `\thanks` URL line, as in other papers). 15 pages. `check_papers.py` and `stamp_paper_dates.py --check` results are recorded in the drafter's final report.

## Known Limitations / Fatal Weaknesses

- The analytic lemmas are not Lean-formalized (§1.6 gate); the paper is held at `major-update` for this reason.
- Witsenhausen (1968) and the TAC version of Grover–Park–Sahai were not accessed; Table I values for these bounds are our floating-point evaluations of the restated (Wu–Verdú) and preprint (arXiv v1) formulas, flagged as such in a footnote.
- Upper-bound values of the five numerical-policy papers are taken from Tseng–Tang's and GPS's tables (secondary).
- The certificate's trust base includes IEEE-754 hardware arithmetic, Python `decimal`, and the code-to-mathematics correspondence (audited, not formal).

## Concrete Next Steps

1. Fresh-context adversarial referee pass (Pass 2). Suggested checks:
   - (a) Re-derive Lemmas 1–7 and Propositions 1–2 independently, especially the direction of every envelope factor (Lemma 7, Appendix B) and the deduction constant in Proposition 1.
   - (b) Re-run `certify_lower_bound.py` (≈ 4–5 min on 10 cores) and audit its rounding directions and the DP indexing against (17).
   - (c) Check the normalization claim in Proposition 2 against Wu–Verdú (9), (40)–(42).
   - (d) Judge Novelty/Significance against the "one number" objection.
2. Lean formalization of Lemmas 1–7 and Propositions 1–2 (a new PaperProofs module), or an explicit editorial ruling for this computer-assisted Note.
3. Coordinator: `stamp_paper_dates.py --check`, `check_papers.py --compile witsenhausen-certified-lower-bound`, register slug in `PAPER_PROBLEMS`, rebuild site.
