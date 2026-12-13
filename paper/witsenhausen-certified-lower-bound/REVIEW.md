---
paper: witsenhausen-certified-lower-bound
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
paper_type: note
category: statistical-info-theory
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Note track, held at major-update after a fresh-context adversarial referee pass (Round 2): every analytic step of the genie/chain/split/mesh/rounding/envelope reduction re-derived and found valid for all Borel policies; the certified run re-executed with byte-identical per-residue values and the final assembly J*(0.2,5) >= 0.1516129743 >= 37903/250000 independently recomputed; secondhand policy costs and Witsenhausen Thm 3 checked against primary tables; four small presentation/rounding errors fixed (ratio 1.1008 -> 1.1009, Table III values rounded down, h(a)/grid-step notation clash, overstated Witsenhausen claim). Scores C4/N3/S3/E4: meets the Note bar except Correctness, which cannot be 5/5 while Lemmas 1-7 and Propositions 1-2 have no Lean backing."
next_steps: "(1) Lean 4 formalization of Lemmas 1-7, Corollary 1 and Propositions 1-2 in a PaperProofs module (the blocking item), or an explicit editorial ruling on Lean coverage for this computer-assisted Note. (2) Optional but recommended: a certified (interval) evaluation of one numerical policy cost near 0.1669, so that the within-10-percent claim rests on certified numbers at both ends. (3) Optional: TAC version of Grover-Park-Sahai vs arXiv v1 formulas; Baglietto et al. and Lee-Lau-Ho original tables (paywalled; values confirmed in four independent citing tables). (4) Coordinator: stamp_paper_dates --check, check_papers --compile, register slug, rebuild site."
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

---

## Round 2 — fresh-context referee (2026-12-13, independent adversarial referee agent; did not draft the manuscript)

### Scores and disposition

- **Correctness & Rigor: 4/5.** Every step audited below holds, and the computation re-runs identically. Not 5/5 under §1.6: Lemmas 1–7, Corollary 1 and Propositions 1–2 are proved only in the text (Lean verdict `NONE`).
- **Originality & Technical Novelty: 3/5.** The residue-lattice genie together with the cumulative-weight link bound (Lemma 2) and the supermodular split (Lemma 3) is a new and well-chosen combination; no prior scalar bound above about 0.035 at the benchmark was found (searches below). Each ingredient is elementary (projection/telescoping, supermodularity of the harmonic mean, Taylor/concavity), so 4/5 is not justified.
- **Significance & Scope: 3/5.** Moving the certified upper/lower ratio at the 58-year-old benchmark from about 4.9 to 1.10 is a real advance. It is one parameter pair, the method saturates near 0.158 at this spacing, and the topic sits on the control side of the IT boundary.
- **Clarity & Exposition: 4/5.** Clear barrier/ingredient/sharpness roadmap, short proofs, mechanics in appendices. Section IV is notation-dense ($h,K,S,P,Q,M,\star$, admissible tables); acceptable for a Note.
- **Disposition:** `major-update`, `paper_type: note`. Meets the Note thresholds on Novelty/Significance/Exposition. Correctness is blocked only by the Lean gate. Not an archive case.

### Strongest Case for Rejection

The paper certifies one number at one parameter pair with a ~2100 CPU-second computation whose analytic layer is a stack of elementary relaxations. That layer provably saturates near 0.158 (per the paper's own uncertified exploration), so it cannot settle $J^*$ without a new genie. Moreover, the headline "within 10.1 percent of optimal" compares a certified lower bound with a policy cost that is itself only a numerically evaluated (uncertified) integral. *Assessment:* not fatal for a Note. The lower bound is rigorous on its own; the upper values are reproduced to 6–8 digits by four independent groups; and Proposition 2 shows that the two-point genie route is capped at 0.1156, so the new ingredients are needed. A certified evaluation of one policy cost would remove the second objection (next step 2).

### Line-by-line audit (independent re-derivation)

- **Lemma 1 (crux: validity for all Borel policies).** Monotone rearrangement: comonotone coupling minimizes $\E(T(X_0)-X_0)^2$ given the law of $f(X_0)$; the mmse term depends only on that law because $Z\perp X_0$. Tonelli decomposition $x=r+id$; dropping $|i|>n$ and replacing $g(y)$ by a $(r,y)$-dependent constant are relaxations; $p(x_i)=w_i/(\sigma\sqrt{2\pi})$; evenness via $\tilde s_i=-s_{-i}$ and $x_{-i}(-r)=-x_i(r)$; u.s.c. of $V_n$ is correct. **Valid.**
- **Lemma 2.** For $v\ge s_j$: $p_i=s_{i+1}$ for $i<j$; $\sum_{i\ge j}(p_i-s_i)=\sum_{i\ge j}(\min(v,s_{i+1})-s_i)^+\le v-s_j$; sum of squares ≤ square of sum. Link $i$ collects $A_i(p_i-s_i)^2+B_{i+1}(p_i-s_{i+1})^2\ge t_i^2\psi(A_i,B_{i+1})$. Mirror case is symmetric. **Valid.** Corollary 1 is immediate from monotonicity of $\psi$, using $W_{\pm(n+1)}=0$.
- **Concavity/monotonicity/homogeneity of $G$**: each property passes through infima over $u$. **Valid.**
- **Lemma 3.** $\partial_a\partial_b\psi=2ab/(a+b)^3$; the increment identity was re-derived. Applied with $W_{i-1}(y)=w_{i-1}\phi(y+t_{i-1})$ and $W_{i+2}(y)=w_{i+2}\phi(y-t_i-t_{i+1})$, which matches (11)–(12). DP regrouping $\DR_i(t_i,t_{i+1})\to\DR_{i-1}(t_{i-1},t_i)$ matches the code (`Dsum = DLs[j] + DRs[j-1]`, indices [t_{j-1}, t_j]). **Valid.**
- **Proposition 2 normalization (drafter's flag).** Checked against Wu–Verdú (7)–(9): $X_0=\sigma X$, $X\sim P$. Their (40) gives $J^*(k^2,\sigma^2,B)=\min_{b\ge0}k^2(b-\sigma)^2+b^2\mathrm{mmse}(B,b^2)$ with $b^2\mathrm{mmse}(B,b^2)=\sqrt{2\pi}a^2\phi(a)\int\phi/\cosh(ay)$, which is our $V^{(2)}(\sigma)$ with $\eta=h_{\rm Witsenhausen}$. Their (41)–(42) average $J^*(k^2,\sigma^2|Y-Y'|^2/4,B)=V^{(2)}(\sigma|Y-Y'|/2)$. Restricting to symmetric $a\ge0$ only enlarges $V^{(2)}$ (convexity of the control cost and translation invariance of the mmse), so the ceiling holds for the true two-point value as well. Case bounds re-checked: $0.04\cdot1.7^2=0.1156$; $0.0676+3\cdot1.2534/89=0.10985$; $e^{4.5}=90.017$; $\sqrt{\pi/2}=1.25331$. Independent quadrature: $\sup V^{(2)}=0.107248$ at $\xi\approx1.67$. **Valid for every $\sigma$** ($V^{(2)}$ does not depend on $\sigma$).
- **Lemma 4.** Ratio $w_i(\rho)/w_i(r)=\exp(-x\delta/\sigma^2-\delta^2/2\sigma^2)$; $|z|\le1$ needs $|x|\le\sigma^2$ and $q\le1$; $e^z\le1+z+z^2$ on $|z|\le1$; under the two-point weights $\E\delta=0$ and $\E\delta^2=(r-r_j)(r_{j+1}-r)$. **Valid.**
- **Lemma 5 (curvature, drafter's flag).** The sech representation was re-derived. $\ell''=-\tfrac14-\tfrac{z^2}{4}\mathrm{sech}^2\le0$; $\ell'\le|z|/2$ for $t\ge0$; $|\ell'|\le t/4+|z|/2$; $(t/4+|z|/2)^2\le t^2/8+z^2/2$; the second-derivative expansion is correct; $\E|Z|=\sqrt{2/\pi}\le1$. Term maxima are $1$, $2/\sqrt e$, $16/e^2$, $2/e$; their sum is $5.11418<5.12<6$. **Valid.**
- **Lemma 6.** Common uniform dither: $\lfloor a+V\rfloor-\lfloor b+V\rfloor\in\{\lfloor a-b\rfloor,\lceil a-b\rceil\}$ with mean $a-b$. The two-point law with mean $t$ has variance $\le h^2/4$. Taylor bound gives $\tfrac34h^2\sqrt{w_iw_{i+1}}$. Deduction $(k^2/4+3/4)h^2=0.76h^2$. **Valid.**
- **Lemma 7 and envelope directions (drafter's flag).** $\partial_{A_1}=B^2/(A+A_1+B)^2$; log-derivative in $B$ positive; $A$ appears only in the denominator; mirror for $\DR$. Code: $\DL$ uses `A1min`, `Bmin` (numerator and denominator), `Amax`; $\DR$ uses `B1min`, `Amin`, `Bmax` with $\phi(0)$ when the argument interval straddles 0; prefactor $(\tau^-)^2$; boxes $[\max(\gamma-h,0),\gamma+h]\times[\max(\tau-h,0),\tau+h]$. Cells for $A$ always have 0 at an endpoint. **All directions correct.**
- **Proposition 1.** Overflow charge needs $M\le(S+1)h$ ($4.5\le4.52$). Dropped terms are nonnegative. $|t'_i-t_i|<h$ puts the true gaps in the envelope boxes. Range limits are set to 0. The deduction integral $\int_0^{d/2}\sum_{|i|\le n}w_i\le\frac12\sigma\sqrt{2\pi}$ follows by the $r\mapsto-r$ symmetry of the full lattice sum. Chain $\Phi_j-Ch^2\sum\hat w\le\inf_uT\le G(\hat w)\le G(w(r_j))$. **Valid.** DP recursion (overflow rows/columns, feasibility masks, control charges) checked against (17).
- **Theorem 1 and Appendix B.** $(n+\frac12)d=21.76\le25$; $q=0.0752941$; Riemann sums $<2^{15}$ terms ($\approx10224$ for $F$, $\approx2300$ for $D$); DP path depth $\le62$ roundings, and $(1-2^{-53})^{64}>1-10^{-12}$. 50-digit $\pi$ verified; $2.506629^2=6.2831890>2\pi$.

### Re-execution and independent checks

- `python3 certify_lower_bound.py --procs 10`, run unchanged on 2026-12-13 (Apple M4, 10 cores, 277 s wall, concurrent with another job). All 18 `DP_lo` values and both final lines are **identical** to `certify_lower_bound.out.txt`: `J*(0.2,5) >= 0.15161297`, `37903/250000`.
- Independent exact re-assembly from the printed DP values (with $\pm5\times10^{-13}$ print slack) gives $0.151612974347$ in both cases. "0.15161297…" is a correct prefix, and $37903/250000$ is rounded down.
- Independent float re-implementation of $\Phi$ (`code/referee_float_dp.py`: point-evaluated midpoint tables, no envelopes) gives $\Phi(w(0))=0.754681$ and $\Phi(w(d/2))=0.754427$. These are 1.3% above the certified $0.745077$ and $0.744677$, which is the expected direction and size: the certified tables are lower envelopes, and the drafter's quadrature check found the $D$ envelopes $\ge5.7\%$ below. The two DP implementations were written independently and agree in structure and trend.
- Independent quadrature of the prior bounds: Witsenhausen Thm 3 $=0.0208953$ and GPS Thm 2 ($m=1$) $=0.0276048$ at $P=0.670$, matching Table I. The GPS Thm 3 code was checked against arXiv v1 Thm 3 and eq. (7): $c_m$, $d_m$, $\kappa_2$, $\eta$ are transcribed correctly, and $(\sigma_G,L)$ may be optimized per $P$.

### Primary sources inspected in this round (§1.3)

| Reference | Version inspected | Where | Checked |
|---|---|---|---|
| Witsenhausen (1968) | Scanned SIAM J. Control article (pp. 131–147), openly posted on an instructor's course-reference page | `https://mcrotk.github.io/courses/references/counterexample.pdf` | Lemma 15 ($J^*=V_k(\sigma)=\min_a[k^2(a-\sigma)^2+h(a)]$, $h(a)=\sqrt{2\pi}a^2\phi(a)\int\phi/\cosh(ay)$); Lemma 16; Thm 2 (existence of parameters with $J^*<J_a^*$, two-point design, $k\to0$ limit $0.404230878$); Sec. 7, **Thm 3**: $J^*\ge\frac1\sigma\int\phi(\xi/\sigma)V_k(\xi)\,d\xi$ ("a loose but positive lower bound"). Matches the manuscript. |
| Wu–Verdú (CDC-ECC 2011) | Proceedings PDF, pp. 5732–5737 | skoge.folk.ntnu.no …/1145.pdf | (5)–(9), (24)–(25), Thm 3 (concavity), (40), Thm 4 (41)–(42), the sentence on recovering [1, Thm 3] |
| Tseng–Tang (CDC 2017) | Proceedings PDF (author site) | people.ece.cornell.edu/atang/pub/17/CDC17.pdf | Table I: 0.166897, 0.16692291, 0.16692462, 0.1670790, 0.1701, 0.40425320; reference list (bib data for 8 entries) |
| Karlsson et al. (ACC 2011) | Proceedings PDF, pp. 5348–5353 | skoge.folk.ntnu.no/prost/proceedings/acc11/data/papers/0167.pdf | Table I: Witsenhausen 0.40425320, Baglietto 0.1701, Lee et al. 0.16731321, Li et al. 0.1670790, own 4-step 0.16692462; Table II convergence |
| Li–Marden–Shamma (CDC 2009) | Published PDF from the Caltech authors repository (doi 10.1109/CDC.2009.5400596), pp. 157–162 | authors.library.caltech.edu/80218 | Table I: 0.404253, 0.1717 (Ho–Lee), 0.1701 (Baglietto), 0.1673132 (Lee et al.), own 0.1670790 |
| Mehmetoglu–Akyol–Rose (ISIT 2014) | arXiv:1402.0525 (submission version) | arxiv.org/pdf/1402.0525 | Table I (0.404253, 0.1701, 0.1673132, 0.1670790, 0.16692462); Table II (5-step 0.16692291) |
| Grover–Park–Sahai | arXiv:1003.0514v1 (only version) | arxiv.org/pdf/1003.0514v1 | Abstract (factor 8), Thm 2 (eq. (5)), Thm 3 and (7), Table I (0.1673132, 0.1670790). TAC version: Crossref metadata only (58(9):2189–2204, Sep. 2013, doi matches bib). |
| Baglietto et al. (TAC 2001); Lee–Lau–Ho (TAC 2001) | Not accessible (paywall). Their costs 0.1701 and 0.1673132 (0.16731321) are confirmed in four independent citing tables (Tseng–Tang, Karlsson et al., Li et al., Mehmetoglu et al.); bib metadata matches those reference lists. | — | — |
| Grover thesis (UCB/EECS-2011-1); Grover–Sahai arXiv:1009.2528 | Full texts searched | eecs.berkeley.edu; arXiv | No benchmark lower-bound value. **The figure 0.03708 remains untraced**; the manuscript correctly does not use it. |
| Crossref | — | api.crossref.org | Metadata of Witsenhausen 1968, Papadimitriou–Tsitsiklis 1986, Mitter–Sahai 1999, GPS 2013 and GWS 2015 match `references.bib` |

Novelty search this round: "Witsenhausen counterexample new lower bound optimal cost benchmark 2024 2025 2026 arXiv" and "… lower bound 0.037 k=0.2 σ=5". Found Lu–Li (arXiv, Oct. 2026; linear-optimality region, no costs at the benchmark), Telsang–Djouadi–Charalambous (arXiv:2509.11013; policy computations), Zhao–Oechtering–Le Treust (arXiv:2408.02807; vector/non-causal Gaussian costs) and Le Treust (arXiv:2102.02673; genie-aided outer bound for the coordination version). None gives a scalar benchmark lower bound. Optional: cite Park–Grover–Sahai (CDC 2009), the first constant-factor lower-bound paper; GPS 2013 subsumes it in the scalar case.

### Errors found and fixed in this round

1. **Outward rounding of the ratio (Sec. I-C).** $0.166897/0.151612=1.100817$, so "within a factor $1.1008$" rounded an upper bound down. Changed to $1.1009$. "10.1 percent" was already correct.
2. **Table III.** The $\Phi_j$ values were printed round-to-nearest at 12 decimals under a "$\Phi_j\ge$" header. Each was truncated to 11 decimals; no printed value ended in 0, so the truncation is $\le$ the underlying float. The caption now says "rounded down to 11 decimals". The final assembly uses the exact floats and is unaffected.
3. **Notation clash.** $h(a)$ (two-point mmse) collided with the grid step $h$. Renamed to $\eta(a)$, and Witsenhausen Lemma 15 is now cited as the source of the formula.
4. **Overstatement.** Witsenhausen's Thm 2 is existential ("there exist values of the parameters"). The text now reads "for suitable parameters, a two-level quantizer beats every affine policy".
5. **Footnote 1.** "evaluations of the published formulas" changed to "of the stated bounds (… specialized to dimension one)", because the GPS formulas were read in arXiv v1, not the TAC version.

Re-compiled: `check_papers.py --compile witsenhausen-certified-lower-bound`: 0 errors and no slug-specific warnings. An independent `tectonic` build shows 0 overfull boxes, 0 undefined references or citations, and 15 pages. `stamp_paper_dates.py --check`: exit 0. Leakage grep: clean. All 13 bib entries are cited, `amsthm` appears only in a comment, and the abstract is 248 words with no math displays, citations or references.

### Remaining blockers

- **Lean gate (§1.6):** Lemmas 1–7, Corollary 1 and Propositions 1–2 are `NONE`. Theorem 1 is `NUMERIC` conditional on them. Correctness cannot be 5/5 until they are formalized or an editorial ruling is made.
- Non-blocking: certify one policy cost; consult the TAC version of GPS; consider citing Park–Grover–Sahai CDC 2009.
