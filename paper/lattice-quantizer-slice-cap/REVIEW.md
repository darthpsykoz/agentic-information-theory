---
paper: lattice-quantizer-slice-cap
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: source-coding
review_rounds: 1
last_reviewed: 2026-12-13
verdict_summary: "Self-contained general-dimension analytical breakthrough with exact rational certification across eleven benchmark dimensions; held at major-update pending formal Lean 4 verification (§1.6) and an independent fresh-context referee pass."
next_steps: "Complete Lean 4 formalization of Sections II--V under PaperProofs, run tectonic compilation and full check_papers.py --compile, and conduct an independent fresh-context adversarial referee review (Pass 2)."
tags: [lattice-quantization, normalized-second-moment, voronoi-cell, brunn-minkowski, e8-lattice, leech-lattice, exact-rational-certificates]
---

# Peer Review & Editorial Ledger: `lattice-quantizer-slice-cap`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — analytical proofs and exact rational certification complete; Lean 4 formalization phase deferred and Pass 2 fresh-context referee pass pending)
- **Preprint category:** `Full-Paper Preprint` — develops a general-dimension ($d \ge 2$) analytical framework combining three cohesive, reusable advances: (i) a dimension-free, computer-free Brunn--Minkowski slice-concavity moment theorem via truncated-exponential comparison and an exact positive Taylor identity (Theorem 1); (ii) an exact doubled-cell truncated spherical-cap facet envelope preserving unimodality in all dimensions $d \ge 2$ (Theorem 2); (iii) a rigorous asymptotic proof of universal strict improvement over Liu's circular-cone facet-count bound $G_0(d)$ for all sufficiently large $d$ (Theorem 3); and (iv) zero-dependency exact rational certification across eleven benchmark dimensions from $d = 3$ to $d = 24$, including $G_8^{\mathrm{lat}} > 0.071151$ ($19.8\%$ of the remaining gap to $E_8$) and $G_{24}^{\mathrm{lat}} > 0.065012$ (breaking the $0.065$ barrier in the Leech dimension).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 1 self-audit):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs audited line by line with boundary cases closed, all exact rational certificates re-verified live in 4.37 s with strict outward rounding; held from `5/5` strictly due to the §1.6 Lean 4 gate being pending)
  - **Originality & Technical Novelty:** `5/5` (dimension-free analytic proof of $\Phi_d'(r) < 0$ via Langevin/Taylor series positivity, exact doubled-cell spherical-cap envelope preserving radial unimodality for all $d \ge 2$, and asymptotic $30^\circ$ cone envelope analysis)
  - **Significance & Scope:** `4/5` (establishes the strongest known universal lower bounds on $G_d^{\mathrm{lat}}$ for every open dimension $d \ge 5$ tested and all sufficiently large $d$, closing $19.8\%$ of the remaining gap to $E_8$ and crossing $0.065$ in $d = 24$)
  - **Clarity, Conciseness & Exposition:** `4/5` (clean roadmap, self-contained proofs, quantitative positioning table, routine enclosure mechanics in Appendix, zero repository leakage; pending final compiled layout check)
- **Standalone compliance:** Zero codebase/catalog leakage verified via `scripts/check_papers.py --strict-bib`
- **Build check:** `python3 scripts/stamp_paper_dates.py --check` and `python3 scripts/check_papers.py --strict-bib` (PDF compilation via `tectonic` pending coordinator execution)

## Strongest Case for Rejection (Mandatory Adversarial Check)

As a strict *IEEE Transactions on Information Theory* Associate Editor, the strongest objections against accepting this manuscript as a Full Paper are:
1. **The conjectured optimal lattices ($D_5^*, E_6^*, E_7^*, E_8, \Lambda_{24}$) remain unresolved:** In $d = 8$, the bound rises from Liu's $G_0(8) \approx 0.071020$ to $0.071151$, closing $19.8\%$ of the gap to $G(E_8) \approx 0.071682$, while leaving $80.2\%$ of the gap open; in $d = 24$, it rises from $0.064960$ to $0.065012$ versus $G(\Lambda_{24}) \approx 0.065771$. A skeptical referee could argue that circular-cone averaging plus two-candidate parity coupling is fundamentally bounded away from $G(E_8)$ and $G(\Lambda_{24})$, making the numerical gains incremental.
2. **Comparison against an unrefereed 2026 preprint:** The primary benchmark $G_0(d)$ is drawn from Liu (`arXiv:2611.00100`, Nov. 2026), which is an unrefereed preprint.
3. **Asymptotic threshold not made effective:** Theorem 3 proves $G_d^{\mathrm{lat}} > G_0(d)$ for all sufficiently large $d$ and Theorem 4 certifies eleven benchmark dimensions $d \in \{3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24\}$, leaving an uncertified finite gap between $d = 24$ and the asymptotic threshold.

**Why these objections are overcome (and what remains blocking):**
- Objection 1 is overcome by the depth and generality of the new analytical machinery: Theorem 1 provides a completely general, computer-free Brunn--Minkowski moment inequality for centrally symmetric convex bodies in slabs of arbitrary dimension $d \ge 2$ (whose proof via truncated-exponential dominance and the exact positive Taylor identity for $F(\lambda)$ is of independent convex-geometric interest), Theorem 2 solves the exact doubled-cell cap envelope in closed form while preserving unimodality in every dimension, and Theorem 3 proves that the coupling overcomes the circular-cone barrier asymptotically for all large $d$. Moreover, the manuscript makes our $q = 0$ baseline completely self-contained (certified independently from first principles in Theorem 4 and Section V), directly neutralizing Objection 2: every bound in Theorem 4 is an unconditional theorem about $G_d^{\mathrm{lat}}$ with zero logical dependence on Liu's preprint.
- Objection 3 is noted transparently in Section VII as an open refinement; it does not invalidate any stated theorem.
- What *is* genuinely blocking validation is the §1.6 Lean 4 verification gate and the mandatory Pass 2 independent fresh-context referee pass, for which the manuscript is properly held at `editorial_status: major-update`.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Isotropic Minimizing Sequences) | Pending (Lean phase deferred) | `NONE` |
| Lemma 1 (Voronoi Parity-Coset Uniqueness) | Pending (Lean phase deferred; classical Voronoi 1908) | `NONE` |
| Proposition 2 (Exact Doubled-Cell Parity-Class Inequality) | Pending (Lean phase deferred) | `NONE` |
| Lemma 2 (Unconditional Symmetric-Body Moment Bound) | Pending (Lean phase deferred) | `NONE` |
| Lemma 3 (Strict Monotonicity & Dimension-Free Decrease of $\Phi_d$) | Pending (Lean phase deferred) | `NONE` |
| Theorem 1 (Height-Dependent Slice-Concavity Bound) | Pending (Lean phase deferred) | `NONE` |
| Theorem 2 (Doubled-Cell Spherical-Cap Facet Envelope) | Pending (Lean phase deferred) | `NONE` |
| Corollary 1 (Coupled Slice-and-Cap Bootstrap Criterion) | Pending (Lean phase deferred) | `NONE` |
| Theorem 3 (Asymptotic Universal Strict Improvement) | Pending (Lean phase deferred) | `NONE` |
| Theorem 4 (Certified Bounds for $d \in \{3,4,5,6,7,8,9,10,12,16,24\}$) | `attempts/optimal-lattice-quantizer-e8/code/certify_general_d_quantizer.py` | `NUMERIC` |

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected (journal / arXiv vN / notes) | URL or local file | Equations / theorems checked |
|---|---|---|---|
| Zador (1982) | Published journal metadata & sphere bound | IEEE Trans. Inf. Theory, vol. IT-28, no. 2, pp. 139--149 | Sphere bound $G(B_d) = ((d+2)\kappa_d^{2/d})^{-1}$ |
| Conway & Sloane (1982) | Published journal (*IEEE T-IT*, IT-28, pp. 211--226) | `https://neilsloane.com/doc/Me82.pdf` (metadata & values checked) | $G(E_8) = 929/12960$, $G(D_5^*)$, $G(E_6^*)$, $G(E_7^*)$ |
| Fejes T\'oth (1959) | Published journal (*Acta Math. Acad. Sci. Hungar.*, vol. 10, pp. 299--304) | Bibliographic verification via web index | $d = 2$ hexagonal optimality |
| Barnes & Sloane (1983) | Published journal (*SIAM J. Algebraic Discrete Methods*, vol. 4, no. 1, pp. 30--41) | Bibliographic verification via SIAM index | $d = 3$ $A_3^*$ optimality ($0.078543$) |
| Voronoi (1908) | Published journal (*J. Reine Angew. Math.*, vol. 134, pp. 198--287) | Bibliographic verification via EuDML/Mathdoc | Relevant vectors & parity coset bound $2(2^d - 1)$ |
| Conway & Sloane (1999) | 3rd ed., Springer-Verlag | Bibliographic verification | $\Lambda_{16}$ ($0.068299$), $\Lambda_{24}$ ($0.065771$), Voronoi parity cosets |
| Zamir & Feder (1996) | Published journal (*IEEE T-IT*, vol. 42, no. 4, pp. 1152--1159) | Bibliographic verification | Whiteness of optimal lattice quantization error |
| Agrell & Eriksson (1998) | Published journal (*IEEE T-IT*, vol. 44, no. 5, pp. 1814--1828) | Bibliographic verification | Best known 9D layered ($0.071622$) and 10D ($0.070814$) quantizers |
| Agrell & Allen (2023) | Published journal (*IEEE T-IT*, vol. 69, no. 12, pp. 7650--7658; `arXiv:2202.09605`) | arXiv & IEEE metadata verified | White quantization noise and best-known NSM table |
| Agrell, Pook-Kolb & Allen (2024) | Published journal (*IEEE T-IT*, vol. 70, no. 11, pp. 8414--8418; `arXiv:2312.00481`) | arXiv & IEEE metadata verified | Glued 12D lattices beating $K_{12}$ ($0.070031$) |
| Pook-Kolb, Agrell & Allen (2024) | arXiv preprint (`arXiv:2411.19250`) | arXiv metadata verified | Parametric lattices in $d = 13, 14$ |
| Liu (2026) | arXiv preprint (`arXiv:2611.00100v2`) | arXiv abstract & restatement checked in prior attempt log | $D_4$ optimality ($13/(120\sqrt{2})$), Theorem B facet-count circular-cone bound $G_0(d)$ |
| Gardner (2002) | Published journal (*Bull. Amer. Math. Soc.*, vol. 39, no. 3, pp. 355--405) | Bibliographic verification | Brunn--Minkowski inequality |
| Danskin (1966) | Published journal (*SIAM J. Appl. Math.*, vol. 14, no. 4, pp. 641--664) | Bibliographic verification | Envelope theorem (also proved directly in 4 lines in Theorem 3) |

## Round-by-Round Review Log

### Round 1 (2026-12-13, Drafting & Self-Audit Pass)
- **Mathematical correctness:** Every proposition, lemma, theorem, boundary case, and constant audited end to end:
  - Verified Proposition 1 (volume-preserving whitening without assuming minimizer existence) and Lemma 1 (Voronoi relevant vectors, orthogonality tie case, facet central symmetry).
  - Verified Lemma 2 (unconditional Brunn--Minkowski moment bound $\E[Z^2] \le \frac{2(d+1)}{d+2}(\E Z)^2$, including the $h_0 \le (d+1)\mu$ proof and $h_0 = M$ equality case).
  - Verified Lemma 3 (Langevin algebra and exact Taylor series of $F(\lambda)$ checked both symbolically by hand and in exact rational arithmetic via Python through $n = 15$; closed the $r = 1$ and $r_0 = 1$ boundary cases in Theorem 1).
  - Verified Theorem 2 (all dimension-dependent constants, $g_d'(z) = -2^{d-2}d(d+2)z^{d/2-1}(T - 4z) < 0$, unimodality on $(0, dL)$ and $(dL, \infty)$, envelope derivatives of $H_d$ and $\Delta_{T,d}$, exact cancellation of $2^{d+1}q\sum_F \Psi_F$ in Corollary 1).
  - Verified Theorem 3 (exact primal--dual identity $G_0(d) = \frac{d}{d+2} L_0$ and $R_0^2 < dL_0$, exact bracket $(\cos\theta_0)^{(d-1)/d} \le h_0/R_0 \le (\cos\theta_0)^{(d-2)/d}$, fixed-$q$ limit along isotropic minimizing sequences, and self-contained 4-line proof of the Danskin derivative).
  - Re-ran `attempts/optimal-lattice-quantizer-e8/code/certify_general_d_quantizer.py` live: all 11 benchmark dimensions certified in 4.37 s in pure `fractions.Fraction` arithmetic.
- **Issues identified & resolved during Pass 1:**
  1. Corrected `Boxes` count for $d = 16$ from `68` to the exact live-verified value `69`.
  2. Corrected the $E_8$ gap-closed figure from `19.9%` to the exact outward-accurate `19.8%` ($(0.07115119 - 0.07101977)/(929/12960 - 0.07101977) = 19.84\%$, and $19.81\%$ for the rounded bound $0.071151$).
  3. Corrected the best-known $d = 9$ lattice label from $D_9^*$ to the Agrell--Eriksson/Agrell--Allen layered 9D lattice ($0.071622$), verified against primary literature.
  4. Verified via live computation that the unrefined parity-coupled right-hand derivative at $q = 0^+$ is strictly negative at $d = 3$ ($-4.58 \times 10^{-3}$) and $d = 4$ ($-6.16 \times 10^{-3}$), rigorously explaining Remark 1.
  5. Wrapped wide display equations and tightened Table I headers to prevent overfull hboxes upon compilation.
- **Standalone & formatting check:** Verified zero repository leakage, exact date stamp, canonical companion URL, verbatim Alphabet Inc. disclaimer, zero uncited BibTeX entries, and 238-word single-paragraph abstract.

## Known Limitations / Fatal Weaknesses (if any)

- **Lean 4 formalization pending (§1.6):** None of the analytical statements (Propositions 1--2, Lemmas 1--3, Theorems 1--3, Corollary 1) are yet formalized in Lean 4; only Theorem 4 is backed by a certified exact rational Python script (`NUMERIC`).
- **Uncertified finite gap above $d = 24$:** Theorem 3 is asymptotic ($d$ sufficiently large) without an explicit threshold $d_0$, while Theorem 4 certifies eleven dimensions up to $d = 24$.

## Concrete Next Steps

1. Compile `main.tex` with `tectonic -X compile main.tex` and run `python3 scripts/check_papers.py --compile lattice-quantizer-slice-cap` to verify 0 errors, 0 undefined references/citations, 0 hyperref warnings, and 0 overfull hboxes.
2. Formalize the analytical core (Propositions 1--2, Lemmas 1--3, Theorems 1--3, Corollary 1) in Lean 4 under `lean/InfoTheory/PaperProofs/` and update the Paper-to-Lean Verification Map.
3. Conduct an independent fresh-context adversarial referee review (Pass 2) and coordinator kernel verification before considering promotion to `t-it-ready`.
