---
paper: lattice-quantizer-slice-cap
editorial_status: major-update
human_contributors: []
target_venue: "Full-Paper Preprint"
category: source-coding
review_rounds: 2
last_reviewed: 2026-12-13
verdict_summary: "Self-contained general-dimension analytical advance with exact rational certification across eleven benchmark dimensions; Pass-2 adversarial audit closed outward-rounding, bootstrap-cap, monotonicity, and Section V-A proof gaps; held at major-update pending formal Lean 4 verification (§1.6) and tectonic PDF build check."
next_steps: "Run tectonic compilation and check_papers.py --compile lattice-quantizer-slice-cap, then complete Lean 4 formalization of Sections II--V under PaperProofs and coordinator kernel verification before promoting to t-it-ready."
tags: [lattice-quantization, normalized-second-moment, voronoi-cell, brunn-minkowski, e8-lattice, leech-lattice, exact-rational-certificates]
---

# Peer Review & Editorial Ledger: `lattice-quantizer-slice-cap`

## Editorial Verdict

- **Status:** `In review/revision` (`major-update` — Pass-2 fresh-context adversarial audit complete with all mathematical, outward-rounding, and bibliographic defects resolved; Lean 4 formalization phase deferred per §1.6 and final `tectonic` compilation pending coordinator execution)
- **Preprint category:** `Full-Paper Preprint` — develops a general-dimension ($d \ge 2$) analytical framework combining three cohesive, reusable advances: (i) a dimension-free, computer-free Brunn--Minkowski slice-concavity moment theorem via truncated-exponential comparison and an exact positive Taylor identity (Theorem 1); (ii) an exact doubled-cell truncated spherical-cap facet envelope preserving unimodality in all dimensions $d \ge 2$ (Theorem 2); (iii) a self-contained asymptotic proof of universal strict improvement over Liu's circular-cone facet-count bound $G_0(d)$ for all sufficiently large $d$ (Theorem 3); and (iv) zero-dependency exact rational certification across eleven benchmark dimensions from $d = 3$ to $d = 24$, including $G_8^{\mathrm{lat}} > 0.071151$ ($19.8\%$ of the remaining gap to $E_8$) and $G_{24}^{\mathrm{lat}} > 0.065012$ (breaking the $0.065$ barrier in the Leech dimension).
- **4-Axis *IEEE T-IT* Referee Scores (`1–5`, Round 2 Fresh-Context Adversarial Audit):**
  - **Correctness & Rigor:** `4/5` (all analytical proofs and exact rational enclosures verified line by line and via independent symbolic/numerical recomputation after closing Pass-2 findings on Table I outward rounding and $D_{\mathrm{hi}}/d$ cap, third-branch monotonicity of $K_d$, and three Section V-A justification gaps; held from `5/5` strictly due to the §1.6 Lean 4 formalization gate being deferred)
  - **Originality & Technical Novelty:** `4/5` (solidly above the Full-Paper bar: builds on Voronoi's parity-coset bound and circular-cone averaging, while contributing three genuinely novel, reusable analytical ingredients—dimension-free analytic proof of $\Phi_d'(r) < 0$ via truncated-exponential dominance and Langevin/Taylor positivity, closed-form doubled-cell spherical-cap envelope preserving radial unimodality in all $d \ge 2$, and the $30^\circ$ asymptotic cone envelope proof)
  - **Significance & Scope:** `4/5` (establishes the strongest known universal lower bounds on $G_d^{\mathrm{lat}}$ for every open dimension $d \ge 5$ tested and all sufficiently large $d$, closing $19.8\%$ of the remaining gap to $E_8$ and breaking $0.065$ in $d = 24$, while Theorem 1 is an independent convex-geometric moment inequality for centrally symmetric convex bodies in slabs)
  - **Clarity, Conciseness & Exposition:** `4/5` (clear roadmap, self-contained proofs with routine rational enclosures cleanly relegated to the Appendix, transparent reporting of bootstrap LHS vs.\ certified targets, zero repository leakage; pending final compiled `tectonic` layout/hbox check)
- **Standalone compliance:** Zero codebase/catalog leakage verified via `python3 scripts/check_papers.py --strict-bib` (0 errors, 0 uncited `.bib` entries) and `python3 scripts/stamp_paper_dates.py --check`
- **Build check:** `python3 scripts/stamp_paper_dates.py --check`, `python3 scripts/check_papers.py --strict-bib`, and `python3 attempts/optimal-lattice-quantizer-e8/code/certify_general_d_quantizer.py` all passed (PDF compilation via `tectonic` pending coordinator execution)

## Strongest Case for Rejection (Mandatory Adversarial Check)

As a strict *IEEE Transactions on Information Theory* Associate Editor, the strongest objections against accepting this manuscript as a Full Paper are:
1. **The conjectured optimal lattices ($D_5^*, E_6^*, E_7^*, E_8, \Lambda_{24}$) remain unresolved and the framework is structurally bounded away from them:** In $d = 8$, the certified bound rises from Liu's $G_0(8) \approx 0.071020$ to $0.071151$, closing $19.8\%$ of the gap to $G(E_8) \approx 0.071682$ while leaving $80.2\%$ open; in $d = 24$, it rises from $0.064960$ to $0.065012$ versus $G(\Lambda_{24}) \approx 0.065771$ ($6.4\%$ of the gap). A skeptical referee could argue that circular-cone facet averaging plus two-candidate parity coupling cannot reach $E_8$ or $\Lambda_{24}$ even in principle, risking dismissal as a refined dual optimization rather than a structural breakthrough.
2. **Theorem 3 is qualitative rather than quantitative (and leaves an uncertified finite gap above $d = 24$):** Theorem 3 proves $G_d^{\mathrm{lat}} > G_0(d)$ for all sufficiently large $d$ via a positive right-hand derivative at $q = 0^+$, without giving either an effective dimension threshold $d_0$ (to bridge $d > 24$) or an explicit asymptotic lower bound on the magnitude of $G_d^{\mathrm{lat}} - G_0(d)$ as $d \to \infty$ (beyond showing strict positivity).
3. **Comparison against an unrefereed 2026 preprint:** The primary benchmark $G_0(d)$ is drawn from Liu (`arXiv:2611.00100`, Nov.\ 2026), which is an unrefereed preprint.
4. **Deferred Lean 4 formalization (§1.6):** None of the analytical theorems are yet kernel-verified in Lean 4, and the companion script's Pass-2 $D_{\mathrm{hi},2} = d(g_{\mathrm{tgt}} + 10^{-7})$ caps the strictly certified lower bound at $g_{\mathrm{tgt}} + 10^{-7}$ (not the full 8-digit bootstrap LHS) for $d \in \{4, 5, 7, 8, 9\}$.

**Why objections 1--3 are overcome (and why objection 4 holds the status at `major-update`):**
- Objection 1 is overcome by the generality and reusable analytical depth of the new tools: Theorem 1 proves a sharp, dimension-free, computer-free Brunn--Minkowski slab moment inequality valid for arbitrary centrally symmetric convex bodies in $\R^d$ ($d \ge 2$); Theorem 2 derives the exact doubled-cell truncated spherical-cap envelope in closed form while preserving radial unimodality for every $d \ge 2$; and Remark 1 proves via weak duality that both ingredients are strictly necessary to obtain *any* gain at all in dimensions $3$ and $4$.
- Objection 2 is addressed honestly in Section VII as a well-posed open problem; Theorem 3 still proves the non-trivial structural fact that parity-coset coupling strictly breaks the circular-cone barrier asymptotically in all large dimensions rather than being a low-dimensional phenomenon.
- Objection 3 is completely neutralized after Pass 2: Section V-A now includes a self-contained 2-line proof of $G_d^{\mathrm{lat}} \ge G_0(d)$ directly from Theorem 2 ($q = 0$), and Theorem 4 re-certifies $G_0(d)$ from scratch in exact rational arithmetic—so every theorem in the paper is unconditional with zero logical dependence on Liu's preprint.
- Objection 4 is addressed on the numerical side by transparently separating `Bootstrap LHS` from `Certified` in Table I (so every six-digit claim in Theorem 4 is 100% rigorously proved with strict downward rounding), while the deferred §1.6 Lean 4 formalization gate remains genuinely blocking for `t-it-ready`, properly keeping `editorial_status: major-update`.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict (`MATCH` / `NUMERIC` / `CITED` / `WEAKER` / `NONE`) |
|---|---|---|
| Proposition 1 (Isotropic Minimizing Sequences) | Pending (Lean phase deferred) | `NONE` |
| Lemma 1 (Voronoi Parity-Coset Uniqueness) | Pending (Lean phase deferred; classical Voronoi 1908) | `NONE` |
| Proposition 2 (Exact Doubled-Cell Parity-Class Inequality) | `InfoTheory.PaperProofs.LatticeQuantizerSliceCap.parity_two_candidate`, `parity_zero_infDist`, `parity_two_candidate_expected` | `WEAKER` (the actual doubled subgroup distance gives the two-candidate and origin-cell comparisons, and the nonzero-coset Jensen step is exact. The translations as fundamental domains, scaling Jacobian, and summed facet-pyramid identity remain open.) |
| Lemma 2 (Unconditional Symmetric-Body Moment Bound) | Pending (Lean phase deferred) | `NONE` |
| Lemma 3 (Strict Monotonicity & Dimension-Free Decrease of $\Phi_d$) | Pending (Lean phase deferred) | `NONE` |
| Theorem 1 (Height-Dependent Slice-Concavity Bound) | `InfoTheory.PaperProofs.LatticeQuantizerSliceCap.slice_secondMoment_of_two_crossings` | `WEAKER` (the exact second-moment bound follows from equal mass, equal first moment and the two-crossing condition. The geometric slice reduction, crossings for Brunn–Minkowski densities, and moment normalization comparison remain open.) |
| Theorem 2 (Doubled-Cell Spherical-Cap Facet Envelope) | `InfoTheory.PaperProofs.LatticeQuantizerSliceCap.radialQuadratic_integral`, `capShellDeficit_exact`, `capShell_two_roots` | `WEAKER` (the radial integral, cutoff coefficient and full two-root sign pattern are checked. The facet averaging, differentiation of the cone functionals, and closed-form evaluation of their extremal envelope remain open.) |
| Theorem 2, radial integral and shell sign pattern | `InfoTheory.PaperProofs.LatticeQuantizerSliceCap.radialQuadratic_integral`, `capShellDeficit_exact`, `capShell_two_roots` | `MATCH` (the squared radius is written as $z=x^2$ and $T=(2R)^2$. The two roots and signs on all three intervals, including the cutoff regime, hold under the printed parameter ordering.) |
| Corollary 1 (Coupled Slice-and-Cap Bootstrap Criterion) | Pending (Lean phase deferred) | `NONE` |
| Theorem 3 (Asymptotic Universal Strict Improvement) | Pending (Lean phase deferred) | `NONE` |
| Theorem 4 (Certified Bounds for $d \in \{3,4,5,6,7,8,9,10,12,16,24\}$) | `attempts/optimal-lattice-quantizer-e8/code/certify_general_d_quantizer.py` | `NUMERIC` |

### Lean verification update (2026-12-14)

`InfoTheory.PaperProofs.LatticeQuantizerSliceCap` and its three support modules pass the scoped build, kernel replay, and standard-axiom guard. The new results use no cited-theorem hypotheses. The verified replacements for the three partial rows are the analytic two-crossing moment inequality, the per-coset distance and expectation bounds, and the scalar shell integral and sign assertions. The existing finite-dimensional certificate entry is unchanged.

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
| Pook-Kolb, Agrell & Allen (2023) | Published journal (*IEEE J. Sel. Areas Inf. Theory*, vol. 4, pp. 16--23, May 2023) | arXiv & IEEE metadata verified | Exact NSM of Barnes--Wall lattice $G(\Lambda_{16}) \approx 0.0682976$ |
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

## Round 2 — Fresh-Context Adversarial Referee (2026-12-13)

An independent fresh-context adversarial audit inspected every proof step in `main.tex`, all 14+1 bibliography entries in `references.bib`, `README.md`, and `attempts/optimal-lattice-quantizer-e8/code/certify_general_d_quantizer.py`, accompanied by independent symbolic/50-digit decimal and exact-rational Python recomputation.

### Bugs Caught and Fixed in Pass 2
1. **Outward-rounding violations and Pass-2 $D_{\mathrm{hi}}/d$ bootstrap cap in Table I and Section VI (major numerical/rigor fix):**
   - `certify_general_d_quantizer.py` printed 8-decimal figures via round-to-nearest (`:.8f`), causing 9 of 11 entries in `Liu G_0(d)` and 5 of 11 entries in `Slice+Cap` ($d \in \{3, 4, 7, 10, 16\}$) to round *up* despite Section VI claiming strict downward rounding.
   - More subtly, for $d \in \{4, 5, 7, 8, 9\}$ (where Pass 2 used $D_{\mathrm{hi},2} = d(g_{\mathrm{tgt}} + 10^{-7})$), the exact rational LHS of (28) exceeded $D_{\mathrm{hi},2}/d$: Corollary 1 unconditionally certifies $G_d^{\mathrm{lat}} \ge \min(\mathrm{LHS}, D_{\mathrm{hi}}/d) > g_{\mathrm{tgt}}$ (so all eleven 6-digit targets in Theorem 4 were 100% valid, whereas presenting the 8-digit LHS as a certified lower bound was over-claimed for those five dimensions).
   - **Fix:** Recomputed exact 8-decimal floors for `Cert. G_0(d)` and `Bootstrap LHS` (explicitly renamed and explained in Section VI), and exact 7-decimal downward-rounded `Gain vs. G_0` computed from the certified 6-digit targets minus exact primal $G_0(d)$.
2. **Third-branch monotonicity mismatch in Corollary 1 ($K_d(h; g_{\mathrm{lo}})$) vs.\ Appendix:**
   - Setting $K_d(h; g_{\mathrm{lo}}) = h/2$ for $h^2/3 \le g_{\mathrm{lo}}$ made $K_d$ *increasing* on $(0, \sqrt{3g_{\mathrm{lo}}}]$, contradicting the uniform lower bound $K_d(h; g_{\mathrm{lo}}) \ge K_0 = \underline{K}(h_a^+)$ on $(0, h_a^+]$ in Appendix §C.
   - **Fix:** Redefined the third branch of $K_d(h; g_{\mathrm{lo}})$ to $\sqrt{3g_{\mathrm{lo}}}/2$ (with the 2-line proof that $\E[Z^2] \le h_0^2/3 \le h^2/3$ makes the branch vacuous whenever $\E[Z^2] > g_{\mathrm{lo}}$), making $h \mapsto K_d(h; g_{\mathrm{lo}})$ continuous and nonincreasing on all of $(0, \infty)$ while remaining fully consistent with `find_K(h_top)` in the verifier.
3. **Three unproved/handwaved steps closed in Section V-A (making Theorem 3 100% self-contained):**
   - Added a complete 3-line proof that $\theta_0 < \pi/4$ (hence $r_0 < 1 < \sqrt{d+1}$, justifying $(d+2)L_0 > b_0^2$) for every $d \ge 2$.
   - Added a self-contained 2-line proof of Liu's $G_d^{\mathrm{lat}} \ge G_0(d)$ directly from Theorem 2 ($q = 0$) and~\eqref{eq:zero-gap}, eliminating any logical dependence on Liu's preprint in Theorem 3.
   - Replaced the informal "circular cones do not form a ball" remark with a rigorous single-cone vs.\ equal-volume spherical-sector comparison proving $G_0(d) > G(B_d)$ for all $d \ge 2$.
4. **Proof and notation polish across Sections II--V:**
   - Lemma 1(3): added explicit proof of $v/2 \in \mathrm{relint}(F)$ via central symmetry of $\mathrm{relint}(F)$ to justify polar parameterization in Section IV.
   - Section III-A: corrected change-of-variable note from $s = ct$ to $u = 1 - ct$ for~\eqref{eq:Ik-closed}.
   - Theorem 1: tightened the non-strict concavity crossing proof via the open superlevel interval $P = \{t \in (0, h_0) : \delta(t) > 0\} = (t_1, t_2)$, ruling out any hidden assumption of isolated zeros.
   - Theorem 2 & Theorem 3 Step 2: extended~\eqref{eq:Hd-def}--\eqref{eq:Delta-def} continuously to $h = 0$ and wrote $\int_{\min(h, R_0)}^{R_0}$ in $\tilde{\Delta}_d(h)$.
5. **Ablation, rounding, and literature accuracy fixes:**
   - Remark 1: verified exact global maximum of the unrefined parity derivative over all $T > D_0$ equals $2d(G(B_d) - G_0(d)) < 0$ at $T = R_0^2$, fixing $-4.58 \times 10^{-3} \to -4.57 \times 10^{-3}$ in $d = 3$ and upgrading the remark via weak duality to prove *zero* unrefined improvement for any $(L, b, R, q \ge 0)$ in $d = 3, 4$; aligned $d = 3, 4, 8$ gain figures ($+1.27 \times 10^{-5}$, $+7.49 \times 10^{-5}$, $+1.31 \times 10^{-4}$, $38.6\%$) with the certified bounds.
   - Section VII: corrected $G(\Lambda_{24}) - 0.065012$ gap from $7.58 \times 10^{-4}$ to $7.59 \times 10^{-4}$.
   - Table I & `references.bib`: updated $G(\Lambda_{16})$ from Conway--Sloane's 1999 Monte Carlo $0.068299$ to the exact analytical value $0.068298$ ($0.0682976\dots$) of Pook-Kolb, Agrell, and Allen (*IEEE J. Sel. Areas Inf. Theory*, 2023), adding `PookKolbAgrellAllen2023`.

### Independent Checks Run in Pass 2
- Verified Lemma 3 derivative formula~\eqref{eq:Phi-deriv}, Langevin identities~\eqref{eq:a1-a2-langevin}--\eqref{eq:F-hyp} to 50 decimal digits, and exact rational Taylor series~\eqref{eq:F-taylor} through degree 40.
- Verified all Section IV conical integrals ($v_r, j_r, \omega_r, \psi_r, g_d, g_d', H_d, \Delta_{T,d}$) numerically across $d \in \{2, 3, 4, 5, 8, 12\}$.
- Verified Theorem 3 asymptotic $30^\circ$ geometry, fixed-$q$ isotropic minimizing-sequence contradiction, and primal $G_0(d)$ values across all 11 benchmark dimensions (plus $d = 2$ recovering $G(A_2)$).
- Re-ran `attempts/optimal-lattice-quantizer-e8/code/certify_general_d_quantizer.py` live (passed all 11 dimensions in 4.57 s), verified all 77 Table II parameters match identically, and independently checked $\overline{H}_d \ge H_d$ and $\underline{\Delta}_{T,d} \le \Delta_{T,d}$ across all 11 dimensions.
- Ran `python3 scripts/check_papers.py --strict-bib` (0 errors, 0 uncited `.bib` entries) and `python3 scripts/stamp_paper_dates.py --check` (passed).

## Known Limitations / Fatal Weaknesses (if any)

- **Lean 4 formalization pending (§1.6):** None of the analytical statements (Propositions 1--2, Lemmas 1--3, Theorems 1--3, Corollary 1) are yet formalized in Lean 4; only Theorem 4 is backed by a certified exact rational Python script (`NUMERIC`).
- **Uncertified finite gap above $d = 24$:** Theorem 3 is asymptotic ($d$ sufficiently large) without an explicit threshold $d_0$ or explicit asymptotic rate for $G_d^{\mathrm{lat}} - G_0(d)$, while Theorem 4 certifies eleven dimensions up to $d = 24$.
- **Optional companion-script tightening:** Raising $D_{\mathrm{hi},2}$ from $d(g_{\mathrm{tgt}} + 10^{-7})$ to $d(g_{\mathrm{tgt}} + 10^{-6})$ in `certify_general_d_quantizer.py` would directly certify the full 8-digit floor across all eleven dimensions (not only the 6-digit targets currently proved in Theorem 4).

## Concrete Next Steps

1. Compile `main.tex` with `tectonic -X compile main.tex` and run `python3 scripts/check_papers.py --compile lattice-quantizer-slice-cap` to verify 0 errors, 0 undefined references/citations, 0 hyperref warnings, and 0 overfull hboxes.
2. Formalize the analytical core (Propositions 1--2, Lemmas 1--3, Theorems 1--3, Corollary 1) in Lean 4 under `lean/InfoTheory/PaperProofs/` and update the Paper-to-Lean Verification Map.
3. Re-run coordinator kernel verification (`lake build`, `leanchecker`, standard-axiom check) before promoting to `t-it-ready`.
