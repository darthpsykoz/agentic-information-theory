---
paper: switch-mac-golden-ratio-cgp
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: network-info-theory
review_rounds: 1
last_reviewed: 2026-12-12
verdict_summary: "Drafting pass (Round 1): exact evaluation of two Gel'fand-Pinsker inner bounds on the fair binary switch MAC with noncausal common state (common-description: log2 phi; independent: log2(3/2)). The five-parameter slice inequality and its equality case are Lean MATCH, but the information-theoretic reductions that give the headline sum rates are pen-and-paper Remarks, so Correctness cannot yet be 5/5; Novelty and Significance are borderline 3/5 (a sharp evaluation of an inner bound, not a capacity result)."
next_steps: "Blocking: (1) formalize in Lean 4 the reduction R_CGP-sum <= sup of the slice functional (functional representation step, identity (8), averaging, cell identity (6)) and the two attainment computations, then promote Remarks 1-2 to numbered results; or have the referee rule explicitly that the paper's headline may remain a labelled remark. (2) Fresh-context adversarial referee pass (Pass 2) including a novelty search for prior exact evaluations of common-state GP-MAC inner bounds and for prior use of the common-description region R_CGP. (3) Coordinator: lake build + leanchecker on InfoTheory.PaperProofs.MacSwitchCgpGolden, register slug in build.py. Optional: add the unpublished switch-collision converse (sum capacity <= 0.8477) as an appendix remark to sharpen the capacity window."
tags: [multiple-access-channel, channel-state, gelfand-pinsker, noncausal-side-information, inner-bound-evaluation, golden-ratio, switch-channel]
---

# Peer Review & Editorial Ledger: `switch-mac-golden-ratio-cgp`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Drafting pass (Pass 0/1) only. No fresh-context referee has read the paper.
- **Preprint category (proposed): Note Preprint.** The paper gives one focused, sharp evaluation of two standard inner bounds on one canonical channel, plus a proof method (average the two sum-rate constraints, slice, Gibbs-linearize). It does not determine capacity and develops no general theory, so it is a Note by contribution depth.
- **4-Axis self-scores (drafting agent; the referee must rescore):**
  - **Correctness & Rigor:** `4/5` provisional. Every numbered result (Lemmas 1–2, Theorem 1, Corollary 1) is a Lean MATCH (map below). The headline sum-rate statements are Remarks 1–2, proved on paper and labelled "not formally verified in Lean 4". The drafting agent re-derived every step by hand (Round 1 log). The score cannot be 5/5 while the headline is unformalized.
  - **Originality & Technical Novelty:** `3/5`. The searches found no exact evaluation of any Gel'fand–Pinsker MAC inner bound for a discrete common-state MAC in which the state cannot simply be cancelled. The averaging trick, which cancels the description cost, appears to be new in this context. The ingredients are textbook: Gibbs, concavity, and the golden-mean shift entropy.
  - **Significance & Scope:** `3/5`, borderline. On the positive side, the evaluation is exact and holds for all auxiliary cardinalities, both schemes have closed forms, and the separation log2(3/2) < log2 φ quantifies the value of a common state description. The result also sets a concrete benchmark: beating log2 φ requires leaving single-letter common-description binning. On the negative side, the paper treats one toy channel, does not show that CGP is strictly suboptimal (no better scheme is known), and gives no new converse on capacity. The window stays [log2 φ, 1] as far as the paper states.
  - **Clarity, Conciseness & Exposition:** `4/5`. A roadmap precedes the proofs, Section I has a summary table and states the barrier and the new ingredient, and the proofs are short. The paper is 12 single-column pages and does not mirror the Lean helper lemmas.
- **Standalone compliance:** grep-checked. `main.tex` and `references.bib` contain no repository, catalog, Lean module, attempt or agent references. The formal-verification paragraph in Section I states the exact verified scope.
- **Build check:** see the Round 1 log.

## GO / NO-GO assessment (drafting agent, Step 0)

**GO, as a Note, with Significance flagged as borderline.** Reasons:
1. *Exactness without cardinality bounds.* Exact values of multi-auxiliary inner bounds are rare. The usual tools (cardinality bounds plus numerics) give lower bounds on the inner bound only. Here both bounds are evaluated in closed form for all auxiliary alphabets, with explicit optimal schemes.
2. *A clean separation.* The independent-auxiliary bound of El Gamal–Kim, LNIT p. 7-50, gives exactly log2(3/2). The common-description version gives exactly log2 φ. The gap log2(2φ/3) ≈ 0.109 bit is the exact value of a common state description within single-letter binning on this channel.
3. *A reusable method.* Averaging the two sum-rate constraints cancels I(U0;S) against I(U0;Y), up to ½(H(Y) − H(S)). This yields a per-slice ceiling for any common-description scheme on deterministic channels with H(Y) ≤ H(S).

**What would make it NO-GO:** (a) prior literature already evaluates the common-description GP region on a switch or similar channel (not found, see searches); (b) a referee judges "optimum of an inner bound on a toy channel" to be Significance ≤ 2. Objection (b) is the strongest. A referee who scores Significance 2 should archive the paper, or hold it until a non-CGP scheme beating log2 φ, or a converse below 1, is added. The repository has an unpublished converse C_sum ≤ 0.8477, from a switch-sequence collision count. Adding it, with proof, as a labelled remark or a formalized result would move the paper's significance toward a clear 3.

**Correction relative to the source attempts.** The attempts stated the CGP region with the weaker constraint R1+R2 ≤ I(U1U2;Y|U0) − I(U1;S|U0) − I(U2;S|U0), which misses the +I(U1;U2|U0) gain from joint decoding. The paper uses the stronger region, whose constraints are (2)–(5). Its sum constraint is I(U1U2;Y|U0) − I(U1U2;S|U0), and its individual constraints are conditioned on the other auxiliary; this matches El Gamal–Kim LNIT p. 7-50 when U0 is constant. The golden-ratio ceiling still holds, because the Lean slice inequality already drops the −I(V1;V2) term, so the stronger region gains nothing on this channel. The same holds for the independent bound, where the source's log2(3/2) upper bound also drops −I(V1;V2). The drafting agent found, and verified by hand, that log2(3/2) is attained in the stronger region. The witness has α = δ = 2/3 and β = γ = 1, and a Nelder–Mead search (400 random starts) returns 0.5849625007. The source attempts reported only ≈ 0.5549 for the weaker region. So Remark 2 is an exact value, not just a bound.

## Strongest Case for Rejection (Mandatory Adversarial Check)

1. **It evaluates an inner bound, not a capacity.** The operational sum capacity of the switch MAC remains unknown; the paper only says it lies in [log2 φ, 1]. Showing that a particular single-letter scheme peaks at log2 φ is interesting only if that scheme is a serious candidate for capacity, and nothing in the paper argues that it is.
2. **Toy channel.** The 2×2×2→2 switch with a fair state is a single instance. The averaging method gives only an upper bound for other channels, with no guarantee of tightness.
3. **The headline is unformalized.** Under the Lean gate, Remarks 1–2 carry the paper's message, and they are pen-and-paper. The Lean-verified content is a five-variable real inequality.
4. **Elementary tools.** Gibbs, concavity of h, and the golden-mean entropy. An expert may regard the slice inequality as a calculus exercise once the reduction is found.

**Why the objection is not fatal at Note level (drafting view).** (i) Exact, cardinality-free evaluations of multi-auxiliary bounds are rare, and the reduction that makes this possible (averaging the two sum constraints) is the conceptual content. (ii) The two values give a clean, exact separation between independent and common-description binning. To our knowledge this is the first such quantification for a discrete common-state MAC. (iii) Objection 3 is a process issue, curable by formalizing the reduction, which is finite-alphabet entropy algebra. The objection is decisive against a Full Paper. Against a Note it is borderline. The referee should weigh objection 1 seriously.

## Paper-to-Lean Verification Map (Mandatory per §1.6)

Module: `lean/InfoTheory/PaperProofs/MacSwitchCgpGolden.lean`, namespace `InfoTheory.PaperProofs.MacSwitchCgpGolden`. It imports only Mathlib (`BinaryEntropy`, `ExponentialBounds`, `GoldenRatio`), was added in commit `18efd820`, and ends with a `run_cmd` axiom guard over `slice_relax_le_log_goldenRatio`, `slice_relax_le_log_goldenRatio'`, `golden_slice_value`, `pieceA`, `pieceB` and `K_golden`. The guard checks against `[propext, Classical.choice, Quot.sound]`. The helper lemmas `K_le_gibbs`, `K_mul_le` and `K_add_K_le` are not listed in the guard, but they are dependencies of the guarded theorems, so their axioms are covered. The drafting agent did **not** run Lean, per its instructions. It grep-checked the file for `sorry`, `admit` and `axiom` and found none. The source attempt reports `lake build` success and a `leanchecker` exit code of 0. The coordinator must re-run both.

Definitions unfolded: `K x y = negMulLog x + negMulLog y - negMulLog (x+y)`, which is the paper's K with η = `negMulLog` (natural log). `A x y = x * (log (x+y) - log x)`. For x = 0 it is 0, which matches the paper's convention A(0,y) = 0; for x, y > 0 it is x ln((x+y)/x). `binEntropy` is Mathlib's binary entropy in nats, which is the paper's h_e. `goldenRatio = (1+√5)/2`.

| Stated result in `main.tex` | Backing Lean declaration / certified script | Verdict |
|---|---|---|
| Lemma 1 (two-point Gibbs): x,y ≥ 0, x',y' > 0 ⇒ K(x,y) ≤ x ln((x'+y')/x') + y ln((x'+y')/y') | `K_le_gibbs` (RHS written `x*(log(x'+y') - log x') + y*(log(x'+y') - log y')`) | MATCH |
| Lemma 2 (golden-mean bound): u,v ≥ 0, 2u+v = 1 ⇒ K(u,v) ≤ ln φ | `K_golden` | MATCH |
| Lemma 2, equality point u = 1/(1+φ²) (prose after the lemma) | not separately stated; the same value is covered by `golden_slice_value` | prose, not a numbered claim |
| Theorem 1 (cell form) | `slice_relax_le_log_goldenRatio`: same hypotheses (p's ≥ 0 summing to 1; b0,b1,g0,g1 ≥ 0 with b0+b1 = g0+g1 = 1), same expression | MATCH |
| Corollary 1, inequality (σ,α,β,γ,δ ∈ [0,1]) | `slice_relax_le_log_goldenRatio'`: same five parameters and same expression `K((1-σ)(1-α)(1-β), σ(1-δ)(1-γ)) + K((1-σ)αβ, σδγ) + (binEntropy((1-σ)α+σδ) - binEntropy σ)/2` | MATCH |
| Corollary 1, equality at σ = φ²/(1+φ²), α = β = γ = 1, δ = 1/φ | `golden_slice_value`: the same expression with α, β, γ literally `1` and δ = `goldenRatio⁻¹` equals `log goldenRatio` | MATCH |
| Proof steps of Theorem 1: linearization, midpoint concavity, diagonal and off-diagonal corners, A(x,y) − A(y,x) ≤ (x+y)/4, K ≤ (x+y) ln 2, 1/8 + ½ ln 2 < ln φ | `K_mul_le`, `K_add_K_le`, `pieceA`, `pieceB`, `A_sub_A_le`, `K_le_log_two`, `eighth_add_half_log_two_lt` | MATCH (proof internals) |
| Prose after the proofs: off-diagonal corners ≤ 1/8 + ½ ln 2 nats = 0.6804 bit, and the equality-structure consequence | an intermediate step inside `pieceB`, not exported; the equality-structure consequence is not formalized | prose, labelled "not separately formally verified" |
| Identity (6) (cell identity: H(S|V1V2Y) + ½(H(Y) − H(S)) = Ψ/ln 2) and its bit form (7) | none | NONE (unnumbered displayed identity; the paper states that it is proved on paper only) |
| Remark 1 (R_CGP sum = log2 φ, and the golden scheme achieves it) | none | NONE (labelled "not formally verified in Lean 4") |
| Remark 2 (R_IGP sum = log2(3/2)) | none | NONE (labelled "not formally verified in Lean 4") |
| Remark 3 / Appendix A (achievability of R_CGP) | none; standard random coding | NONE (labelled "standard, not formally verified in Lean 4") |

Coverage: 4 of 4 numbered results are MATCH. All operational content is in labelled Remarks.

## Primary-Source Literature Verification Log (Mandatory per §1.3)

| Reference | Version inspected | URL or local file | Items checked |
|---|---|---|---|
| El Gamal–Kim, Lecture Notes on NIT | arXiv:1001.3404v1 (local PDF) | `~/Downloads/1001.3404v1.pdf` | Lecture 7, pp. 7-48–7-50 (page labels read from the slide footers): the AWGN-MAC with common noncausal state has the no-state region [refs 23, 24 there]; the inner bound for the DM-MAC with state at both encoders, R1 < I(U1;Y|U2) − I(U1;S|U2), R1+R2 < I(U1U2;Y) − I(U1U2;S), law p(u1|s)p(u2|s)x1(u1,s)x2(u2,s), "not known if this inner bound is tight". The reference list on pp. 7-59–7-60 was used for GP80, KT74, HE83 and KSS04 metadata. The functional representation lemma statement is on p. 7-26. |
| El Gamal–Kim 2011 book | Not inspected; cited generically (model definitions, functional representation lemma, packing and covering lemmas), with no chapter or theorem numbers | — | Non-blocking. |
| Gel'fand–Pinsker 1980; Costa 1983 | Not inspected (classical); metadata from the EGK reference list | — | Cited only for the single-user capacity results. |
| Kim–Sutivong–Sigurjónsson 2004 (ISIT) | Not inspected; content via the EGK restatement (p. 7-48) | — | Cited only for "same capacity region as without state". |
| Kotagiri–Laneman 2008 | arXiv cs/0607102 abstract page (v1, v2) | https://arxiv.org/abs/cs/0607102 | Model: state known at some encoders, analysis with one informed encoder; the binary noiseless capacity result. Crossref confirms EURASIP JWCN 2008, article 450680. |
| Somekh-Baruch–Shamai–Verdú 2008 | Crossref metadata only | DOI 10.1109/TIT.2008.928977 | Cited only as "state at one encoder". Non-blocking: read the abstract or intro. |
| Cemal–Steinberg 2005; Jafar 2006 | Metadata from the EGK reference list (Lecture 8, p. 8-32) | `~/Downloads/1001.3404v1.pdf` | Cited only as causal and partial-state models. Non-blocking. |
| Lapidoth–Steinberg 2013 (common state) | Journal not accessible. Read instead: the authors' IZS 2010 slides "The MAC with causal and strictly causal side information at the encoders" (Technion author page) and the Crossref metadata (vol. 59, no. 1, pp. 32–50) | https://ysteinbe.net.technion.ac.il/files/2018/07/T_LapidothS10MAC1.pdf | Slides p. 8 onward: block-Markov cooperative transmission of a Wyner–Ziv description of the previous block's state; "Strictly causal SI enlarges the capacity region of the MAC"; "The new region for causal SI is strictly better than the region obtained by the naïve approach". The paper's sentence on [LapidothSteinberg13] is limited to this. Non-blocking: check the journal text. |
| Philosof–Zamir 2009 | arXiv:0803.1120v3 abstract page; Crossref metadata for the T-IT version (55(6), 2442–2454) | https://arxiv.org/abs/0803.1120 | Doubly dirty MAC with each transmitter knowing part of the interference; capacity of the binary version; linear codes approach it; the best known single-letter region is strictly smaller. |
| Heegard–El Gamal 1983 | Crossref metadata (IEEE T-IT 29(5), 731–739, Sep. 1983) | DOI 10.1109/TIT.1983.1056723 | Cited for memory with defects known to the writer. |
| Kuznetsov–Tsybakov 1974 | Metadata from the EGK reference list | — | Same. |
| Lind–Marcus 1995 | Not inspected; standard textbook fact (the golden-mean shift has entropy log φ) | — | No section number is cited. |

**Novelty search (2026-12-12).** Web searches: "multiple access channel common state noncausally known both encoders binary example common auxiliary Gel'fand-Pinsker suboptimal"; "switch multiple access channel state both encoders noncausal state forwarding cooperative sum-rate binary example Lapidoth Steinberg"; "common state multiple-access channel noncausal side information both transmitters capacity region example 2024 OR 2025 OR 2026 arXiv"; and "golden ratio sum rate multiple access channel state Gelfand-Pinsker binary switch". The hits were Kotagiri–Laneman; Zaidi–Piantanida–Shamai (arXiv 1105.5975, 1201.3278; noncausal state at one encoder and strictly causal at the other); Farsani–Marvasti (arXiv 1102.3410; bounds for multiuser channels with noncausal CSIT); Miretti et al. (arXiv 1911.07899; distributed causal CSIT); Li–Simeone–Yener (arXiv 1011.6639; strictly causal, independent states); Wu–Vishwanath–Arapostathis (cs/0606014; MAC with feedback); and recent arXiv 2604.25504 and 2610.41860 (state-cognizant receivers; causal state). None of them evaluates a GP-type inner bound for the switch MAC, and none uses a golden-ratio rate in this model. Farsani–Marvasti 1102.3410 was checked only at the abstract level; the referee should check whether its MAC section contains a common-auxiliary region equivalent to R_CGP, which would affect the "natural extension" attribution but not the evaluation.

## Round-by-Round Review Log

### Round 1 (2026-12-12, drafting agent, Claude Opus 5.5)

- **Mathematical correctness (re-derived by hand).**
  - Achievability of R_CGP (Appendix A): the packing exponents for the three error events were checked. Fourier–Motzkin with R̃0 = I(U0;S) and R̃i = I(Ui;S|U0) gives (2)–(5), using I(U1;S|U0) − I(U1;U2|U0) = I(U1;S|U0,U2) under U1 − (U0,S) − U2.
  - Step 1 (functional representation by independent tables W_i): the joint law and the CGP product form are preserved; the I(·;S) terms are unchanged and the I(·;Y) terms do not decrease.
  - Identity (8), the averaging step, and H(Y) ≤ 1 = H(S): checked. Undefined conditionals in degenerate slices were checked: they enter only through products with zero masses.
  - Cell identity (6): checked against the Lean primed expression, matching the arguments and the order of K's arguments.
  - Golden scheme: P(Y=1|U0=1) = q* + (1−q*)/φ = 1 − q*; the ambiguous masses are (q*, (1−q*)/φ), which equal (1/(2+φ), φ/(2+φ)); d(u0) = 0 and Y is fair, so A3 = A4 = log2 φ; the individual constraints average to ½ log2 φ each.
  - Remark 2: h(t) ≤ 2√(t(1−t)) via g'' = (1/g)(1/ln 2 − 1/(2√g)) with g = t(1−t); the AM–GM chain; max over m of h(m) + m − 1 at m = 2/3, giving log2 3 − 1. Witness (α, β, γ, δ) = (2/3, 1, 1, 2/3) gives exactly log2(3/2). The individual constraints sum to A3 + I(U1;U2|Y), and symmetry gives ½ A3 each.
  - Theorem 1 proof: the convex-combination form Σ β_y γ_y' T_yy' of the linearized bound; the diagonal η-identity; the off-diagonal η-identity, checked by expansion; the A − A ≤ s/4 case analysis; e^{1/4} = 1.2840 < φ²/2 = 1.3090.
- **Constants and rounding.** log2 φ = 0.6942419136… and log2(3/2) = 0.5849625007… are printed truncated with "…", as exact values. 1 − h(q*) = 0.149510… is printed "0.1495…". The off-diagonal bound 0.680337 bit is printed as 0.6804, rounded up because it is an upper bound.
- **Changes relative to the source attempts.** The paper uses the stronger region (see the GO/NO-GO section). Remark 2 is upgraded from a bound to an exact value. The operational upper bound 0.8477 from the unpublished collision converse is **not** used, and the paper states only the elementary bound 1.
- **Standalone check.** No forbidden strings. All 14 bib entries are cited.
- **Issues for the fresh referee.**
  1. Lean gate: the headline (Remarks 1–2) is unformalized. Is the paper acceptable as a Note with the headline as a labelled remark, or must the reduction be formalized first? The drafting agent recommends formalizing it. It is finite-alphabet entropy algebra plus one chain-rule identity.
  2. Significance: see the Strongest Case for Rejection. Consider whether to add the collision converse (sum capacity ≤ 0.8477), with a full proof, as an appendix.
  3. Novelty: check Farsani–Marvasti (arXiv 1102.3410) and the El Gamal–Kim book (Ch. 7 problems) for the common-description region; the paper attributes R_IGP to EGK and calls R_CGP a natural extension, without claiming it as new.
  4. The Discussion sentence "the same argument bounds the common-description sum rate of other deterministic common-state MACs" is a heuristic generalization. It needs either a precise statement or a softer wording.

## Known Limitations / Fatal Weaknesses (if any)

- No statement about the operational sum capacity beyond [log2 φ, 1].
- The operational content (Remarks 1–3, identity (6)) is not Lean-verified.
- Single channel; the M-ary and biased switches are left open.

## Concrete Next Steps

1. Formalize the CGP reduction and both attainment computations in Lean 4 (extend `MacSwitchCgpGolden` or add a support module), then promote Remarks 1–2 to a Theorem and a Proposition.
2. Fresh-context adversarial referee pass (Pass 2), with rescoring.
3. Coordinator: `lake build` and `leanchecker` on the backing module, register the slug in `build.py`, and run `python3 build.py`.
4. Optional: include the switch-collision converse to sharpen the window to [0.6942, 0.8478].
