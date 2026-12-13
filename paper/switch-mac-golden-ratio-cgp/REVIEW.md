---
paper: switch-mac-golden-ratio-cgp
editorial_status: major-update
human_contributors: []
target_venue: "Note Preprint"
category: network-info-theory
review_rounds: 2
last_reviewed: 2026-12-12
verdict_summary: "Pass 2 (fresh-context referee): every proof checked line by line and every value re-derived numerically, with no mathematical error found; the four numbered results are genuine Lean MATCHes. Scores C4/N3/S3/E4. Keep as a Note at major-update: the headline sum-rate evaluations (log2 phi and log2(3/2)) are pen-and-paper Remarks, and significance is borderline because the paper evaluates an inner bound on one toy channel. The novelty search had missed prior art: the switch MAC itself appears as a random-access example in Jafar (arXiv cs/0511001v2, Sec. 6.3). This is now cited."
next_steps: "Blocking: (1) Formalize in Lean 4 the reduction R_CGP-sum <= sup slice (Steps 1-3 of Remark 2, cell identity (6), the bit form (7)), the R_IGP bound (h(t) <= 2 sqrt(t(1-t)) and the AM-GM chain), and both attainment computations (all constraints (2)-(5) at the golden scheme and the 2/3 scheme); then promote Remarks 2-3 to numbered results. (2) Primary sources: check whether the published Jafar T-IT 2006 version contains the random-access switch example (it is currently cited via the extended arXiv version); check El Gamal-Kim 2011 Ch. 7 (text and problems) for a common-description region; confirm the Cemal-Steinberg 2005 model description from its abstract. (3) Coordinator: lake build, leanchecker, and the axiom check on MacSwitchCgpGolden (consider adding K_le_gibbs to the run_cmd guard). Strongly recommended for Significance: add the switch-collision converse C_sum <= 0.8477 with a full proof (Lean or certified numeric). It would show that this deterministic common-state MAC falls strictly short of its informed-decoder capacity, a negative answer to the question raised by Farsani-Marvasti."
tags: [multiple-access-channel, channel-state, gelfand-pinsker, noncausal-side-information, inner-bound-evaluation, golden-ratio, switch-channel]
---

# Peer Review & Editorial Ledger: `switch-mac-golden-ratio-cgp`

## Editorial Verdict

- **Status:** In review/revision (`major-update`). Drafting pass (Pass 0/1) followed by a fresh-context referee pass (Round 2, 2026-12-12; scores C4/N3/S3/E4; see the round log). The self-scores below are the drafting agent's.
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

### Round 2 (2026-12-12, fresh-context adversarial referee, Claude Opus 5.5)

The referee did not draft the paper. It read `paper/MANUSCRIPT_STANDARDS.md`, the AGENTS.md Manuscript Protocol, the review template, `main.tex`, `references.bib`, `README.md`, this ledger, the source attempts in `attempts/mac-noncausal-common-state/`, and `lean/InfoTheory/PaperProofs/MacSwitchCgpGolden.lean`. It read the Lean module but did not run Lean.

**Scores (four-axis rubric).**
- **Correctness & Rigor: 4/5.** The referee found no mathematical error, and every step re-derived (details below). It is not 5/5 for two reasons. The headline evaluations, the cell identity and the achievability argument are pen-and-paper only. Two primary-source checks also remain open (item 2 of next_steps).
- **Originality & Technical Novelty: 3/5.** No prior exact evaluation of a Gel'fand–Pinsker inner bound for this channel, or for any discrete common-state MAC with an uncancellable state, was found. The averaging step, which cancels the description cost I(U0;S) against I(U0;Y), is a small but real idea. The remaining tools are textbook: Gibbs' inequality, concavity, and the golden-mean shift entropy. The channel is not new; see finding F1.
- **Significance & Scope: 3/5, borderline.** The positives:
  - The paper gives the first exact, cardinality-free separation between independent and common-description binning on a common-state DM-MAC (0.585 vs. 0.694).
  - On a deterministic MAC, both single-letter Gel'fand–Pinsker bounds fall strictly short of the informed-decoder sum capacity 1. This bears on the question of Farsani and Marvasti.
  - It gives a precise benchmark that any better scheme must beat.

  The negatives: the paper evaluates inner bounds, not a capacity, and on a single toy channel. Its operational window [log2 φ, 1] is no narrower than what elementary arguments give at the top. A score of 2 would be defensible. The referee scored 3 because the separation is exact and the open question is sharply posed.
- **Clarity, Conciseness & Exposition: 4/5.** The paper is short and has a roadmap; the proofs are clean, and the Lean helper lemmas are not mirrored. Two weaknesses. The two headline results live in "Remark" environments followed by full proofs, which reads oddly; this is a consequence of the Lean gate. The proof of Remark 3 (the independent-auxiliary bound) is dense.

**Disposition: keep as a Note at `major-update`.** Neither Novelty nor Significance is at or below 2, so archive-or-delete is not warranted. The paper must not be promoted until blocker (1), the Lean formalization of the reduction, is cleared or the project explicitly rules that the headline may stay a labelled remark.

#### Strongest Case for Rejection

The paper computes the optimum of a particular single-letter achievable scheme on one 2×2×2→2 toy channel. Nothing shows that the scheme is a serious candidate for capacity, and the capacity window [0.694, 1] is untouched at the top. An associate editor could fairly call this a "narrow special-case computation" (§1.5.2). The Lean-verified core is an elementary five-variable real inequality, while everything information-theoretic is pen-and-paper. The channel itself already appears in the literature (Jafar's random-access example), so the paper's contribution reduces to an exact evaluation of an inner bound on a known toy model.

**Rebuttal (why not fatal at Note level).** Exact evaluations of multi-auxiliary inner bounds over unbounded alphabets are rare. The averaging reduction is what makes them possible here, and it applies to other deterministic common-state MACs. The two values give the exact worth (0.109 bit) of a common state description within single-letter binning. The rebuttal would become decisive if the collision converse were added, because C_sum < 1 would show that this deterministic common-state MAC is strictly worse than its informed-decoder version.

#### Findings

- **F1 (prior art, fixed).** The binary switch MAC appears in S. A. Jafar, "Capacity with causal and noncausal side information: A unified view," arXiv:cs/0511001v2, Sec. 6.3 ("Random Access Channel with Multiple Users"). There the input is X = X1·S + X2·(1−S) and the switch state S is known to both transmitters but not to the receiver. The genie bound gives C0 ≥ C_Σ^noncausal ≥ C_Σ^causal ≥ C0 − H(S)/N. For the paper's model, with N = 1 and C0 = 1, this is the trivial window [0, 1]. The Round 1 novelty search missed this. The draft also mis-described Jafar06 as a "causal" model only. The paper now says what Jafar shows, and the bib entry notes the extended arXiv version and its section. The novelty of the evaluations is unaffected.
- **F2 (positioning, fixed).** Farsani–Marvasti (arXiv:1102.3410v2) was read, p. 2, Sec. II-B, rendered page image. Their Lemma 1 is the independent-auxiliary region, cited there to Philosof–Zamir, for correlated states S1 and S2. Their Theorem 1 is an outer bound whose sum constraint, for a common state, reduces to the cooperative bound H(Y|S) = 1. Their Proposition 1 settles orthogonal deterministic MACs. They state explicitly that region (4) cannot settle the general deterministic MAC. They have **no** common-description region. The paper now cites them and notes that the switch MAC shows both Gel'fand–Pinsker bounds falling short of the informed-decoder sum capacity.
- **F3 (baseline, fixed).** Table I lacked the trivial baseline 1/2: one encoder silent, the other using stuck-at defect coding (Kuznetsov–Tsybakov). It also lacked the informed-decoder sum capacity 1. Both rows and one explanatory sentence were added. The table now shows that the independent-auxiliary bound beats the trivial scheme by 0.085 bit.
- **F4 (citation page, fixed).** In arXiv:1001.3404v1 the DM-MAC inner bound and the "not known if tight" remark are on slide p. 7-50; p. 7-49 is the Gaussian successive dirty-paper argument. PDF page 187 holds two slides with footers 7-49 and 7-50, and the referee checked the slide order. The citation was changed from "pp. 7-49–7-50" to "p. 7-50".
- **F5 (degenerate case, fixed).** In the diagonal-corner proof, Lemma 1 needs x', y' > 0. A parenthetical now handles a = 0 or b+e = 0; the Lean lemma `K_add_K_le` covers this case.
- **F6 (model description, fixed).** Cemal–Steinberg 2005 is now described as "partial state information at the encoders" instead of "causal". Its abstract should still be confirmed (next_steps (2)).
- **F7 (not a defect).** The Discussion's generalization to other deterministic MACs is correct if "would-be inputs" means the strategies s ↦ f_i(u0,u_i,s). The prose is acceptable as an unnumbered discussion remark.
- **F8 (CGP region).** R_CGP is **not** a published region the paper attacks. The paper defines it and proves its achievability in Appendix A, so source-form faithfulness concerns only R_IGP. R_IGP matches EGK p. 7-50, with randomized encoders as a harmless enlargement, and it also matches Farsani–Marvasti Lemma 1 with S1 = S2. The referee re-derived the Appendix A packing exponents and the Fourier–Motzkin elimination: (2)–(5) follow from I(U1;S|U0) − I(U1;U2|U0) = I(U1;S|U0,U2) and I(U1U2;S|U0) = I(U1;S|U0) + I(U2;S|U0) − I(U1;U2|U0), both under U1 − (U0,S) − U2. Somekh-Baruch–Shamai–Verdú, which has the state at one encoder and a common message, contains no common-state common-description region. The El Gamal–Kim 2011 book, Ch. 7, could not be accessed; only a front-matter preview was available locally, so whether it has such a region or exercise is non-blocking but open.

#### Line-by-line audit (all verified)

- Step 1 (independent randomization tables): the CGP product form is kept, because (U_i,W_i) − (U0,S) − (U_j,W_j) still holds. The I(·;S) terms are unchanged and the I(·;Y) terms do not decrease.
- Identity (8): H(S|U1U2u0) − H(Y|U1U2u0) = H(S|U1U2Y,u0), since Y is a function of (U1,U2,S) given u0. Step 3 averaging: A4 = A3 + H(Y) − H(S) − Σ P(u0) d(u0). The final expression is correct.
- The golden scheme: q* = 1/(1+φ²), σ = 1 − q*, ambiguous masses (1/(2+φ), φ/(2+φ)), P(Y=1|U0=0) = q*, Y fair, d(u0) = 0. The U0 = 0 slice was checked explicitly; it is the mirror image.
- Remark 3 (the independent-auxiliary bound): the referee re-derived g'' = (1/w)(1/ln 2 − 1/(2√w)) with w = t(1−t), the sign pattern, the AM–GM chain, and the maximizer m = 2/3 of h(m) + m − 1. The witness checks out: the sum of the individual constraints equals A3 + I(U1;U2|Y).
- Theorem 1:
  - Linearization: Σ β_y γ_y' T_yy'.
  - Relabeling symmetry of D.
  - The diagonal η-identity ½[K(a,b) + K(a,e)].
  - The off-diagonal identity, and both cases of A(x,y) − A(y,x) ≤ s/4.
  - 1/8 + ½ ln 2 = 0.471574 < ln φ = 0.481212, and e^{1/4} = 1.28403 < 1.29 < φ²/2 = 1.30902.
- Corollary 1: (1−σ) + σ/φ = σ is equivalent to σ = (φ+1)/(φ+2). Also φ²/(1+φ²) = (5+√5)/10; this second equality is not in Lean but is trivial algebra, checked numerically.
- Lemma 2's proof and the golden-mean shift interpretation (blocks "0" and "10", 2u + v = 1) are correct.
- Rounding: 0.6804 bit for the off-diagonal bound (exact value 0.680337) is rounded up, which is correct for an upper bound. log2 φ and log2(3/2) are printed truncated with "…" as exact values. 1 − h(q*) = 0.149510 is printed as 0.1495…

#### Independent numerics (referee's own code, `/private/tmp/claude-501/s/479984721714/scratchpad/ref/check.py`, `stress.py`)

The code builds full joint laws of (S,U0,U1,U2,X1,X2,Y) and evaluates (2)–(5) directly from entropies.
- Golden scheme: r1 = r2 = 0.3471209568 = ½ log2 φ, A3 = A4 = 0.6942419136 = log2 φ, I(U0;S) = 0.1495103749 = 1 − h(q*), P(S=1) = ½.
- Independent-auxiliary witness (α = δ = 2/3, β = γ = 1): A3 = A4 = 0.5849625007 = log2(3/2), r1 = r2 = 0.4591 ≥ ½A3.
- Cell identity (6) against a brute-force H(S|V1V2Y) on 20,000 random slices: maximum error 8e-16.
- Ψ maximized by Nelder–Mead with 300 starts: 0.4812118250596 = ln φ (to 1e-15). Ψ at the golden point equals ln φ.
- min over t of 2√(t(1−t)) − h(t) is 0, attained at t = ½.
- Stress test, 4,000 random CGP laws with |U0|, |U1|, |U2| ≤ 3 and randomized encoders: max ½(A3+A4) = 0.452 ≤ log2 φ. This is consistent with the bound, which random sampling does not saturate.

#### Paper-to-Lean ledger (re-verified by unfolding the definitions)

- `K x y = negMulLog x + negMulLog y − negMulLog (x+y)` is the paper's K with η = negMulLog.
- `A x y = x·(log(x+y) − log x)` gives A(0,y) = 0, as the paper states.
- `binEntropy` is Mathlib's binary entropy in nats, which is h_e.
- `goldenRatio = (1+√5)/2`.

| Paper result | Lean declaration | Hypotheses and constants compared | Verdict |
|---|---|---|---|
| Lemma 1 | `K_le_gibbs` | x,y ≥ 0; x',y' > 0; RHS x(log(x'+y') − log x') + y(log(x'+y') − log y') | MATCH |
| Lemma 2 | `K_golden` | u,v ≥ 0, 2u+v = 1, bound log goldenRatio | MATCH |
| Theorem 1 | `slice_relax_le_log_goldenRatio` | p0,p1,q0,q1 ≥ 0 summing to 1; b,g nonnegative with sums 1; identical expression, with h_e(q0+q1) as `binEntropy (q0+q1)` | MATCH |
| Corollary 1 (inequality) | `slice_relax_le_log_goldenRatio'` | σ,α,β,γ,δ ∈ Icc 0 1; identical Ψ, with K's arguments in the same order | MATCH |
| Corollary 1 (equality) | `golden_slice_value` | σ = φ²/(1+φ²), α = β = γ = 1 (literal), δ = φ⁻¹; the value equals log φ | MATCH (the closed form (5+√5)/10 is not in Lean; trivial) |

The run_cmd guard covers the theorems and lemmas that use `K_le_gibbs`. Lemma 1 itself is not named in the guard, so the coordinator should confirm its axioms or add it to the guard (non-blocking).

#### Compliance

- Leakage grep: clean. The only "agent" mentions are the required `\thanks` and Acknowledgment disclosures.
- No amsthm and no `\tableofcontents`.
- Abstract: 238 words, with no citations or displayed equations.
- Bibliography: 0 uncited entries out of 15, and 0 missing.
- `python3 scripts/check_papers.py --compile switch-mac-golden-ratio-cgp`: 0 errors and 0 warnings for this slug. A tectonic log check found 0 overfull boxes and 0 undefined references. An unrelated FAIL concerns another paper's in-progress directory.

#### Fixes applied in Round 2

- `main.tex`, Prior work:
  - EGK page corrected to p. 7-50.
  - Farsani–Marvasti added (deterministic-MAC question).
  - Jafar's switch example described correctly.
  - Cemal–Steinberg re-described.
  - Jafar removed from the "causal" list.
- `main.tex`, Contributions: Table I gains two rows (informed-decoder sum capacity 1; one-encoder defect-coding baseline 1/2), and a paragraph after the table explains both.
- `main.tex`, Section IV: degenerate-case parenthetical in the diagonal corner.
- `references.bib`:
  - New `FarsaniMarvasti11` entry (arXiv:1102.3410v2, read by the referee).
  - Note on `Jafar06` pointing to the extended arXiv version, Sec. 6.3, which the referee read.

#### Primary-source log additions (Round 2)

| Reference | Version inspected | Items checked |
|---|---|---|
| Jafar 2006 | arXiv:cs/0511001v2 (22 Jun 2006), full PDF | Sec. 5.1 (single-user random access and the stuck-at defect link) and Sec. 6.3 (two-user switch, genie window C0 − H(S)/N). The published T-IT version was **not** inspected. |
| Farsani–Marvasti | arXiv:1102.3410v2 (17 May 2011), full PDF | Sec. II-B: Lemma 1 (from [16] = Philosof–Zamir), Theorem 1 (outer bound), Proposition 1 (orthogonal deterministic MAC), and the open question about deterministic MACs. |
| El Gamal–Kim notes | arXiv:1001.3404v1, local | Slide order on PDF page 187: 7-49 (AWGN achievability) and 7-50 (DM-MAC inner bound and the "not known if tight" remark). |
| El Gamal–Kim 2011 book | Local preview PDF (front matter, Ch. 1–2 only) | The Ch. 7 table of contents (7.6 noncausal state, 7.8 coded state information). The Ch. 7 text was **not** accessible. |
