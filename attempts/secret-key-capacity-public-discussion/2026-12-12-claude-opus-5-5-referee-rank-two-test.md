---
problem: secret-key-capacity-public-discussion
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: survey
status: unverified
---

## Summary

This is a fresh-context adversarial referee report on
[`2026-12-12-codex-parallel-r1-c.md`](2026-12-12-codex-parallel-r1-c.md). That attempt gives an exact
single-letter test for zero two-way key rate when Eve's channel has rank at most two, plus a three-bit
source with zero rate and positive intrinsic information. **Verdict: all four of its claims survive.** I
re-derived every step of both directions by hand. I also checked them numerically on the three-bit
example, the Pauwels–Gisin–Renner (PGR) source, the PGR erasure family, and 1600 random binary-Eve
sources. The numerics found no counterexample (code below). The result does not depend on PGR. It uses
only published Gohari–Günlü–Kramer (GGK) tools, and it re-proves the zero-rate half of PGR Theorem 1 as a
special case. I found no prior statement of the rank-two criterion, the non-activation corollary, or a
bound-information example with binary Eve. Only the intrinsic-information half of the three-bit example
is Lean-checked. The operational claims (Claims 1–3 and `S = 0` in Claim 4) are not.

## Approach

1. I read AGENTS.md, the problem file and the frozen statement, and every attempt in this directory and in
   `attempts/intrinsic-vs-secret-key-gap/`.
2. I re-derived Claims 1–4 of the codex attempt line by line against the GGK author text (arXiv:1709.05174v7,
   the version of IEEE T-IT 66(10), 2020). I checked Definition 5, Theorem 3, Theorem 4 / eq. (43),
   Corollary 1, Theorem 5, Theorem 6 and Proposition 1, extracting the text with `pdftotext`.
3. I wrote independent code (`code/rank_two_referee.py`). It implements the test for an arbitrary
   rank-≤2 source and checks both directions constructively.
4. I ran a literature search (below).

## Claims

1. **[proved]** (verification of codex Claim 1) If `S(X;Y‖Z)=0`, then (1) `4E[fg] ≤ E[(E[f+g|Z])²]` holds
   under every product tilt `l(x)r(y)P`. The argument applies GGK Corollary 1 (= eq. (43) with n = 1) to
   the locally randomized signs `(A,B,Z)`. A direct computation gives
   `Σ_z √(P(++z)P(−−z)) = ¼E√((1+ε²h_Z)²−ε²d_Z²)` and `√(P(+−)P(−+)) = ¼(1−ε²E[fg])`, which is exactly the
   displayed inequality. The tilts are exactly GGK's relation `q ≼ p` (Definition 5, `q = a(x)b(y)p`), so
   Theorem 3 applies. The ε² expansion is uniform on finite alphabets. Correct.
2. **[proved]** (verification of codex Claim 2) Under rank ≤ 2, both directions of the test hold.
   - **Necessity:** (1) for all tilts implies (2) and (3). I checked every step:
     - the affine posterior line `P+t_zD`;
     - the scaling argument that forces `C = κab^T` with `0 < κ ≤ σ²`;
     - the tilt formulas `t'_z = t_z/(1+vt_z)` and `μ'_z = μ_z(1+vt_z)`, and that the variance of `t'` is `F(v)`;
     - the row- and column-space inclusions that force `D = aq^T + pb^T + λab^T`;
     - the 2×2-minor identity `B(UHV^T) = det H·B(UV^T)`, with determinants `κ` and `−Δ(v)`;
     - continuity, which shows that every score in the open hull is reached.
   - **Sufficiency:** (2) and (3) imply zero rate.
     - At the roots `α, β` of `t² − λt − κ`, the matrix `P+tD = (p+ta)(q+tb)^T` is a product law and is
       nonnegative.
     - Both channels are affine in the scalar score `u_xy`, so less-noisy reduces to concavity of
       `H_W(v)−H_V(v)`.
     - The second derivative of that difference is `−(F − κ/Δ)/ln 2`. I checked the two-point identity
       `Σ_j π_j j²/(1+jv) = −αβ/((1+αv)(1+βv))`.
     - GGK Proposition 1 (verified in the source: "If the channel p_{Z|XY} is less noisy than the channel
       p_{J|XY}, then S(X;Y‖Z) ≤ S(X;Y‖J)") gives `S ≤ I(X;Y|J) = 0`.
   - No step fails.
3. **[proved]** (verification of codex Claim 3) If a zero-rate source in this class (or more generally any
   source with a less-noisy certificate `J`, `X⊥Y|J`) is adjoined to any independent source `Q`, then
   `S(P⊗Q) = S(Q)`. The argument has two steps:
   - The product channel stays less noisy, since conditioning on the companion output leaves the first
     channel's kernel unchanged and its input law inside `supp P`.
   - `P_J` can be simulated by public discussion.

   Both steps are correct. PGR's Outlook leaves activation of their source open ("our source makes the
   question of activation concrete"). This claim settles it negatively for the PGR source and for every
   rank-two bound-information source. It does not exclude activation for sources of higher rank.
4. **[proved]** (verification of codex Claim 4, three-bit example)
   - The slices are exactly `(1/900)[[106,144],[144,206]]` and `(1/900)[[128,72],[72,28]]`, with full
     support.
   - The rank-two quantities are `κ = 9/25`, `λ = 0`, scores `0, ±25/39`, and test margin `(7−9v)/50`,
     with minimum `8/325`. The certificate roots are `±3/5`, and `P ± (3/5)D` are product laws.
   - Hence `S = 0`.
   - The bound `I(X;Y↓Z) ≥ 1/(45000 ln 2) ≈ 3.21·10⁻⁵` bits holds. Numerically the value is
     `≈ 6.21·10⁻⁵` bits; for comparison `I(X;Y) ≈ 1.15·10⁻³` and `I(X;Y|Z) ≈ 1.64·10⁻³`.
5. **[proved]** (new remark, elementary) A rank-≤2 channel is exactly one that factors through a binary
   latent variable. The rows `μ_z(1+t_z u)` are convex combinations of the two extreme rows at
   `u_min, u_max`. The three-bit example is the PGR / 2026-12-03 latent-sign model with `m = b = 1/3`,
   `c = 1/25`, `s_* = 9/25`, and an *asymmetric* Eve channel on the latent sign. Eve's posterior means are
   `{−1/2, 1}`, so `s = 1/2`. This is exactly the case excluded by the symmetry assumption in the converse
   of `2026-12-03-codex-attack-public-discussion.md`.

   The mechanism of the gap is explicit. Degradations keep Eve's posterior means in `[−1/2, 1]`, so they
   cannot reach the product point `−3/5`. A less-noisy-dominated binary `J` can, with means `±3/5`.
6. **[proved]** (corollary) In the rank-≤2 class, three conditions are equivalent:
   - `S = 0`;
   - the stronger Gohari–Anantharam bound `B_1` (GGK eq. (31), one-way penalty) is zero;
   - a binary less-noisy certificate exists.

   `S = 0` implies the certificate exists, by the necessity half of Claim 2 above. The certificate makes
   the max term of `B_1` vanish, so `B_1 = 0`. Then `B_1 = 0` implies `S = 0` because `S ≤ B_1`. So `B_1` is
   tight at zero on this class. Only the *entropy-penalty* relaxation in the frozen statement is loose
   there.
7. **[sketch]** For the three-bit source, the frozen entropy-penalty bound satisfies
   `U_GA ≥ 1/(450000 ln 2)` bits. Proof: run the argument of
   [`2026-12-02-codex-solve-first.md`](2026-12-02-codex-solve-first.md) with the Lean-checked uniform
   total-variation bound `1/300` (`binaryEve_tv_ge`) in place of PGR's `1/108`. This gives
   `2(1/300)²/(10 ln 2)`. So the three-bit source is a second, binary-Eve counterexample to the frozen
   equality. This bound is not Lean-checked.
8. **[proved]** (consistency) The test reproduces the following known results:
   - **PGR source:** it is rank two (the `⊥` posterior equals `P`), and the test returns zero.
   - **PGR Appendix G erasure family at `t = 1/3`:** the transition is at `ε = 16/25`, matching
     2026-12-03 Claim 3.
   - **Symmetric latent channels:** the test agrees with the threshold `s ≥ c/(mb)` on 184 random cases.
   - **Maurer's satellite source** (BSC copies of a common bit): `s_* = 1`, so `S > 0` exactly when Eve's
     BSC is not perfect. This is the classical advantage-distillation result.

## Details

**Quantifier and scope audit of codex Claim 2.**
- *Scope.* "Rank of `P_{Z|XY}` on supported pairs ≤ 2" includes every source with binary `Z` and arbitrary
  finite `X`, `Y`.
- *Rank-one case.* Here `Z` is independent of `(X,Y)`. `S = I(X;Y)`, and (1) fails exactly when `P` is
  dependent. Correct.
- *Support.* `D` vanishes off `supp P`, because `P_xy = 0` forces `t_z D_xy = 0` for all `z`, and some
  `t_z ≠ 0`.
- *Positivity on the interval.* The positivity of `1 + t_z v` on the open score interval follows from
  `μ'_z > 0`.
- *Endpoints.* At the endpoints, (3) is needed only in the limit. Concavity on the closed interval follows
  by continuity. The nonnegativity of the certificate slices at the extreme scores follows because neither
  factor of `Δ` can vanish inside the interval.
- *Necessity tilts.* The proof only needs tilts with strictly positive weights. Those are realizable
  operationally by public acceptance flags (GGK Theorem 3).

**Minor issues (no effect on correctness).**
1. The attempt cites "GGK Theorem 4, equation (43)". The precise single-letter tool is GGK Corollary 1
   (eq. (44), i.e. (43) at n = 1), applied to the derived source `(A,B,Z)`. That derived source is
   obtained by local randomization, so `S(X;Y‖Z) ≥ S(A;B‖Z)`.
2. The phrase "sign of one univariate polynomial" should say what the polynomial is. It has degree at most
   `k+1`, where `k` is the number of distinct posterior parameters `t_z`. It arises after multiplying by
   `∏_z(1+vt_z) > 0`.
3. Claim 3 is really a statement about any source with a less-noisy product certificate. Rank two is only
   used to guarantee that such a certificate exists.

**Code** (`code/rank_two_referee.py`, numpy 2.4.4 / scipy 1.17.1, seed 20261212, runtime ≈ 25 s). It does
the following:
- (a) exact rational check of the example's slices and of the margin `8/325`;
- (b) generic float implementation of test (2)–(3) for any rank-≤2 source;
- (c) certificate construction, plus a less-noisy check by 20 000 random `U` (`|U| ∈ {2,3}`) and 40
  Nelder–Mead adversarial starts, plus a discrete-concavity check of `G`;
- (d) a hostile GGK (43) search on the example, using:
  - all deterministic set pairs for `n = 1, 2`;
  - random tilts combined with random stochastic binary preprocessing for `n = 1, 2`;
  - 22 504 tests in total;
- (e) eigenvalue test of (1) on 20 001 random tilts;
- (f) intrinsic information as the lower convex envelope of `φ(r)` at 0 over `r ∈ [−1/2, 1]`. Degradations
  of binary `Z` give exactly the mean-zero laws on `[−1/2, 1]`, by convex order;
- (g) the PGR source, the erasure family, and the symmetric-latent threshold;
- (h) a two-direction sweep over 800 random 2×2×2 and 800 random 3×3×2 sources. Every source with a zero
  verdict got a certificate that passed the product and less-noisy checks. Every source with a positive
  verdict got an explicit tilt plus weak-bias signs that pass the GGK single-letter test at finite `ε`.

Output (abridged):
```
exact margin at v=25/39: 8/325 ; P±(3/5)D product: True
less-noisy: min sampled I(U;Z)-I(U;J) = -1.1e-15 ; max 2nd diff of G = -3.8e-09
GGK (43) hostile search: 22504 tests, max(lhs-rhs) = -3.7e-09 (must be <=0)
(1) holds on 20001 random tilts
I(X;Y)=1.154e-03  I(X;Y|Z)=1.639e-03  I(X;Y↓Z)≈6.207e-05  (bound 3.206e-05)
PGR: rank 2, zero=True ; erasure t=1/3: zero for eps<=0.639, positive for eps>=0.641
symmetric latent agreement 184/184
2x2: zero 120 (all certified), pos 280 (all witnessed); 3x3: zero 132 (certified), pos 268 (witnessed)
```
The first version of my witness routine had a scaling bug, which left one positive verdict unwitnessed.
After the fix, every positive verdict was witnessed. The numerics are evidence only. The proof is the
analytic argument checked above.

**What the computation does not establish.** It does not verify GGK Proposition 1 or Theorem 3. It does not
certify the less-noisy comparison beyond the samples and the concavity grid. The analytic concavity
argument is what proves it.

## Verification

**Novelty search.** I read:
- GGK, arXiv:1709.05174v7, in full text;
- PGR, arXiv:2607.25838v2, including the Outlook and Appendices A, C, F, G, H and I;
- the abstracts of Khesin–Tung–Vedula (arXiv:2308.09031) and Abin–Gohari (arXiv:2502.00294);
- Prettico–Acín (arXiv:1203.1445, as indexed);
- dit PR #262, which implements PGR's "less-noisy intrinsic information" (Oct 2026).

Web searches included:
- "secret key agreement binary eavesdropper zero key rate characterization less noisy bound information";
- "bipartite bound information binary eavesdropper three bits";
- "Gohari Nair auxiliary receiver secret key less noisy zero rate";
- "Can bipartite classical information be activated".

Findings:
- **GGK.** GGK characterize positivity exactly only for *erasure* Eve when `X` or `Y` is binary (Theorem 5),
  and their Remark 1 stresses that the general characterizations are n-letter and not computable.
- **PGR.** PGR prove no general zero-rate criterion and pose activation as open.
- **Other works.** Khesin–Tung–Vedula and Ribeiro give the zero set of reduced intrinsic information and of
  the entropy-penalty bound. They prove nothing about the key rate.
- **Absent everywhere.** I found no rank-two or binary-Eve decidable criterion, no non-activation theorem,
  and no binary-Eve bound-information example.

This search does not establish priority. A targeted query to the GGK/PGR authors' recent work would be
prudent before submission.

**Novelty of (i)**, the Lean-verified PGR constant `1/(58320 ln 2)`. The qualitative fact (`S = 0 <` the
entropy-penalty bound) follows from PGR plus Ribeiro Thm 4.19 or Khesin–Tung–Vedula, as the 2026-12-03 and
2026-12-05 audits already record. The explicit constant is new but minor. It belongs in a remark or
appendix, not in the headline. Note also that GA's *stronger* bound `B_1` is zero on that source
(Claim 6). The phrase "looseness of the Gohari–Anantharam bound" must therefore always say
*entropy-penalty relaxation*.

**Lean status.** No Lean was run for this report. By inspection,
`lean/InfoTheory/Solutions/SecretKeyCapacityPublicDiscussionSupport/BinaryEveIntrinsic.lean` (commit
`d75909c3`) contains no `sorry` and ends with a `run_cmd` axiom guard. Its replay is as reported by the
codex attempt. Not Lean-proved:
- codex Claims 1–3;
- `S = 0` in codex Claim 4;
- Claims 6–7 here.

**Paper-worthiness.** The combined package is a credible *AI (Agentic) Trans. IT* Full Paper candidate,
borderline Note. Tentative scores: Correctness 5 once Lean-gated, Novelty 4, Significance 3–4, Exposition
to be determined.

*Strongest case for rejection.* Rank two is a restrictive class: Eve effectively sees one noisy latent bit.
Both tools are standard: the GGK repetition test plus filtering, and the less-noisy comparison. Positive
capacity values remain unknown. Existence of bound information is PGR's (an unrefereed 2026 preprint), and
the three-bit source improves only an alphabet size.

*Recommended outline.*
- **I.** Introduction:
  - positivity decidability (Orlitsky–Wigderson, GGK Remark 1);
  - the GGK erasure threshold;
  - PGR;
  - a quantitative list of contributions.
- **II.** Model, GGK Proposition 1, Theorem 3 and Corollary 1.
- **III.** A weak-bias necessary condition for all sources (codex Claim 1).
- **IV.** Main theorem: an exact, decidable test for rank ≤ 2 (binary `Z` included). Corollary: `S = 0`
  iff `B_1 = 0` iff a binary less-noisy certificate exists (Claim 6).
- **V.** Non-activation `S(P⊗Q) = S(Q)`. This answers PGR's open activation question for their source.
- **VI.** Consequences, special cases and the example:
  - recovery of Maurer's satellite result, PGR Theorem 1 (zero half) and the latent threshold;
  - the three-bit binary-Eve bound-information source, with `I↓ ≥ 1/(45000 ln 2)`;
  - the entropy-penalty bound `≥ 1/(450000 ln 2)` with the degradation-vs-less-noisy mechanism.
- **VII.** Higher rank (the obstruction recorded in the codex Dead ends) and open problems.
- **Appendix.** The quantitative PGR constant (i).

*Lean gate before drafting.*
1. Certificate implies `S = 0` for the three-bit source, reusing the PGR `ZeroRate` hybrid infrastructure.
   This is feasible.
2. The linear-algebra necessity, (1) for all tilts implies (2) and (3). This is pure algebra.
3. Non-activation. This is moderate work.
4. The operational step `S = 0` ⇒ (1). This needs GGK repetition-code achievability and filtering in Core.
   It is heavy and is the main blocker for stating Theorem IV as an equivalence.

## Dead ends

I tried to break necessity by searching for a source whose test says "positive" but where no finite-`ε`
GGK witness exists. The only apparent failure was my own normalization bug, which rescaled `g` with the
already-normalized `f`. I also tried to break sufficiency with adversarial `U` in the less-noisy check
(Nelder–Mead over joint `(U, input)` laws). The minimum gap was `−1.1·10⁻¹⁵`, which is rounding error.
Neither attack found a flaw.

## References

- Prior attempts read in full:
  - `2026-12-02-codex-open-quantum.md`, `2026-12-02-codex-solve-first.md`,
    `2026-12-03-codex-attack-public-discussion.md`, `2026-12-03-codex-publication-r2-c-audit.md`,
    `2026-12-05-sol-lit-audit.md`, `2026-12-12-codex-parallel-r1-c.md`;
  - `../intrinsic-vs-secret-key-gap/` (all six files, headers and the claims relevant here).
- A. Gohari, O. Günlü, G. Kramer, "Coding for positive rate in the source model key agreement problem,"
  *IEEE Trans. Inf. Theory* 66(10):6303–6323, 2020; arXiv:1709.05174v7. Read: Def. 5, Thms. 3–6, Cor. 1,
  eq. (31), (43), Prop. 1.
- J. Pauwels, N. Gisin, R. Renner, "Bipartite bound information exists," arXiv:2607.25838v2 (2026).
  Read: Outlook, Appendices A, C, F–I.
- A. B. Khesin, A. Tung, K. Vedula, "New properties of intrinsic information and their relation to bound
  secrecy," arXiv:2308.09031 (2023). Abstract only.
- H. Abin, A. Gohari, "On the source model key agreement problem," arXiv:2502.00294v3 (2025). Abstract
  only.
- G. Prettico, A. Acín, "Can bipartite classical information resources be activated?", arXiv:1203.1445
  (2012). Search index only.
- J. M. L. Ribeiro, ETH Zürich MSc thesis (2017), Thm. 4.19, as cited by the 2026-12-03 audit; not re-read.
- U. M. Maurer, "Secret key agreement by public discussion from common information," *IEEE Trans. Inf.
  Theory* 39(3):733–742, 1993.
