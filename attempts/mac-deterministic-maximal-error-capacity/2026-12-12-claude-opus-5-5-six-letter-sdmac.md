---
problem: mac-deterministic-maximal-error-capacity
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

This attempt studies the smallest regular semi-noisy deterministic MAC (sd-MAC) that every earlier
technique leaves open: the Ahlswede–Cai six-letter example. State `0` reveals the block of
`x ∈ {0,…,5}` in `{012|345}` and state `1` reveals the block in `{01|23|45}` (from
`2026-12-02-claude-opus-5-5-linear-switching-mac.md`, Claim 6; also the Dead ends of both codex
attempts).

**Proved results.**
- The channel is a 4-input "path" MAC `P4`.
- No coset or group construction, over any finite group, can reach its average-error region `R_a`.
  The union of every single-letter coset scheme in the earlier attempts, with time sharing, is an
  explicit region `G'`. The best sum rate in `G'` is exactly `2`, while `R_a` has sum rate
  `log₂5 ≈ 2.3219`.
- Three explicit finite zero-error codes lie strictly outside `G'`, of lengths 2, 3 and 3. One has
  sum rate `log₂84/3 ≈ 2.1307 > 2`. So non-coset codes strictly beat every construction known for
  this channel.
- A new Lean module checks the codes and the resulting achievability and rational-ray lower
  bounds on the frozen objects: `lake build` passes and `leanchecker` exits 0.

**What stays open.** Whether `cl C_max = R_a` for this channel. This is the Ahlswede–Cai question
"`R_m = R*`?" for regular sd-MACs. It is not decided, and neither is the frozen `Statement`.

## Approach

**Direct attempt.** The frozen `Statement` asks for uniform computability. Earlier attempts
record why both directions stall:
- lower semicomputability is known (`2026-12-03-codex-attack-maximal-mac.md`, Claim 1);
- the `Θ`-embedding fails at the closure corner (`2026-12-08-claude-opus-5-5-finite-codes-and-corner.md`,
  Claim 4(d)).

I did not find a new route to either direction. So I chose the most consequential concrete open
instance: the regular six-letter sd-MAC.
- If `R_m ≠ R_a` here, that answers Ahlswede–Cai's PROBLEM negatively. For regular sd-MACs they
  prove `R* = R_a`.
- If `R_m = R_a`, every regular sd-MAC with `|X| ≤ 6` is settled.

I tried both directions:
- for `R_m = R_a`: superposition and coset constructions (Dead ends 1–2);
- for `R_m < R_a`: Dueck-style fibre counting and an entropy pivot argument (Dead ends 3–4).

Both stalled. What came out instead:
- an exact description of what the coset method can and cannot do here;
- finite codes showing that the true region is strictly larger than everything that method gives.

## Claims

1. **[proved] Reduction to a 4-input path MAC.**
   - In the six-letter channel, inputs `0,1` give identical outputs in both states, and so do
     inputs `4,5`. So `C_max` and `C_avg` equal those of the 4-input deterministic sd-MAC with
     `X₁ = {A,B,C,D}` (representatives `0,2,3,4`) and `X₂ = {0,1}`:
     - state `0` reveals `b = [x ∈ {C,D}]`;
     - state `1` reveals `c ∈ {A | BC | D}`.
   - In coordinates `x = (b,w)` with `A=(0,0)`, `B=(0,1)`, `C=(1,1)`, `D=(1,0)`:
     - state `0` shows `b`;
     - state `1` shows `w`, and shows `b` exactly when `w = 0`.
   - Per-state confusability graphs:
     - `s=0` merges `A–B` and `C–D`;
     - `s=1` merges `B–C`;
     - together they form the path `A–B–C–D`.
   - `R_a = conv ∪_Q {R₁ ≤ Q(0) + Q(1)log₂3, R₂ ≤ h(Q(0))}`. Here `R_a` is achieved by
     `P = (1/3,1/6,1/6,1/3)`, which is the uniform input on six letters. Its sum rate is
     `max_q [h(q) + q + (1−q)log₂3] = log₂5`.
2. **[proved] Coset obstruction and the coset region `G'`.**

   *Definition.* A *single-letter coset scheme* for this channel consists of:
   - a finite group `H`;
   - a map `g : H → X₁`;
   - for each state `s`, a subgroup `K_s` and an output post-processing `ψ_s` such that the fibres
     of `ψ_s ∘ φ_s ∘ g` are exactly the left cosets of `K_s`.

   This is the class covered by 12-02 Claim 5, codex-open Claim 1 and codex-attack Claims 2–3,
   applied to this channel after restricting inputs and coarsening outputs. Its rate region is
   `∪_Q {R₁ ≤ Σ_s Q(s) log₂[H:K_s], R₂ ≤ H(Q)}`.

   *Claim.*
   - (a) No scheme, over any finite group, has `[H:K₀] = 2` and `[H:K₁] = 3`.
   - (b) Hence the union of all such schemes, with time sharing, is
     `G' = conv([0,1]² ∪ ⋃_q [0,(1−q)log₂3] × [0,h(q)])`.
   - (c) `max_{G'}(R₁+R₂) = 2`, attained at `(1,1)` and at `q = 1/4`.
3. **[proved; Lean `six_injective₂`, `six_injective₃a`, `six_injective₃b`] Three explicit zero-error
   codes.** Letters `A,B,C,D`; user-2 words are state sequences.

   | length | `\|C\|×\|A\|` | user-1 code | user-2 state set |
   |---|---|---|---|
   | 2 | 6×3 | AB AD BA CC DA DD | {01, 10, 11} |
   | 3 | 12×7 | AAA ABD ACB ADD BAC BDA CBA CCC DAB DAD DDA DDD | all but 000 |
   | 3 | 18×4 | AAA AAD ABB ACD ADA ADC BAB BBA BDD CAD CCC CDA DAA DAC DBD DCA DDB DDD | weight ≥ 2 |

   Each code is injective on message pairs, so it has zero error.
4. **[proved; Lean `six_achievable₂/₃a/₃b`, `six_ray_five_three`, `six_ray_four_three`,
   `six_ray_two_one`] Frozen-sense achievability and ray bounds.**
   - For `sixMac := macOfWeights sixWeights _`, the six-letter channel with `|Y| = 5`, every
     `(r₁,r₂) ≥ 0` is in `C_max` whenever it satisfies one of:
     - `2r₁ < log₂6` and `2r₂ < log₂3`;
     - `3r₁ < log₂12` and `3r₂ < log₂7`;
     - `3r₁ < log₂18` and `3r₂ < 2`.
   - Ray bounds:
     - `log₂6/10 ≤ C_ray(5,3)`;
     - `log₂12/12 ≤ C_ray(4,3)`;
     - `2/3 ≤ C_ray(2,1)`.
5. **[proved] Finite codes beat every coset scheme.** The three points
   - `P2 = (log₂6/2, log₂3/2) = (1.2925, 0.7925)`,
   - `P3a = (log₂12/3, log₂7/3) = (1.1950, 0.9358)`,
   - `P3b = (log₂18/3, 2/3) = (1.3900, 0.6667)`

   lie in `cl C_max` (Claim 4) and strictly outside `G'`. The cleanest case is `P3a`: its sum rate
   is `log₂84/3 ≈ 2.1307 > 2 = max_{G'}(R₁+R₂)`. The other two are separated by rational
   supporting directions (Verification). Along rays:

   | ray | `G'` | finite certificate | `R_a` |
   |---|---|---|---|
   | (5,3) | 0.2493 | ≥ 0.2585 | 0.2844 |
   | (4,3) | 0.2857 | ≥ 0.2987 | 0.3307 |
   | (2,1) | 0.6578 | ≥ 0.6667 | 0.7324 |

   Hence `G' ⊊ cl C_max ⊆ R_a`. The whole published toolbox (linear, mixed-field and group-coset
   switching codes) is strictly suboptimal for a regular sd-MAC.
6. **[proved, exhaustive computation] Exact small-length frontiers.**
   - For `P4`, the Pareto frontier of `(|A|, max|C|)` is:
     - `n=1`: `(1,3),(2,2)`;
     - `n=2`: `(1,9),(3,6),(4,4)`;
     - `n=3`: `(1,27),(4,18),(7,12),(8,8)`.
   - The `F₂×F₃` prism channel (`α` revealed in state 0, `γ` in state 1) has the same `R_a` and
     satisfies `cl C_max = R_a`. Its frontier is identical for `n ≤ 2`. The `n = 3` prism run
     (216 vertices) did not finish within budget, so it is not reported.
7. **[proved] Exact full-rate corner.**
   - `(R₁,1) ∈ C_max ⟺ R₁ ≤ 1`.
   - Proof of `⇐`: at `R₂ = 1` user 2 uses every state sequence, and `{A,D}^n` gives `(1,1)`.
   - Proof of `⇒`: user 1 needs an independent set of `P4^{⊠n}`, and
     `α(P4^{⊠n}) ≤ 2^n` via the clique cover `{AB},{CD}`.
   - The `R_a` corner is `((1+log₂3)/2, 1)`. So either `C_max` is not closed or
     `cl C_max ≠ R_a`. This dichotomy is uninformative: the same holds for the prism, as in
     12-08 Claim 5.
8. **[conjectural]** `cl C_max(P4) = R_a`, i.e. `R_m = R*` for this regular sd-MAC. My evidence
   for this direction:
   - the finite-length frontiers match those of the prism, where equality holds (checked only
     for `n ≤ 2`);
   - every converse idea I tried already holds for the prism (Dead ends 3–4).

   I have no argument that closes the gap.

## Details

### Claim 2

**(a) The index pair `(2,3)` is impossible.** Suppose `[H:K₀] = 2` and `[H:K₁] = 3`.
1. The index `[H:K₀∩K₁]` is divisible by `lcm(2,3) = 6` and is at most `2·3 = 6`. So it equals
   `6`.
2. The map `h(K₀∩K₁) ↦ (hK₀, hK₁)` is injective, because `hK₀ ∩ hK₁ = h(K₀∩K₁)`. So all
   `2·3 = 6` pairs `(K₀-coset, K₁-coset)` occur.
3. Index 2 means `ψ₀∘b∘g` takes 2 values, so the `K₀`-coset determines `b(g(h))`. Likewise the
   `K₁`-coset determines `c(g(h))`.
4. So all six pairs `(b,c) ∈ {0,1}×{0,1,2}` would be realized by letters of `X₁`. But only the
   four pairs `(0,0),(0,1),(1,1),(1,2)` exist.

No solvability or normality is needed.

**(b) The region `G'`.** We always have `[H:K₀] ≤ 2` and `[H:K₁] ≤ 3`. The remaining index pairs
give these rectangles:

| index pair | region | status |
|---|---|---|
| (2,2) | `R₁ ≤ 1`, `R₂ ≤ H(Q) ≤ 1` | realized by `{A,D}` (or `{A,C}`, `{B,D}`) with `H = Z₂` |
| (1,3) | `R₁ ≤ Q(1)log₂3`, `R₂ ≤ h(Q(0))` | realized by `{A,B,D}` with `H = Z₃` |
| (2,1), (1,2), (1,1) | dominated | — |

Time sharing gives the convex hull. Applying the coset theorems to the channel's `k`-th extension
(super-letters) is **not** covered by (a). See Dead end 2.

**(c) The sum rate of `G'`.** Use `max_q [h(q) + qa + (1−q)b] = log₂(2^a + 2^b)`.
- On the curve, with `a = 0` and `b = log₂3`, the maximum is `log₂4 = 2`, at `q = 1/4`.
- The square gives `2`.
- For `R_a`, with `a = 1` and `b = log₂3`, the maximum is `log₂5`.

### Claims 3–4

Each code is checked by `decide +kernel` to be injective as a map from message pairs to output
words. For example, for the length-2 code, the outputs under states `11`, `10` and `01` are:

| state | AB | AD | BA | CC | DA | DD |
|---|---|---|---|---|---|---|
| 11, giving `(c,c)` | 01 | 02 | 10 | 11 | 20 | 22 |
| 10, giving `(c,b)` | 00 | 01 | 10 | 11 | 20 | 21 |
| 01, giving `(b,c)` | 01 | 02 | 00 | 11 | 10 | 12 |

The state is also part of the output, so all 18 pairs are distinct.

The 12-08 bridge then gives frozen-sense achievability:
- `exists_dec_zero_of_injective` provides a zero-error decoder;
- `isMacMaxErrorAchievable_of_zeroError` gives achievability for all large `n` with exact floor
  sizes.

The ray bounds use three elementary inequalities:
- `6³ ≤ 3⁵`, which gives `(3/5)log₂6 ≤ log₂3`;
- `12³ ≤ 7⁴`;
- `log₂18 > 4`.

### Claim 5

The ray values of `G'` and `R_a` are numerical, obtained by bisection
(`six_letter_sdmac_small_n.py` functions). They are stated only for comparison. The
*separation* is certified separately in `six_letter_coset_separation.py`:
- `G'` has support function `σ(λ) = max(λ₁+λ₂, λ₁log₂3 + λ₂log₂(1+2^{−λ₁log₂3/λ₂}))`.
- For `P3a`, `λ = (1/2,1/2)` gives `σ = 1` exactly, and `λ·P3a = log₂84/6 > 1`.
- For `P2`, `λ = (543/1000, 457/1000)` gives a margin of `0.0452`.
- For `P3b`, `λ = (609/1000, 391/1000)` gives a margin of `0.0482`.

## Verification

**Lean.** Module `lean/InfoTheory/PaperProofs/MacSixLetterSdMac.lean`; it imports only
`PaperProofs.MacMaxErrorFiniteCodes`.
- `lake build InfoTheory.PaperProofs.MacSixLetterSdMac` succeeds (15 s), with no warnings in the
  file.
- `lake env leanchecker InfoTheory.PaperProofs.MacSixLetterSdMac` exits 0.
- A `run_cmd` guard checks the 9 main theorems. They use only `propext`, `Classical.choice` and
  `Quot.sound`. There is no `sorry` and no `native_decide`.

**Code** (`attempts/mac-deterministic-maximal-error-capacity/code/`):
- `six_letter_sdmac_small_n.py`. Run as `python3 six_letter_sdmac_small_n.py 3 2` with networkx
  3.x. It gives exact maximum independent sets via `max_weight_clique` on the complement, with one
  `A` per coordinate-permutation orbit. Time: under 3 s for P4 up to `n = 3`. Log:
  `six_letter_sdmac_small_n.log`. The prism `n = 3` case (`python3 six_letter_sdmac_small_n.py 0 3`)
  was stopped after about 3 CPU-minutes without finishing; it is left for follow-up.
- `six_letter_coset_separation.py`, log `six_letter_coset_separation.log`. It uses Python
  `decimal` at 80 significant digits; `ln`, `exp` and division are correctly rounded there. The
  margins exceed `0.045`, and the accumulated rounding is below `1e-70`. It ends
  `ALL SEPARATIONS CERTIFIED`.

**What the computations do not establish.** The small-`n` frontiers say nothing direct about the
asymptotic region. In particular, Claim 8 is not supported by any limit argument.

## Dead ends

1. **Superposition `b`-over-`w` with linear `b`** (for `R_m = R_a`).
   - *Setup.* User 1 sends `x = (b,w)`. The state-1 positions reveal `w`. The `b`-symbols are
     erased exactly on `S₁ ∩ supp(w)`.
   - *Obstruction.* This erasure set depends on user 1's **own message**. A random linear
     `b`-code must survive the erasure pattern of every `w` in the `w`-code. A union bound over
     the `2^{nr_w}` patterns costs exactly `r_w`. So `R₁ = r_w + k_b/n < 1 − (fraction erased)`,
     which never beats `1` near `R₂ = 1`.
   - *Refinement.* Using concentration of `max_w |S₁ ∩ supp w|` instead of the union bound gives
     `R₁ − 1 ≤ θ(1 − h(ρ) − ρ) ≤ 0`.
   - *Ternary version.* The same loss occurs with a linear ternary `c`-code plus `β`-bits on
     `{c = 1}`. The `S₀` observation of `c` is `{0,2}`-revealing only where `c_t ≠ 1`, again
     message-dependent. That leaves `(c, d)` birthday pairs. This message-dependence of the
     erasure pattern is exactly what translation invariance removes in group channels, and
     Claim 2(a) shows that no group structure exists here. Status: **[heuristic]** for random
     codes; I did not prove that every superposition scheme fails.
2. **Coset schemes on super-letters.**
   - Claim 2(a) also excludes full rates for `k`-letter coset schemes. Take the all-`0` and
     all-`1` super-states: they have coprime indices `2^k` and `3^k`, so all `6^k` combinations
     would be forced, but only `4^k` exist.
   - It does **not** exclude `k`-letter schemes whose rates tend to `R_a` as `k → ∞`. I could not
     decide this. The Claim 3 codes may themselves be degenerate instances.
3. **Dueck-type fibre counting** (for `R_m < R_a`).
   - *Idea.* Group the codewords by their ternary projection `γ = c(x)`. The fibre `F_γ` must be
     separated by `b` on `S₀ ∩ {γ = 1}` for every `s ∈ A`, so `|F_γ| ≤ 2^{min_{s∈A}|S₀(s)∩J(γ)|}`.
     This is the analogue of Dueck's `|C_i| ≤ 2^{d(i,A)}`, which I re-derived: Harper's theorem
     gives exactly Dueck's `R₁ ≤ h(1/3) + 2/3 − p`.
   - *Obstruction.* Dueck's channel has a component `i` that is revealed in **every** state. `P4`
     has none: the join of `{AB|CD}` and `{A|BC|D}` is trivial. So the fibre bound must be
     combined with the `S₁`-projection constraint. Entropy accounting then gives back exactly the
     `R_a` bound `(1−q)log₂3 + q`.
4. **Pivot lemma.**
   - *Statement.* If `s` and `s ⊕ e_t` are both in `A`, then for a uniform message `X` with
     observations `O`, the conditional support of `x_t` given `O_{−t}` is injective under both
     `b` and `c`. So it is an independent set of `P4`, giving `H(x_t | O_{−t}) ≤ 1`. Harper's
     theorem guarantees that dense `A` has many such pivots.
   - *Obstruction.* The prism `K₂ □ K₃` also has independence number 2. There
     `cl C_max = R_a > G'`. So this local inequality cannot separate `P4` from a channel where
     equality holds, and any separation proof must be global.

## Novelty check

Where I looked:
- every attempt in this folder (12-02 Claims 5–6 and Dead ends; codex-open-network; codex-attack
  Claims 2–3 and Dead ends; 12-06; 12-08);
- Cai, *Entropy* 16 (2014) §2.2 (Dueck's contraction channel, read today) and §5 (sd-MACs);
- Ahlswede–Cai, Bielefeld preprint 163, as summarized in 12-02.

Findings:
- Dueck's contraction channel (`X₁ = {a(0),b(0),a(1),b(1)}`, with state `s` merging the pair
  indexed `s`) is **not** the six-letter channel. Its confusability graph is `2K₂`, which has an
  always-revealed index. That of the six-letter channel is the path `P4`, which has none.
- I know of no published treatment of the six-letter example. The codes of Claim 3 come from an
  exhaustive search. I found no prior statement that coset or linear switching codes are strictly
  suboptimal for a regular sd-MAC (Claims 2 and 5).
- Claims 1 and 7 are elementary.

## References

- Prior attempts: `2026-12-02-claude-opus-5-5-linear-switching-mac.md` (Claims 1, 2, 5, 6; Dead
  ends 1–2), `2026-12-02-codex-open-network.md`, `2026-12-03-codex-attack-maximal-mac.md`,
  `2026-12-06-claude-opus-5-5-bac-small-n-exact.md`,
  `2026-12-08-claude-opus-5-5-finite-codes-and-corner.md` (Claims 1–2 and the Lean bridge
  `PaperProofs.MacMaxErrorFiniteCodes`, reused here).
- N. Cai, "The maximum error probability criterion, random encoder, and feedback, in multiple
  input channels," *Entropy* 16(3):1211–1242, 2014 (§2.2 Dueck's contraction channel, its outer
  bound `R_out`; §5).
- R. Ahlswede, N. Cai, "Semi-noisy deterministic multiple-access channels: coding theorems for
  list codes and codes with feedback," Univ. Bielefeld preprint 163 (the PROBLEM "`R_m = R*`?",
  and `R* = R_a` for regular sd-MACs).
- G. Dueck, "Maximal error capacity regions are smaller than average error capacity regions for
  multi-user channels," *Probl. Control Inf. Theory* 7:11–19, 1978 (via Cai 2014).
- L. H. Harper, "Optimal numberings and isoperimetric problems on graphs," *J. Combin. Theory* 1
  (1966) 385–393 (vertex isoperimetry, Dead end 3).
