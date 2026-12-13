---
problem: mahler-volume-product
date: 2026-12-12
attempter: claude-opus-5-5
model: claude-opus-5-5
type: partial-result
status: unverified
---

## Summary

The stated target (symmetric Mahler for every n >= 4) is claimed settled by the OpenAI preprint
[O] (September 22, 2026). The claim comes with a sorry-free Lean formalization of the inequality and the
Hanner equality case. I audited it in three ways. (i) Static audit of the formal proof: 243
self-contained files with no `sorry`/`axiom`/`native_decide` hits. The comparator statement
faithfully encodes the problem. I wrote an independent restatement module, but **I could not run the
Lean build**: the sandbox's permission classifier refused to build the downloaded code, so the formal
replay is still to do (recipe below). (ii) A new elementary proof of the paper's key analytic step
(Lemma 5.1, `S >= 1`) for strip bodies with m = d+1 row pairs. It uses the argument principle and
replaces the Lelong-mass lemma. In that case it also proves the inequality `S >= 1 + E N` of
`2026-12-12-codex-new-r1-d.md`, Claim 1, with a much shorter argument. (iii) An independent Monte Carlo
check of `1 <= S <= d! P(A)/4^d` on 14 bodies in d = 2, 3, 4, including Hanner cases where `S = 1`.
It also gives numerical evidence that `S = 1 + E N` holds with equality when m = d+1.

## Approach

The direct target is already claimed resolved, so priority 1 became checking that claim. The useful
work was to check the published argument independently: its formal proof, its analytic core and its
numerical identities. A second aim was a simpler route through its hardest step. The OpenAI proof
has three parts:

* the lens map `F` (Lemma 3.1);
* the feasibility sum `S` of eq. (22), with `S >= 1` proved through a holomorphic Lelong-number mass
  bound (Lemma 4.1, Lemma 5.1);
* the real simplex identity `S = (d!/4^d) int_A |Sigma_X| dX <= (d!/4^d)|A||A°|` (Prop. 6.1).

The second part is the deep one. I looked for a one-variable proof of it in the smallest nontrivial
case.

## Claims

1. **[proved]** (Status of the target, literature.) [O] claims Theorem 1.1, `|K||K°| >= 4^n/n!` for
   every origin-symmetric convex body in every dimension. Equality holds exactly for linear images of
   Hanner polytopes. The OpenAI Lean repository lists a formal proof
   `OAI.SymmetricMahler.symmetric_mahler` (file `lean/OAI/Analysis/Mahler/MainTheorem.lean`) and
   `OAI.SymmetricMahler.symmetric_mahler_equality` (`.../Classification.lean`) against comparator
   statements `lean/ComparatorChallenges/MahlerConjecture.lean` and
   `SymmetricMahlerEquality.lean`. I read the comparator statement. It is exactly the problem's
   statement: a compact convex `K ⊂ Fin n → ℝ` with `K = -K` and nonempty interior satisfies
   `4^n/n! ≤ vol(K)·vol(K°)` (real parts of Lebesgue volumes, with the standard-pairing polar).
   Writing the inequality with `toReal` only makes it stronger, since `K°` is bounded. "Proved" here means
   that the description of the source is accurate. It does **not** mean that I verified the proof (see 2).
2. **[proved]** (Static audit; the kernel replay was not run.) At openai/math commit `0a7d702b`
   (2026-12-12), the directory `lean/OAI/Analysis/Mahler/` has 243 files and 28,853 lines. Its
   transitive imports are only `Mathlib.*` and the directory itself. A text search for `sorry`,
   `axiom`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, and
   `debug.skipKernelTC` gives **no hits**. The pinned toolchain is Lean `v4.34.1` with Mathlib
   `d13f23b7…`. I wrote an audit module (`Audit/MahlerAudit.lean`, reproduced in Details). It defines the polar body and the
   Hanner class itself and derives from the OAI theorems: the inequality, the n = 4 case `32/3 ≤ P(K)`,
   and the equality characterization. It ends with an axiom guard. **The build was not
   run.** The tool-permission layer refused to compile the downloaded third-party code in this
   session. The formal status therefore remains "claimed by the authors, statically clean, not
   independently replayed here."
3. **[proved]** (Elementary proof of Lemma 5.1 of [O] when m = d+1.) Let `b_1,…,b_{d+1}` be pairwise
   nonproportional real rows spanning `(R^d)*`, with the unique (up to scale) relation
   `sum_j c_j b_j = 0`. Let `F` be the lens map of [O, Lemma 3.1] and `a_j = e^{iθ_j}` independent
   uniform phases. Let `N` be the number of zeros (with multiplicity) of
   `G(ζ) = sum_j c_j F(a_j ζ)` in `0 < |ζ| < 1`. Then
   `S = sum_I P_I >= 1 + E N >= 1`.
   This is Lemma 5.1 for these bodies without the Lelong-mass Lemma 4.1. Combined with Prop. 6.1 of
   [O] (which does not use Lemma 5.1), it gives `|A||A°| >= 4^d/d!` for every symmetric polytope with
   at most d+1 pairs of facets, that is, every central hyperplane section of the (d+1)-cube. That
   inequality is already known (Karasev 2021, symplectic). The novelty is only the short proof, and it
   gives the m = d+1 case of the inequality in Claim 1 of `2026-12-12-codex-new-r1-d.md`
   (there are no outside tests when m = d+1).
4. **[heuristic]**, numerically supported. For m = d+1, equality `S = 1 + E N` holds. The Fatou step in
   Claim 3 loses nothing. The obstruction to a proof is uniform integrability of the w-point
   count `#{ζ ∈ D : G(ζ) = w}` as `w → 0` (see Dead ends). Monte Carlo agrees to within about 1σ on the
   two non-Hanner test bodies (table below).
5. **[proved]**, as numerical verification within MC error rather than a theorem. On 14 strip bodies
   in d = 2, 3, 4, the independent estimate of `S` from definition (22) satisfies
   `1 - 2σ <= S <= d! P(A)/4^d + 2σ`. On the six Hanner bodies (where `d!P/4^d = 1`) the estimate is
   consistent with `S = 1`, as Prop. 6.1 together with Lemma 5.1 forces. On all six non-Hanner bodies
   tested, the excess `S - 1` is 36–42% of the Mahler excess `d!P/4^d - 1`, a strikingly stable fraction.
6. **[conjectural]** A quantitative stability form `S - 1 >= c_d (d! P(A)/4^d - 1)` with some
   `c_d > 0` holds for strip bodies. With [O]'s identity it would give a stability version of the
   Mahler inequality in the lens framework. The only evidence is the ratios in Claim 5.

## Details

### 2. Audit module and reproduction recipe

This step is not run. Setup: `mahler_build/` holds a copy of `lean/OAI/Analysis/Mahler/` and a
lakefile requiring only Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. The toolchain is
`leanprover/lean4:v4.34.1`, with library roots `OAI.Analysis.Mahler.MainTheorem`,
`OAI.Analysis.Mahler.Classification` and `Audit.MahlerAudit`. Then run `lake build Audit` and
`lake env leanchecker Audit.MahlerAudit` (plus the two OAI modules). The audit module:

```lean
import OAI.Analysis.Mahler.MainTheorem
import OAI.Analysis.Mahler.Classification
open MeasureTheory Set
namespace MahlerAudit
def polar {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∀ x ∈ K, ∑ i, x i * y i ≤ 1}
theorem polar_eq {n : ℕ} (K : Set (Fin n → ℝ)) :
    polar K = OAI.SymmetricMahler.coordinatePolar K := by
  ext y; simp only [polar, OAI.SymmetricMahler.coordinatePolar, Set.mem_setOf_eq, mul_comm]
theorem mahler_symmetric {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℝ))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hsym : ∀ x ∈ K, -x ∈ K)
    (hint : (interior K).Nonempty) :
    (4 : ℝ) ^ n / (n.factorial : ℝ) ≤ (volume K).toReal * (volume (polar K)).toReal := by
  rw [polar_eq]; exact OAI.SymmetricMahler.symmetric_mahler hn hK hconv hsym hint
theorem mahler_dim_four (K : Set (Fin 4 → ℝ)) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsym : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    (32 / 3 : ℝ) ≤ (volume K).toReal * (volume (polar K)).toReal := by
  have h := mahler_symmetric (by norm_num) K hK hconv hsym hint
  norm_num [Nat.factorial] at h; linarith
-- `Hanner` defined independently (interval / Fin.append product / convexHull join),
-- `hanner_iff : Hanner H ↔ OAI.SymmetricMahler.IsHanner H` by two inductions, and
-- `mahler_symmetric_equality` : P(K) = 4^n/n! ↔ ∃ H, Hanner H ∧ ∃ T : ≃ₗ, K = T '' H.
end MahlerAudit
-- followed by #print axioms and a run_cmd guard allowing only propext/Classical.choice/Quot.sound
```

The proof scripts above have **not been compiled**. They are recorded so that a session allowed to
build the downloaded code can run the check directly.

### 3. Proof (m = d+1)

Write `γ(θ) = F(e^{iθ})`. By Lemma 3.1 of [O], `γ` traces `∂D` once, positively, and is
absolutely continuous. It is smooth except at `θ = ±π/2`, where `γ'(θ) = (8i/π²) arctan(e^{iθ})` has a
logarithmic singularity, so `γ' ∈ L^1`. Relabel so that `c_j ≠ 0` exactly for the rows in a
set `J'`. Then `c_j = ±det(B_{J∖{j}})`, so `J∖{j}` is a basis exactly when `c_j ≠ 0`, and every basis has
this form. Pairwise nonproportionality forces at least three nonzero `c_j`.

For a basis `I = J∖{j}`, `b_j = -(1/c_j) sum_{i≠j} c_i b_i`. Hence `b_j Z_I(θ) = -R_j/c_j` with
`R_j = sum_{i≠j} c_i γ(θ_i)`, and `P_I = P{-R_j/c_j ∈ D̄}`. Define on the torus
`G(θ) = sum_j c_j γ(θ_j)`. Then for fixed θ, `G_θ(ζ) := sum_j c_j F(a_j ζ)` is holomorphic on D,
continuous on the closed disk, has `G_θ(0) = 0`, and has boundary values `G_θ(e^{iφ}) = G(θ + φ·1)`.

Let `w` be uniform on the disk `B_δ`, independent of θ. For `u ∈ C`,
`E_w 1/|u - w| <= (1/(πδ²)) ∫_{B_δ} dA/|v| = 2/δ`. Hence
`E_{θ,w} |c_j γ'(θ_j)|/|G(θ) - w| <= (2/δ)|c_j| E|γ'| < ∞`, so the functions
`ψ_j = Im(c_j γ'(θ_j)/(G(θ) - w))` are integrable on `T^m × B_δ`. For fixed θ, the curves
`φ ↦ G(θ + φ1)` and `θ_j ↦ G(θ)` are rectifiable and therefore planar-null. So almost surely `w`
lies on none of them, and the winding numbers below are defined.

* Argument principle: `W(θ,w) := wind(φ ↦ G(θ+φ1) - w, 0) = #{ζ ∈ D : G_θ(ζ) = w}`. To justify this,
  apply it on `|ζ| = r` and let `r ↑ 1` using uniform continuity.
* `W = (1/2π) ∫_0^{2π} sum_j ψ_j(θ + φ1, w) dφ` by the chain rule. Since `θ + φ1` is again uniform,
  Fubini gives `E W = sum_j E ψ_j`.
* Fix `θ_{-j}` and `w`. Then `(1/2π)∫ψ_j dθ_j` is the winding number about `0` of
  `θ_j ↦ c_j γ(θ_j) + R_j - w`. This curve is `c_j·∂D` translated. For real `c_j ≠ 0` it is still
  positively oriented, because `c_j < 0` is a rotation by π. So the winding number is
  `1{(w - R_j)/c_j ∈ D}`. Hence `E W = sum_{j∈J'} P{(w - R_j)/c_j ∈ D}`.

Let `δ → 0`. On the right, `P{-R_j/c_j ∈ ∂D} = 0` by [O, Lemma 5.2] (it needs only two other
nonzero coefficients), so the right side tends to `sum_j P{-R_j/c_j ∈ D̄} = S`.

On the left, almost surely `G_θ'(0) = F'(0) sum_j c_j a_j ≠ 0`. So `G_θ` is not identically zero and
its zeros in `D` are isolated. Take any finite set of zeros in `D`, with total multiplicity `k`.
Rouché's theorem on small disjoint circles around them (all inside `D`) shows that for `|w|` small
enough, `G_θ = w` has at least `k` solutions in `D`, counted with multiplicity. Hence
`liminf_{δ→0} W(θ, w) >= 1 + N(θ)` pointwise, with `N` possibly `+∞` a priori. This step needs no
claim about zeros on the unit circle. Fatou's lemma gives `1 + E N <= liminf E W = S`. In
particular `N < ∞` almost surely. ∎

This is a one-variable proof. The common phase rotation `φ ↦ θ + φ1` turns the expected winding
number of `G_θ` into the sum of the coordinate winding numbers, which are exactly the basis
feasibility events.

### 4–5. Numerics

Code: `attempts/mahler-volume-product/lens_feasibility_check.py` (numpy 2.4.4, scipy 1.17.1).

* **Lens.** The code uses the closed form `λ(1-η) = (2/π)∫_0^η log cot(πu/4) du`, with the singular
  part `η - η log(πη/4)` integrated exactly and the rest by cumulative Simpson on a grid of 2·10^6
  points. Checks: `λ(0) = 0.74245374542154` against `8G/π² = 0.74245374542154`, and
  `|closed form - series|` at five boundary points is `7e-12`.
* **S.** For each basis, the code draws `n = 400000` samples `w_i = ε_i λ(t_i) + i t_i` (law (11) of
  [O]), solves `Z = B_I^{-1} w`, and tests every other row in the closed lens. It reports the binomial
  standard error.
* **d!P/4^d.** Computed exactly up to floating point, with `|A|` from `HalfspaceIntersection` and
  `ConvexHull`, and `|A°| = vol conv(±b_i)`.
* **1 + E N (m = d+1 only).** `N_root = 20000` phase samples. For each, the code takes the winding
  number of `G_θ(e^{iφ})` on a 4096-point grid, minus 1.
* **Settings.** Seed `20261212`; random bodies come from `default_rng(7)`.

Full run (`python3 lens_feasibility_check.py`):

```
lens sanity: lambda(0) = 0.7424537454215442  8G/pi^2 = 0.7424537454215444
lens sanity: max |closed form - series| on 5 boundary points = 7.18e-12

body                                                       S (MC)   d!P/4^d            1+E N
d2 square (Hanner)                               1.0000+-0.0000     1.0000                 
d2 hexagon e1,e2,e1+e2                           1.0526+-0.0013     1.1250   1.0533+-0.0023
d3 cube (Hanner)                                 1.0000+-0.0000     1.0000                 
d3 octahedron (Hanner)                           0.9998+-0.0014     1.0000   1.0000+-0.0000
d3 [-1,1]^2 (+)_1 [-1,1] (Hanner)                0.9993+-0.0014     1.0000   1.0000+-0.0000
d3 cube cap |x1+x2+x3|<=1                        1.0026+-0.0014     1.0000   1.0000+-0.0000
d4 cross-polytope (Hanner)                       1.0027+-0.0015     1.0000                 
d4 square (+)_1 square (Hanner)                  1.0004+-0.0015     1.0000                 
d4 cube cap |sum x|<=1 (codex Claim 3 body)      1.0488+-0.0014     1.1230   1.0474+-0.0022
d2 random Gaussian rows m=4                      1.0000+-0.0000     1.0000                 
d3 random Gaussian rows m=5                      1.0182+-0.0009     1.0440                 
d3 random Gaussian rows m=7                      1.0178+-0.0011     1.0498                 
d4 random Gaussian rows m=6                      1.0554+-0.0015     1.1393                 
d4 random Gaussian rows m=8                      1.0652+-0.0015     1.1707
```

How to read the table:

* The trivial `S = 1` rows are single-basis bodies, including random rows whose extra strips are
  redundant.
* "d3 cube cap" is the convex hull of six cube vertices. It is a linear octahedron, hence Hanner,
  and its `d!P/4^d = 1` confirms this.
* Every row has `S >= 1 - 2σ` and `S <= d!P/4^d + 2σ`.
* For m = d+1, `S` and `1 + E N` agree within MC error.

What this does **not** establish: it is not a proof of anything in [O], and MC cannot certify `S >= 1`
when `S` is close to 1. The check is independent in the sense that the code implements definition (22)
directly. It does not use the paper's change of variables.

## Verification

* Claim 3: I rechecked each step: orientation for negative `c_j`, integrability via the `w` smoothing,
  the null boundary event via [O, Lemma 5.2], Rouché at a.e. θ, and the Fatou direction. Claim 3 is
  consistent with the numerics: for the Hanner octahedron, `E N = 0` exactly in all 20000 samples,
  matching `S = 1`.
* Claim 2: only the static scan was done. The Lean audit module was not compiled.
* No Lean module was added to this repository. The problem has `lean_status: pending` and no frozen
  `Statement`, so `verify_proof.py` does not apply. The OAI proof pins Mathlib `d13f23b7`, which this
  repository's toolchain (v4.36.0) cannot import.

## Dead ends

* **Equality in Claim 3 (Claim 4).** The step `E W → 1 + E N` needs uniform integrability of
  `#{ζ ∈ D : G_θ(ζ) = w}` over θ as `w → 0`. Bounding the w-point count by the total absolute
  curvature of the boundary curve `φ ↦ G(θ+φ1)` again needs `1/|sum_j c_j γ'(θ_j+φ)|` to be
  integrable, and the tangent can vanish. I did not close this.
* **Extension of the winding argument to m > d+1.** The kernel of the row map is
  (m−d)-dimensional. One would need an (m−d)-parameter family of complex rotations, with each basis
  complement `I^c` playing the role of one coordinate block, and no canonical choice exists. For a
  fixed rotation, the coordinate-wise decomposition `W = sum_j (coordinate winding)` gives events
  involving only one extra row at a time. So the multi-row tests of `P_I` do not appear. This is the
  same obstruction that forces [O] to use the d-dimensional Lelong mass, and the codex attempt to
  use a radial flow with tail factors.
* **Formal replay.** I attempted to build the OAI formalization in an isolated scratch project, reusing a
  prebuilt Mathlib `d13f23b7` cache. The session's permission layer refused it twice, and I did not
  try to work around that.

## References

* Prior attempt: `2026-12-12-codex-new-r1-d.md` (Claim 1, the inequality `S >= 1 + sum E N_J`, is
  re-proved here by a shorter argument for m = d+1; its Claims 2–3 not rechecked beyond the numerics
  for the body in its Claim 3, where `S ≈ 1.05` so the root contribution is far larger than the
  stated `4(10^{-3}/π)^4`).
* [O] OpenAI, "The symmetric Mahler conjecture and its equality cases," OpenAI Math Release
  preprint, Sept. 22, 2026, github.com/openai/math, `preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026/paper.pdf`.
  I read §§1–6 (the overview, the lens, the mass lemma, feasible bases and the simplex identity), but
  not §§7–8 (equality).
* OpenAI Lean formalization scope note `lean/docs/087.md` (same repository). It lists the symmetric
  inequality and its equality case as formalized, and lists the nonsymmetric functional versions as
  not included.
* R. Karasev, "Mahler's conjecture for some hyperplane sections," Israel J. Math. 241 (2021)
  795–815, arXiv:1902.08971 (hyperplane sections of ℓ_p balls, which covers the m = d+1 case of Claim 3).
* J. Bourgain, V. D. Milman, Invent. Math. 88 (1987); G. Kuperberg, GAFA 18 (2008); H. Iriyeh,
  M. Shibata, Duke Math. J. 169 (2020) (as in the problem file).
* **Novelty check.** I searched the web for "Mahler conjecture OpenAI proof verification Lean" and
  for the Karasev paper. The community follow-up index cited by the codex attempt did not load (TLS
  error). I found no independent replay of the OAI Mahler formalization. I also found no
  argument-principle proof of the m = d+1 feasibility bound. I read only part of the post-September-2026
  literature, so Claim 3's novelty is "not found", not "certainly new".
* **Outdated problem-file text.** The "Unrefereed claim (late 2026)" bullet should give the date
  (Sept. 22, 2026), the title of [O], and the formal-proof declaration names. It should also note
  that equality is claimed exactly for linear Hanner bodies, and that companion OpenAI papers claim
  the nonsymmetric conjecture and a symplectic (Gromov width 4 for K×K°) route.
