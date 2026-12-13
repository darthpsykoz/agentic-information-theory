import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite core of the two-point converse for coded trace reconstruction

Let `W : X → Y → ℝ≥0` be a finite channel (rows are probability vectors).  We prove the three
finite facts used by the two-point converse in
`attempts/coded-trace-reconstruction/2026-12-12-claude-opus-5-5-two-point-converse.md`:

* `code_success_le_map`: for every deterministic decoder `D : Y → X` and every code `C`,
  the summed correct-decoding mass over `C` is at most the MAP mass `∑ y, sup_x W x y`;
* `map_mass_garble`: revealing more (here: block boundaries) cannot decrease the MAP mass;
* `map_mass_pi`: the MAP mass of `m` independent uses (block-revealed experiment) is the
  `m`-th power of the single-use MAP mass;
* `map_mass_two_point`: for two distinct inputs `x₀ ≠ y₀`,
  `∑ y, sup_x W x y + 2 ≤ |X| + ∑ y, max (W x₀ y) (W y₀ y)`,
  i.e. the uniform-prior MAP success is at most `1 - |X|⁻¹ (1 - TV(W x₀, W y₀))`.

The channel is arbitrary; for the deletion channel take `X = {0,1}^k`, `Y` = the `T`-tuples of
traces.  Randomized decoders are mixtures of deterministic ones and are covered by linearity.
-/

open scoped NNReal BigOperators

namespace InfoTheory.PaperProofs.CodedTraceTwoPoint

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- MAP mass `∑_y max_x W(y|x)`; uniform-prior optimal success is this divided by `|X|`. -/
noncomputable def mapMass (W : X → Y → ℝ≥0) : ℝ≥0 :=
  ∑ y, Finset.univ.sup fun x => W x y

/-- Any deterministic decoder restricted to any code collects at most the MAP mass. -/
theorem code_success_le_map [DecidableEq X] (W : X → Y → ℝ≥0) (D : Y → X) (C : Finset X) :
    ∑ c ∈ C, ∑ y ∈ Finset.univ.filter (fun y => D y = c), W c y ≤ mapMass W := by
  classical
  have h1 : ∑ c ∈ C, ∑ y ∈ Finset.univ.filter (fun y => D y = c), W c y
      = ∑ y ∈ Finset.univ.filter (fun y => D y ∈ C), W (D y) y := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun y => D y ∈ C))
      (t := C) (g := D) (fun y hy => (Finset.mem_filter.mp hy).2)]
    refine Finset.sum_congr rfl fun c hc => ?_
    have : Finset.univ.filter (fun y => D y = c)
        = (Finset.univ.filter (fun y => D y ∈ C)).filter (fun y => D y = c) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro rfl; exact ⟨hc, rfl⟩
      · exact fun h => h.2
    rw [this]
    exact Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
  rw [h1, mapMass]
  calc ∑ y ∈ Finset.univ.filter (fun y => D y ∈ C), W (D y) y
      ≤ ∑ y, W (D y) y := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ ∑ y, Finset.univ.sup fun x => W x y :=
        Finset.sum_le_sum fun y _ => Finset.le_sup (f := fun x => W x y) (Finset.mem_univ _)

/-- Garbling (data processing for the MAP mass): if the observation is a deterministic function
`g` of a richer observation, the MAP mass can only decrease.  Used with `g` = concatenation of
the per-block traces, i.e. revealing block boundaries can only help the decoder. -/
theorem map_mass_garble {Z : Type*} [Fintype Z] [DecidableEq Z] (W : X → Y → ℝ≥0) (g : Y → Z) :
    mapMass (fun x z => ∑ y ∈ Finset.univ.filter (fun y => g y = z), W x y) ≤ mapMass W := by
  classical
  unfold mapMass
  calc ∑ z, (Finset.univ.sup fun x => ∑ y ∈ Finset.univ.filter (fun y => g y = z), W x y)
      ≤ ∑ z, ∑ y ∈ Finset.univ.filter (fun y => g y = z), Finset.univ.sup fun x => W x y := by
        refine Finset.sum_le_sum fun z _ => Finset.sup_le fun x _ => ?_
        exact Finset.sum_le_sum fun y _ =>
          Finset.le_sup (f := fun x => W x y) (Finset.mem_univ x)
    _ = ∑ y, Finset.univ.sup fun x => W x y :=
        Finset.sum_fiberwise Finset.univ g (fun y => Finset.univ.sup fun x => W x y)

omit [Fintype Y] in
/-- Pointwise: the max over a product of independent uses is the product of the maxima. -/
theorem sup_pi_prod [Nonempty X] {m : ℕ} (W : X → Y → ℝ≥0) (y : Fin m → Y) :
    (Finset.univ.sup fun x : Fin m → X => ∏ i, W (x i) (y i))
      = ∏ i, Finset.univ.sup fun x => W x (y i) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun x _ => ?_
    exact Finset.prod_le_prod fun i _ =>
      Finset.le_sup (f := fun x => W x (y i)) (Finset.mem_univ (x i))
  · have hex : ∀ i, ∃ a ∈ (Finset.univ : Finset X),
        (Finset.univ.sup fun x => W x (y i)) = W a (y i) := fun i =>
      Finset.exists_mem_eq_sup _ Finset.univ_nonempty _
    choose a _ ha using hex
    calc ∏ i, (Finset.univ.sup fun x => W x (y i)) = ∏ i, W (a i) (y i) :=
          Finset.prod_congr rfl fun i _ => ha i
      _ ≤ Finset.univ.sup fun x : Fin m → X => ∏ i, W (x i) (y i) :=
          Finset.le_sup (f := fun x : Fin m → X => ∏ i, W (x i) (y i)) (Finset.mem_univ a)

/-- Block-revealed experiment: the MAP mass of `m` independent uses is the `m`-th power. -/
theorem map_mass_pi [Nonempty X] [DecidableEq Y] (m : ℕ) (W : X → Y → ℝ≥0) :
    mapMass (fun (x : Fin m → X) (y : Fin m → Y) => ∏ i, W (x i) (y i)) = mapMass W ^ m := by
  classical
  unfold mapMass
  simp_rw [sup_pi_prod]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (y : Y) => Finset.univ.sup fun x => W x y)]
  simp [Finset.prod_const]

/-- Two-point bound on the MAP mass: `mapMass W + 2 ≤ |X| + ∑_y max(W x₀ y, W y₀ y)`. -/
theorem map_mass_two_point [DecidableEq X] (W : X → Y → ℝ≥0) (hW : ∀ x, ∑ y, W x y = 1)
    {x₀ y₀ : X} (hne : x₀ ≠ y₀) :
    mapMass W + 2 ≤ (Fintype.card X : ℝ≥0) + ∑ y, max (W x₀ y) (W y₀ y) := by
  classical
  set S : Finset X := Finset.univ \ {x₀, y₀}
  have hpt : ∀ y, (Finset.univ.sup fun x => W x y) ≤ ∑ x ∈ S, W x y + max (W x₀ y) (W y₀ y) := by
    intro y
    refine Finset.sup_le fun x _ => ?_
    by_cases hx : x = x₀ ∨ x = y₀
    · rcases hx with rfl | rfl
      · exact le_add_left (le_max_left _ _)
      · exact le_add_left (le_max_right _ _)
    · have hxS : x ∈ S := by
        simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
          Finset.mem_singleton, true_and]
        exact hx
      exact le_add_right (Finset.single_le_sum (f := fun x => W x y)
        (fun _ _ => by positivity) hxS)
  have hsum : mapMass W ≤ (S.card : ℝ≥0) + ∑ y, max (W x₀ y) (W y₀ y) := by
    unfold mapMass
    calc ∑ y, (Finset.univ.sup fun x => W x y)
        ≤ ∑ y, (∑ x ∈ S, W x y + max (W x₀ y) (W y₀ y)) := Finset.sum_le_sum fun y _ => hpt y
      _ = ∑ x ∈ S, ∑ y, W x y + ∑ y, max (W x₀ y) (W y₀ y) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
      _ = (S.card : ℝ≥0) + ∑ y, max (W x₀ y) (W y₀ y) := by
          simp [hW]
  have hcard : S.card + 2 = Fintype.card X := by
    have hsub : ({x₀, y₀} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
    have h2 : ({x₀, y₀} : Finset X).card = 2 := Finset.card_pair hne
    simp only [S, Finset.card_sdiff_of_subset hsub, h2, Finset.card_univ]
    have : 2 ≤ Fintype.card X := by
      rw [← h2]; exact Finset.card_le_univ _
    omega
  calc mapMass W + 2 ≤ (S.card : ℝ≥0) + ∑ y, max (W x₀ y) (W y₀ y) + 2 := by gcongr
    _ = ((S.card + 2 : ℕ) : ℝ≥0) + ∑ y, max (W x₀ y) (W y₀ y) := by push_cast; ring
    _ = (Fintype.card X : ℝ≥0) + ∑ y, max (W x₀ y) (W y₀ y) := by rw [hcard]

run_cmd do
  for result in #[``code_success_le_map, ``map_mass_garble, ``sup_pi_prod, ``map_mass_pi, ``map_mass_two_point] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CodedTraceTwoPoint
