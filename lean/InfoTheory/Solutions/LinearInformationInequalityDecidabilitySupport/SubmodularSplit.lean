import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Splitting a nonnegative demand between two submodular capacities

This is the splitting step in the two-negative-set fragment of the linear information
inequality problem. The capacities can be nonmonotone. The scalar type allows both
real and integer weights.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.LinearInformationInequalityDecidabilitySupport

variable {α R : Type*} [DecidableEq α] [CommRing R]

private def charge (i : α) (a : R) (S : Finset α) : R :=
  if i ∈ S then a else 0

private theorem sum_single_coordinate (i : α) (a : R) (S : Finset α) :
    (∑ j ∈ S, if j = i then a else 0) = charge i a S :=
  Finset.sum_ite_eq' S i (fun _ => a)

variable [LinearOrder R] [IsStrictOrderedRing R]

private def IsSubmodular (F : Finset α → R) : Prop :=
  ∀ A B, F (A ∪ B) + F (A ∩ B) ≤ F A + F B

private theorem submodular_sub_charge {F : Finset α → R} (hF : IsSubmodular F)
    (i : α) (a : R) : IsSubmodular (fun S => F S - charge i a S) := by
  intro A B
  have h := hF A B
  by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;>
    simp [charge, hiA, hiB] <;> linarith only [h]

/-- Uncrossing opposite orientations counts both old intersections and one extra copy of i. -/
private theorem uncross_demand (d : α → R) (hd : ∀ j, 0 ≤ d j)
    {i : α} {A B D E : Finset α}
    (hiA : i ∈ A) (hiB : i ∉ B) (hiD : i ∉ D) (hiE : i ∈ E) :
    (∑ j ∈ A ∩ B, d j) + (∑ j ∈ D ∩ E, d j) + d i ≤
      (∑ j ∈ (A ∪ D) ∩ (B ∪ E), d j) + (∑ j ∈ (A ∩ D) ∩ (B ∩ E), d j) := by
  have hi : i ∉ (A ∩ B) ∪ (D ∩ E) := by simp [hiB, hiD]
  have hsub : insert i ((A ∩ B) ∪ (D ∩ E)) ⊆ (A ∪ D) ∩ (B ∪ E) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter] at hj ⊢
    rcases hj with rfl | hj
    · exact ⟨Or.inl hiA, Or.inr hiE⟩
    · tauto
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := d) hsub (fun j _ _ => hd j)
  rw [Finset.sum_insert hi] at hle
  have hinter : (A ∩ B) ∩ (D ∩ E) = (A ∩ D) ∩ (B ∩ E) := by
    ext j
    simp only [Finset.mem_inter]
    tauto
  have hadd := Finset.sum_union_inter (s₁ := A ∩ B) (s₂ := D ∩ E) (f := d)
  rw [hinter] at hadd
  linarith only [hle, hadd]

variable [Fintype α]

/-- Choose a feasible split for one coordinate, leaving the pairwise bound on residual demand. -/
private theorem split_coordinate (F G : Finset α → R) (d : α → R) (i : α)
    (hF : IsSubmodular F) (hG : IsSubmodular G) (hd : ∀ j, 0 ≤ d j)
    (hbound : ∀ A B, (∑ j ∈ A ∩ B, d j) ≤ F A + G B) :
    ∃ a b : R, 0 ≤ a ∧ 0 ≤ b ∧ a + b = d i ∧
      ∀ A B, (∑ j ∈ A ∩ B, d j) - charge i (d i) (A ∩ B) ≤
        (F A - charge i a A) + (G B - charge i b B) := by
  let slack : Finset α × Finset α → R :=
    fun X => F X.1 + G X.2 - ∑ j ∈ X.1 ∩ X.2, d j
  let left : Set (Finset α × Finset α) := {X | i ∈ X.1 ∧ i ∉ X.2}
  let right : Set (Finset α × Finset α) := {X | i ∉ X.1 ∧ i ∈ X.2}
  obtain ⟨⟨A, B⟩, hAB, hp⟩ := Set.exists_min_image left slack (Set.toFinite left)
    ⟨({i}, ∅), by simp [left]⟩
  obtain ⟨⟨D, E⟩, hDE, hq⟩ := Set.exists_min_image right slack (Set.toFinite right)
    ⟨(∅, {i}), by simp [right]⟩
  change i ∈ A ∧ i ∉ B at hAB
  change i ∉ D ∧ i ∈ E at hDE
  let p := slack (A, B)
  let q := slack (D, E)
  have hp0 : 0 ≤ p := sub_nonneg.mpr (hbound A B)
  have hq0 : 0 ≤ q := sub_nonneg.mpr (hbound D E)
  have hpq : d i ≤ p + q := by
    have hd' := uncross_demand d hd hAB.1 hAB.2 hDE.1 hDE.2
    have h1 := hbound (A ∪ D) (B ∪ E)
    have h2 := hbound (A ∩ D) (B ∩ E)
    dsimp [p, q, slack]
    linarith only [hd', h1, h2, hF A D, hG B E]
  let a := min p (d i)
  let b := d i - a
  have ha0 : 0 ≤ a := le_min hp0 (hd i)
  have ha : a ≤ p := min_le_left _ _
  have hb0 : 0 ≤ b := sub_nonneg.mpr (min_le_right _ _)
  have hab : a + b = d i := by dsimp [b]; abel
  have hb : b ≤ q := by
    rcases le_total p (d i) with h | h
    · dsimp [b, a]
      rw [min_eq_left h]
      linarith only [hpq]
    · dsimp [b, a]
      rwa [min_eq_right h, sub_self]
  refine ⟨a, b, ha0, hb0, hab, ?_⟩
  intro S T
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T
  · simp [charge, hiS, hiT]
    linarith only [hbound S T, hab]
  · have h := hp (S, T) (show (S, T) ∈ left from ⟨hiS, hiT⟩)
    change p ≤ F S + G T - ∑ j ∈ S ∩ T, d j at h
    simp [charge, hiS, hiT]
    linarith only [h, ha]
  · have h := hq (S, T) (show (S, T) ∈ right from ⟨hiS, hiT⟩)
    change q ≤ F S + G T - ∑ j ∈ S ∩ T, d j at h
    simp [charge, hiS, hiT]
    linarith only [h, hb]
  · simpa [charge, hiS, hiT] using hbound S T

private theorem split_supported (K : Finset α) (F G : Finset α → R) (d : α → R)
    (hF : IsSubmodular F) (hG : IsSubmodular G) (hF0 : F ∅ = 0) (hG0 : G ∅ = 0)
    (hd : ∀ j, 0 ≤ d j) (hsupp : ∀ j ∉ K, d j = 0)
    (hbound : ∀ A B, (∑ j ∈ A ∩ B, d j) ≤ F A + G B) :
    ∃ u v : α → R, (∀ j, 0 ≤ u j ∧ 0 ≤ v j ∧ u j + v j = d j) ∧
      (∀ S, (∑ j ∈ S, u j) ≤ F S) ∧ (∀ S, (∑ j ∈ S, v j) ≤ G S) := by
  induction K using Finset.induction_on generalizing F G d with
  | empty =>
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · intro j
      simp [hsupp j (Finset.notMem_empty j)]
    · intro S
      simpa [hG0] using hbound S ∅
    · intro S
      simpa [hF0] using hbound ∅ S
  | @insert i K hi ih =>
    obtain ⟨a, b, ha, hb, hab, hres⟩ := split_coordinate F G d i hF hG hd hbound
    let d' : α → R := fun j => if j = i then 0 else d j
    let F' := fun S => F S - charge i a S
    let G' := fun S => G S - charge i b S
    have hd' : ∀ j, 0 ≤ d' j := by
      intro j
      by_cases hji : j = i <;> simp [d', hji, hd j]
    have hsupp' : ∀ j ∉ K, d' j = 0 := by
      intro j hj
      by_cases hji : j = i
      · simp [d', hji]
      · simp [d', hji, hsupp j (by simp [hji, hj])]
    have hsum (S : Finset α) : (∑ j ∈ S, d' j) =
        (∑ j ∈ S, d j) - charge i (d i) S := by
      rw [← sum_single_coordinate, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hji : j = i <;> simp [d', hji]
    have hbound' : ∀ A B, (∑ j ∈ A ∩ B, d' j) ≤ F' A + G' B := by
      intro A B
      rw [hsum]
      exact hres A B
    obtain ⟨u, v, huv, hu, hv⟩ :=
      ih F' G' d' (submodular_sub_charge hF i a) (submodular_sub_charge hG i b)
        (by simp [F', charge, hF0]) (by simp [G', charge, hG0]) hd' hsupp' hbound'
    refine ⟨fun j => u j + if j = i then a else 0,
      fun j => v j + if j = i then b else 0, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨hu0, hv0, hsplit⟩ := huv j
      by_cases hji : j = i
      · subst j
        simp [d'] at hsplit
        simp only [eq_self, ite_true]
        exact ⟨add_nonneg hu0 ha, add_nonneg hv0 hb, by linarith only [hsplit, hab]⟩
      · simpa [d', hji] using huv j
    · intro S
      rw [Finset.sum_add_distrib, sum_single_coordinate]
      exact le_of_le_of_eq (add_le_add_left (hu S) _) (sub_add_cancel _ _)
    · intro S
      rw [Finset.sum_add_distrib, sum_single_coordinate]
      exact le_of_le_of_eq (add_le_add_left (hv S) _) (sub_add_cancel _ _)

/-- A nonnegative demand vector splits under two normalized submodular set functions if
every pair of sets has enough combined capacity for the demand on its intersection. -/
theorem exists_submodular_demand_split (F G : Finset α → R) (d : α → R)
    (hF : ∀ A B, F (A ∪ B) + F (A ∩ B) ≤ F A + F B)
    (hG : ∀ A B, G (A ∪ B) + G (A ∩ B) ≤ G A + G B)
    (hF0 : F ∅ = 0) (hG0 : G ∅ = 0) (hd : ∀ j, 0 ≤ d j)
    (hbound : ∀ A B, (∑ j ∈ A ∩ B, d j) ≤ F A + G B) :
    ∃ u v : α → R, (∀ j, 0 ≤ u j ∧ 0 ≤ v j ∧ u j + v j = d j) ∧
      (∀ S, (∑ j ∈ S, u j) ≤ F S) ∧ (∀ S, (∑ j ∈ S, v j) ≤ G S) :=
  split_supported Finset.univ F G d hF hG hF0 hG0 hd
    (fun j hj => (hj (Finset.mem_univ j)).elim) hbound

run_cmd do
  let result := ``exists_submodular_demand_split
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.LinearInformationInequalityDecidabilitySupport
