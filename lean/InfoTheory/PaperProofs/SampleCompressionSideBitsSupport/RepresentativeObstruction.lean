import InfoTheory.Core.Entropy
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.Schemes
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Algebra.Order.Floor.Semiring

/-! Exact VC dimension, zero-side-bits compression, and first-representative
obstruction for the class in Theorem 3. -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

open Finset
open scoped BigOperators

/-- The positive supports of the concepts in Theorem 3. -/
def ObstructionFamily (X : Type*) [DecidableEq X] [Fintype X] (d : ℕ) :
    Finset (Finset X) :=
  insert ∅ ((univ : Finset X).powersetCard d)

def indicator {X : Type*} [DecidableEq X] (A : Finset X) (x : X) : Bool :=
  decide (x ∈ A)

/-- The binary concepts corresponding to those supports. -/
def ObstructionClass (X : Type*) [DecidableEq X] [Fintype X] (d : ℕ) :
    Set (X → Bool) :=
  indicator '' (↑(ObstructionFamily X d) : Set (Finset X))

private theorem mem_obstructionFamily {X : Type*} [DecidableEq X] [Fintype X] {d : ℕ}
    {A : Finset X} : A ∈ ObstructionFamily X d ↔ A = ∅ ∨ A.card = d := by
  simp [ObstructionFamily]

private theorem obstruction_vcDim {X : Type*} [DecidableEq X] [Fintype X] {d : ℕ}
    (hd : 2 * d ≤ Fintype.card X) : (ObstructionFamily X d).vcDim = d := by
  apply le_antisymm
  · unfold Finset.vcDim
    apply Finset.sup_le
    intro S hS
    obtain ⟨A, hA, hSA⟩ := (Finset.mem_shatterer.mp hS).exists_superset
    rcases mem_obstructionFamily.mp hA with rfl | hA
    · exact (Finset.card_le_card hSA).trans (by simp)
    · exact hA ▸ Finset.card_le_card hSA
  · obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset X))
      (show d ≤ (univ : Finset X).card by simp; omega)
    have hsh : (ObstructionFamily X d).Shatters S := by
      intro T hTS
      have hsize : d - T.card ≤ ((univ : Finset X) \ S).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS]
        omega
      obtain ⟨E, hE, hEc⟩ := Finset.exists_subset_card_eq hsize
      have hdisj : Disjoint S E := by
        rw [Finset.disjoint_left]
        intro x hxS hxE
        exact (Finset.mem_sdiff.mp (hE hxE)).2 hxS
      have hdTE : Disjoint T E := hdisj.mono_left hTS
      have htcard : T.card ≤ d := hS ▸ Finset.card_le_card hTS
      refine ⟨T ∪ E, mem_obstructionFamily.mpr (Or.inr ?_), ?_⟩
      · rw [Finset.card_union_of_disjoint hdTE, hEc]
        omega
      · rw [Finset.inter_union_distrib_left, Finset.inter_eq_right.mpr hTS,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.union_empty]
    exact hS ▸ hsh.card_le_vcDim

private theorem obstruction_compression (X : Type*) [DecidableEq X] [Fintype X] (d : ℕ) :
    AdmitsCompression (ObstructionClass X d) d 0 := by
  classical
  refine ⟨fun T _ => indicator T.1.points, ?_⟩
  intro S hS
  obtain ⟨c, hc, hmatch⟩ := hS
  obtain ⟨A, hA, rfl⟩ := hc
  let P := S.points.filter (fun x => ∃ hx : x ∈ S.points, S.label ⟨x, hx⟩ = true)
  have hPS : P ⊆ S.points := Finset.filter_subset _ _
  have hPmem (x : S.points) : x.val ∈ P ↔ S.label x = true := by
    simp [P, x.2]
  have hPA : P ⊆ A := by
    intro x hx
    have hp := (hPmem ⟨x, hPS hx⟩).mp hx
    rw [← hmatch ⟨x, hPS hx⟩] at hp
    simpa [indicator] using hp
  have hPc : P.card ≤ d := by
    refine (Finset.card_le_card hPA).trans ?_
    rcases mem_obstructionFamily.mp hA with rfl | hcard
    · simp
    · exact hcard.le
  let T : Sample X := ⟨P, fun _ => true⟩
  refine ⟨⟨T, hPc⟩, ⟨0, by simp⟩, ⟨hPS, ?_⟩, ?_⟩
  · intro x
    exact ((hPmem ⟨x, hPS x.2⟩).mp x.2).symm
  · intro x
    change decide (x.val ∈ P) = S.label x
    exact Bool.eq_iff_iff.mpr (by simpa using hPmem x)

/-- The all-zero concept of the family. -/
def zeroConcept (X : Type*) [DecidableEq X] [Fintype X] (d : ℕ) :
    ↥(ObstructionFamily X d) :=
  ⟨∅, mem_obstructionFamily.mpr (Or.inl rfl)⟩

/-- A concept is a first representative precisely when it is least among
the concepts with the same trace on the seed set. -/
def FirstRepresentative {X : Type*} [DecidableEq X] [Fintype X] {d : ℕ}
    (order : LinearOrder ↥(ObstructionFamily X d)) (W : Finset X)
    (c : ↥(ObstructionFamily X d)) : Prop :=
  ∀ a : ↥(ObstructionFamily X d), a.val ∩ W = c.val ∩ W → order.le c a

open Classical in
/-- Probability mass of an event under a finite law. -/
noncomputable def eventMass {A : Type*} [Fintype A] (q : ProbDist A) (event : A → Prop) : ℝ :=
  ∑ a, if event a then q.pmf a else 0

private theorem eventMass_mono {A : Type*} [Fintype A] (q : ProbDist A) {E F : A → Prop}
    (h : ∀ a, E a → F a) : eventMass q E ≤ eventMass q F := by
  classical
  unfold eventMass
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : E a
  · simp [ha, h a ha]
  · by_cases hf : F a
    · simpa [ha, hf] using q.nonneg a
    · simp [ha, hf]

private theorem first_ne_zero {X : Type*} [DecidableEq X] [Fintype X] {d : ℕ}
    (hd : 0 < d) (order : LinearOrder ↥(ObstructionFamily X d))
    (last : ∀ a, order.le a (zeroConcept X d)) {W : Finset X}
    (hW : W.card ≤ Fintype.card X - d) (c : ↥(ObstructionFamily X d))
    (hc : FirstRepresentative order W c) (hn : d ≤ Fintype.card X) : c.val ≠ ∅ := by
  have hsize : d ≤ ((univ : Finset X) \ W).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ]
    omega
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hsize
  let a : ↥(ObstructionFamily X d) := ⟨A, mem_obstructionFamily.mpr (Or.inr hAc)⟩
  intro hcz
  have hce : c = zeroConcept X d := Subtype.ext hcz
  have ht : A ∩ W = ∅ := by
    apply Finset.disjoint_iff_inter_eq_empty.mp
    rw [Finset.disjoint_left]
    intro x hxA hxW
    exact (Finset.mem_sdiff.mp (hA hxA)).2 hxW
  have hac : order.le c a := hc a (by simpa [a, hcz] using ht)
  have he : a = c := order.le_antisymm a c (hce.symm ▸ last a) hac
  have hempty : A = ∅ := (congrArg Subtype.val he).trans hcz
  simp [hempty] at hAc
  omega

private theorem sum_pointwise {X : Type*} [DecidableEq X] [Fintype X] {d : ℕ}
    (q : ProbDist ↥(ObstructionFamily X d)) :
    (∑ x : X, eventMass q (fun c => x ∈ c.val)) =
      (d : ℝ) * eventMass q (fun c => c.val ≠ ∅) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  have hfilter : Finset.univ.filter (fun x => x ∈ c.val) = c.val := by
    ext x
    simp
  have hs : (∑ x : X, @ite ℝ (x ∈ c.val) (Classical.propDecidable _) (q.pmf c) 0) =
      ∑ x ∈ c.val, q.pmf c := by
    conv_rhs => rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ c.val <;> simp [hx]
  rw [hs, Finset.sum_const, nsmul_eq_mul]
  rcases mem_obstructionFamily.mp c.2 with h | h
  · simp [h]
  · by_cases hz : c.val = ∅
    · simp [hz]
    · simp [h, hz]

/-- The domain size in the first-representative obstruction. -/
noncomputable def obstructionSize (d : ℕ) (δ : ℝ) : ℕ := ⌊(d : ℝ) / (8 * δ)⌋₊

/-- All three clauses of Theorem 3, on the finite concept family and its actual
probability laws. The sample in clauses (b) and (c) labels the full domain zero. -/
theorem first_representative_termination_obstruction (d : ℕ) (δ : ℝ)
    (hd : 1 ≤ d) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16) :
    let N := obstructionSize d δ
    let X := Fin N
    2 * d ≤ N ∧
      (ObstructionFamily X d).vcDim = d ∧ AdmitsCompression (ObstructionClass X d) d 0 ∧
      ∀ (order : LinearOrder ↥(ObstructionFamily X d))
        (_last : ∀ a, order.le a (zeroConcept X d)) (W : Finset X)
        (q : ProbDist ↥(ObstructionFamily X d))
        (_pointwise : ∀ x : X, eventMass q (fun c => x ∈ c.val) ≤ δ),
        (W.card ≤ N - d → eventMass q (FirstRepresentative order W) ≤ 1 / 8) ∧
        (1 / 8 < eventMass q (FirstRepresentative order W) →
          N - d + 1 ≤ W.card ∧ (d : ℝ) / (16 * δ) < (W.card : ℝ)) := by
  dsimp only
  let N := obstructionSize d δ
  let X := Fin N
  have h8 : 0 < 8 * δ := by positivity
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hN : 2 * d ≤ N := by
    apply Nat.le_floor
    push_cast
    apply (le_div_iff₀ h8).mpr
    nlinarith only [mul_nonneg hdpos.le (show 0 ≤ 1 - 16 * δ by linarith)]
  have hn : 0 ≤ (d : ℝ) / (8 * δ) := by positivity
  have hNle : (N : ℝ) ≤ (d : ℝ) / (8 * δ) := Nat.floor_le hn
  have hNlt : (d : ℝ) / (8 * δ) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdX : 2 * d ≤ Fintype.card X := by simpa [X] using hN
  refine ⟨hN, obstruction_vcDim hdX, obstruction_compression X d, ?_⟩
  intro order hlast W q hpoint
  have hmass : eventMass q (fun c => c.val ≠ ∅) ≤ 1 / 8 := by
    have hsum : (∑ x : X, eventMass q (fun c => x ∈ c.val)) ≤ (N : ℝ) * δ := by
      calc
        _ ≤ ∑ _x : X, δ := Finset.sum_le_sum fun x _ => hpoint x
        _ = _ := by simp [X]
    rw [sum_pointwise] at hsum
    have hb := (le_div_iff₀ h8).mp hNle
    apply (mul_le_mul_iff_right₀ hdpos).mp
    nlinarith only [hsum, hb]
  have hbound : W.card ≤ N - d → eventMass q (FirstRepresentative order W) ≤ 1 / 8 := by
    intro hW
    refine (eventMass_mono q ?_).trans hmass
    intro c hc
    apply first_ne_zero (by omega) order hlast _ c hc (hdX.trans' (by omega))
    simpa [X] using hW
  refine ⟨hbound, fun hmass' => ?_⟩
  have hw : N - d + 1 ≤ W.card := by
    by_contra! h
    exact (not_lt_of_ge (hbound (by omega))) hmass'
  have hdN : d ≤ N := by omega
  have hw' : (N : ℝ) - (d : ℝ) + 1 ≤ (W.card : ℝ) := by
    rw [← Nat.cast_sub hdN, ← Nat.cast_one, ← Nat.cast_add]
    exact_mod_cast hw
  have hcomp : (d : ℝ) ≤ (d : ℝ) / (16 * δ) := by
    apply (le_div_iff₀ (by positivity : 0 < 16 * δ)).mpr
    nlinarith only [mul_nonneg hdpos.le (show 0 ≤ 1 - 16 * δ by linarith)]
  have heq : (d : ℝ) / (8 * δ) = 2 * ((d : ℝ) / (16 * δ)) := by ring
  exact ⟨hw, by linarith only [hNlt, hw', hcomp, heq]⟩

end InfoTheory.PaperProofs.SampleCompressionSideBits
