import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Dimension
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The signed vertex-star checks for a direct sum of `K₄` cycle spaces. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

variable (F : Type*) [Field F] (c : ℕ)

private def k4Coordinate (b : Fin c) : Fin 6 → ((Fin c × Fin 3 → F) →ₗ[F] F) :=
  let a : (Fin c × Fin 3 → F) →ₗ[F] F := LinearMap.proj (b, 0)
  let d : (Fin c × Fin 3 → F) →ₗ[F] F := LinearMap.proj (b, 1)
  let e : (Fin c × Fin 3 → F) →ₗ[F] F := LinearMap.proj (b, 2)
  ![a, d, -a - d, e, a - e, d + e]

private def k4Encoder : (Fin c × Fin 3 → F) →ₗ[F] (Fin c × Fin 6 → F) :=
  LinearMap.pi (fun p => k4Coordinate F c p.1 p.2)

/-- A direct sum of signed `K₄` cycle-space blocks. In each block the
coordinates are the edges `01, 02, 03, 12, 13, 23`, in that order. -/
def k4Code : Submodule F (Fin c × Fin 6 → F) := (k4Encoder F c).range

private theorem k4Encoder_injective : Function.Injective (k4Encoder F c) := by
  intro x y h
  funext p
  obtain ⟨b, j⟩ := p
  fin_cases j
  · exact congrFun h (b, 0)
  · exact congrFun h (b, 1)
  · exact congrFun h (b, 3)

/-- The cycle-space blocks achieve dimension three per six coordinates. -/
theorem finrank_k4Code : Module.finrank F (k4Code F c) = 3 * c := by
  rw [k4Code, LinearMap.finrank_range_of_inj (k4Encoder_injective F c), Module.finrank_pi]
  simp [Nat.mul_comm]

private def starCheck (b : Fin c) : Fin 4 → Module.Dual F (Fin c × Fin 6 → F) :=
  let e (j : Fin 6) : Module.Dual F (Fin c × Fin 6 → F) := LinearMap.proj (b, j)
  ![e 0 + e 1 + e 2, -e 0 + e 3 + e 4, -e 1 - e 3 + e 5, -e 2 - e 4 - e 5]

private def starEdges : Fin 4 → Finset (Fin 6) :=
  ![{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 4, 5}]

private def blockEmbedding (b : Fin c) : Fin 6 ↪ Fin c × Fin 6 :=
  ⟨fun j => (b, j), fun _ _ h => congrArg Prod.snd h⟩

private theorem mem_map_block (b d : Fin c) (j : Fin 6) (s : Finset (Fin 6)) :
    (d, j) ∈ s.map (blockEmbedding c b) ↔ b = d ∧ j ∈ s := by
  constructor
  · intro hp
    obtain ⟨k, hk, heq⟩ := Finset.mem_map.mp hp
    change (b, k) = (d, j) at heq
    obtain ⟨he, rfl⟩ := Prod.mk.inj heq
    exact ⟨he, hk⟩
  · rintro ⟨rfl, hj⟩
    exact Finset.mem_map.mpr ⟨j, hj, rfl⟩

private theorem starCheck_mem_dual (b : Fin c) (v : Fin 4) :
    starCheck F c b v ∈ (k4Code F c).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  fin_cases v <;> simp [starCheck, k4Encoder, k4Coordinate]
  ring

private theorem starCheck_support (b : Fin c) (v : Fin 4) :
    checkSupport (starCheck F c b v) = (starEdges v).map (blockEmbedding c b) := by
  classical
  ext p
  obtain ⟨d, j⟩ := p
  rw [mem_map_block, mem_checkSupport]
  by_cases h : b = d
  · subst d
    fin_cases v <;> fin_cases j <;>
      simp [starCheck, starEdges, checkCoeff, Prod.mk.injEq]
  · fin_cases v <;>
      simp [starCheck, checkCoeff, Prod.mk.injEq, h]

private theorem starCheck_short (b : Fin c) (v : Fin 4) :
    starCheck F c b v ∈ shortChecks (k4Code F c) 2 := by
  refine ⟨starCheck_mem_dual F c b v, ?_⟩
  rw [starCheck_support, Finset.card_map]
  fin_cases v <;> decide

private def leftEnd : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
private def rightEnd : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

private theorem star_intersection (j : Fin 6) :
    j ∈ starEdges (leftEnd j) ∧ j ∈ starEdges (rightEnd j) ∧
      ∀ k, k ∈ starEdges (leftEnd j) → k ∈ starEdges (rightEnd j) → k = j := by
  fin_cases j <;> decide

/-- The two vertex stars of each edge provide disjoint locality-two repairs. -/
theorem hasTwoRepairs_k4Code : HasTwoRepairs (k4Code F c) 2 := by
  intro i
  obtain ⟨b, j⟩ := i
  obtain ⟨hl, hr, hint⟩ := star_intersection j
  refine ⟨starCheck F c b (leftEnd j), starCheck F c b (rightEnd j),
    starCheck_short F c b (leftEnd j), starCheck_short F c b (rightEnd j), ?_, ?_, ?_⟩
  · rw [starCheck_support]
    exact Finset.mem_map.mpr ⟨j, hl, rfl⟩
  · rw [starCheck_support]
    exact Finset.mem_map.mpr ⟨j, hr, rfl⟩
  · intro p hp hq
    rw [starCheck_support] at hp hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hp
    have hkr := (Finset.mem_map' _).mp hq
    rw [hint k hk hkr]
    rfl

/-- Any nonempty direct sum contains a weight-three word. Combined with
`three_le_weight_of_nonzero`, this gives minimum distance three for these codes. -/
theorem exists_weight_three_k4Code (hc : 0 < c) :
    ∃ x ∈ k4Code F c, (wordSupport x).card = 3 := by
  classical
  let b : Fin c := ⟨0, hc⟩
  let a : Fin c × Fin 3 → F := Pi.single (b, 0) 1
  refine ⟨k4Encoder F c a, ⟨a, rfl⟩, ?_⟩
  have hs : wordSupport (k4Encoder F c a) =
      ({0, 2, 4} : Finset (Fin 6)).map (blockEmbedding c b) := by
    ext p
    obtain ⟨d, j⟩ := p
    rw [mem_map_block, mem_wordSupport]
    by_cases h : b = d
    · subst d
      fin_cases j <;> simp [a, k4Encoder, k4Coordinate, Prod.mk.injEq]
    · fin_cases j <;> simp [a, k4Encoder, k4Coordinate, Prod.mk.injEq, h]
  rw [hs, Finset.card_map]
  decide

/-- At length `6c`, a locality-two, availability-two code attains dimension `3c`.
Together with `twice_dimension_le_length`, this is the sharp dimension at that length. -/
theorem exists_optimal_dimension_length_six_mul (n : ℕ) (hn : 6 ∣ n) :
    ∃ (I : Type) (_ : Fintype I) (C : Submodule F (I → F)),
      Fintype.card I = n ∧ HasTwoRepairs C 2 ∧ Module.finrank F C = n / 2 := by
  obtain ⟨blocks, rfl⟩ := hn
  refine ⟨Fin blocks × Fin 6, inferInstance, k4Code F blocks, ?_, hasTwoRepairs_k4Code F blocks, ?_⟩
  · simp [Nat.mul_comm]
  · rw [finrank_k4Code]
    omega

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
