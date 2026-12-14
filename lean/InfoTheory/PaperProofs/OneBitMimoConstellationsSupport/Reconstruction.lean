import InfoTheory.PaperProofs.OneBitMimoConstellationsSupport.IdenticalRows
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Fin.VecNotation

/-! The finite moment compression in Theorem 2's reconstruction argument. -/

open Set Finset
open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

noncomputable section

variable {n : ℕ}

/-- Four nonconstant rows of the reconstruction system. The fifth
constraint is that the weights sum to one. -/
def reconstructionMoments (a b x : Fin n → ℝ) : Fin 4 → ℝ :=
  let u := 2 * gaussianPlus (rowReadout a x) - 1
  let v := 2 * gaussianPlus (rowReadout b x) - 1
  ![inputPower x, u * v, u, v]

/-- The sign corresponding to the Boolean representation of a
quantizer output. -/
def outputSign (y : Bool) : ℝ := if y then 1 else -1

/-- The exact product channel for two, possibly different receive rows. -/
def twoRowKernel (a b x : Fin n → ℝ) (y : Bool × Bool) : ℝ :=
  (if y.1 then gaussianPlus (rowReadout a x) else 1 - gaussianPlus (rowReadout a x)) *
    (if y.2 then gaussianPlus (rowReadout b x) else 1 - gaussianPlus (rowReadout b x))

/-- The three non-power reconstruction moments determine the four
conditional output probabilities by the binary character expansion. -/
theorem twoRowKernel_eq_moments (a b x : Fin n → ℝ) (y : Bool × Bool) :
    twoRowKernel a b x y =
      (1 + outputSign y.1 * reconstructionMoments a b x 2 +
        outputSign y.2 * reconstructionMoments a b x 3 +
        outputSign y.1 * outputSign y.2 * reconstructionMoments a b x 1) / 4 := by
  rcases y with ⟨i, j⟩
  cases i <;> cases j <;> simp [twoRowKernel, outputSign, reconstructionMoments] <;> ring

/-- The exact output law of a finite reconstruction satisfying the
printed moment constraints. -/
theorem reconstructed_output_law {ι : Type*} [Fintype ι] (a b : Fin n → ℝ)
    (x : ι → Fin n → ℝ) (w : ι → ℝ) {P r : ℝ} (hwt : ∑ i, w i = 1)
    (htarget : ∑ i, w i • reconstructionMoments a b (x i) = ![P, r, 0, 0])
    (y : Bool × Bool) :
    (∑ i, w i * twoRowKernel a b (x i) y) = (1 + r * outputSign y.1 * outputSign y.2) / 4 := by
  let f (i : ι) (j : Fin 4) := reconstructionMoments a b (x i) j
  have h (j : Fin 4) : (∑ i, w i * f i j) = (![P, r, 0, 0] : Fin 4 → ℝ) j := by
    simpa only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun htarget j
  have h₁ : (∑ i, w i * f i 1) = r := h 1
  have h₂ : (∑ i, w i * f i 2) = 0 := h 2
  have h₃ : (∑ i, w i * f i 3) = 0 := h 3
  let s₁ := outputSign y.1
  let s₂ := outputSign y.2
  simp_rw [twoRowKernel_eq_moments]
  change (∑ i, w i * ((1 + s₁ * f i 2 + s₂ * f i 3 + s₁ * s₂ * f i 1) / 4)) =
    (1 + r * s₁ * s₂) / 4
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  have he (i : ι) : w i * (1 + s₁ * f i 2 + s₂ * f i 3 + s₁ * s₂ * f i 1) =
      w i + s₁ * (w i * f i 2) + s₂ * (w i * f i 3) + (s₁ * s₂) * (w i * f i 1) := by ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum, hwt, h₁, h₂, h₃]
  ring

private theorem reconstruction_compress {X : Type*} {m : ℕ}
    (F : X → Fin m → ℝ) (S : Set X) (target : Fin m → ℝ)
    (h : target ∈ convexHull ℝ (F '' S)) :
    ∃ (ι : Type) (_ : Fintype ι), ∃ (x : ι → X) (w : ι → ℝ),
      Fintype.card ι ≤ m+1 ∧ (∀ i, x i ∈ S) ∧ (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ ∑ i, w i • F (x i) = target := by
  obtain ⟨ι, hι, z, w, hz, hInd, hpos, hsum, heq⟩ := eq_pos_convex_span_of_mem_convexHull h
  choose x hx hxz using fun i : ι => hz (mem_range_self i)
  refine ⟨ι, hι, x, w, ?_, hx, hpos, hsum, ?_⟩
  · have hspan : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ m := by
      simpa using (Submodule.finrank_le (vectorSpan ℝ (Set.range z)))
    exact hInd.card_le_finrank_succ.trans (Nat.add_le_add_right hspan 1)
  · simpa only [hxz] using heq

private theorem target_in_hull {X : Type*} {m : ℕ} {ι : Type*} [Fintype ι]
    (F : X → Fin m → ℝ) (S : Set X) (x : ι → X) (w : ι → ℝ)
    (hx : ∀ i, x i ∈ S) (hw : ∀ i, 0 ≤ w i) (hwt : ∑ i, w i = 1) :
    (∑ i, w i • F (x i)) ∈ convexHull ℝ (F '' S) := by
  classical
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hwt fun i _ =>
    subset_convexHull ℝ _ ⟨x i, hx i, rfl⟩

/-- Any realized finite reconstruction system admits an equivalent
system with at most five input symbols from the same maximizer set. -/
theorem reconstruct_on_five {ι : Type*} [Fintype ι] (a b : Fin n → ℝ)
    (S : Set (Fin n → ℝ)) (x : ι → Fin n → ℝ) (w : ι → ℝ) {P r : ℝ}
    (hx : ∀ i, x i ∈ S) (hw : ∀ i, 0 ≤ w i) (hwt : ∑ i, w i = 1)
    (htarget : ∑ i, w i • reconstructionMoments a b (x i) = ![P, r, 0, 0]) :
    ∃ (κ : Type) (_ : Fintype κ), ∃ (z : κ → Fin n → ℝ) (p : κ → ℝ),
      Fintype.card κ ≤ 5 ∧ (∀ i, z i ∈ S) ∧ (∀ i, 0 < p i) ∧
        ∑ i, p i = 1 ∧ ∑ i, p i • reconstructionMoments a b (z i) = ![P, r, 0, 0] := by
  have h := target_in_hull (reconstructionMoments a b) S x w hx hw hwt
  rw [htarget] at h
  exact reconstruction_compress (reconstructionMoments a b) S _ h

/-- The even moments kept after averaging an antipodal orbit. -/
def orbitMoments (a b x : Fin n → ℝ) : Fin 2 → ℝ :=
  ![inputPower x, (2 * gaussianPlus (rowReadout a x) - 1) * (2 * gaussianPlus (rowReadout b x) - 1)]

private theorem pair_averages_moments (a b x : Fin n → ℝ) :
    (1/2 : ℝ) • (reconstructionMoments a b x + reconstructionMoments a b (-x)) =
      ![orbitMoments a b x 0, orbitMoments a b x 1, 0, 0] := by
  have hp : inputPower (-x) = inputPower x := by simp [inputPower]
  funext j
  fin_cases j <;> simp [reconstructionMoments, orbitMoments, hp, rowReadout_neg, gaussianPlus_neg] <;> ring

/-- A finite antipodal reconstruction system can use at most three
orbits. The averaged law preserves power and correlation and has zero
mean at either receive sign. -/
theorem reconstruct_on_three_orbits {ι : Type*} [Fintype ι] (a b : Fin n → ℝ)
    (S : Set (Fin n → ℝ)) (hS : ∀ x ∈ S, -x ∈ S)
    (x : ι → Fin n → ℝ) (w : ι → ℝ) {P r : ℝ}
    (hx : ∀ i, x i ∈ S) (hw : ∀ i, 0 ≤ w i) (hwt : ∑ i, w i = 1)
    (htarget : ∑ i, w i • orbitMoments a b (x i) = ![P, r]) :
    ∃ (κ : Type) (_ : Fintype κ), ∃ (z : κ → Fin n → ℝ) (p : κ → ℝ),
      Fintype.card κ ≤ 3 ∧ (∀ i, z i ∈ S ∧ -z i ∈ S) ∧ (∀ i, 0 < p i) ∧
        ∑ i, p i = 1 ∧
        ∑ i, p i • ((1/2 : ℝ) • (reconstructionMoments a b (z i) + reconstructionMoments a b (-z i))) =
          ![P, r, 0, 0] := by
  have h := target_in_hull (orbitMoments a b) S x w hx hw hwt
  rw [htarget] at h
  obtain ⟨κ, hκ, z, p, hc, hz, hp, hsum, heq⟩ := reconstruction_compress (orbitMoments a b) S _ h
  refine ⟨κ, hκ, z, p, hc, fun i => ⟨hz i, hS _ (hz i)⟩, hp, hsum, ?_⟩
  simp_rw [pair_averages_moments]
  funext j
  fin_cases j
  · have hh := congrFun heq 0
    simpa using hh
  · have hh := congrFun heq 1
    simpa using hh
  · simp
  · simp

end
end InfoTheory.PaperProofs.OneBitMimoConstellations
