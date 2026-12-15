import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AjnCoordinates
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularLayer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerPhysicalInput

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped ENNReal NNReal BigOperators

/-- Real-linear synthesis in one complex frame. -/
def layerSynthesizeLinear {d M : ℕ} (Ψ : Fin d → Fin M → ℂ) :
    (Fin (d*2) → ℝ) →ₗ[ℝ] (Fin M → ℂ) where
  toFun := synthesize Ψ
  map_add' x y := by
    have hc (i : Fin d) : projectionComplexVector (x+y) i = projectionComplexVector x i + projectionComplexVector y i := by
      apply Complex.ext <;> rfl
    ext b
    simp only [synthesize, hc, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c x := by
    have hc (i : Fin d) : projectionComplexVector (c • x) i = c • projectionComplexVector x i := by
      apply Complex.ext <;> simp [projectionComplexVector, smul_eq_mul]
    ext b
    simp only [synthesize, hc, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [RingHom.id_apply]
    ring

/-- Frame-coordinate cross map from one input layer to one output layer. -/
def physicalCrossLayerMap {K M N L : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (t p : Fin L) :
    (Fin K → Fin (u p.val*2) → ℝ) →ₗ[ℝ] (Fin (w t.val*2) → ℝ) :=
  ∑ i : {i : Fin K // i ≠ j}, (realFrame (Φ j t)).comp
    (((H j i).restrictScalars ℝ).comp ((layerSynthesizeLinear (Ψ i p)).comp (LinearMap.proj i.val)))

/-- The off-diagonal contribution to a receiver layer comes from higher
layers only. -/
def physicalHigherLayerShift {K M N L m : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (t : Fin L)
    (x : Fin K → layerPrefix (m := m) (fun a => u a*2) t) : Fin m → Fin (w t.val*2) → ℝ :=
  fun q => ∑ p : Fin t.val, physicalCrossLayerMap u w H Ψ Φ j t
    ⟨p.val, lt_trans p.isLt t.isLt⟩ (fun i => x i p q)

/-- A time-ordered finite sum with vanishing later terms consists of the
current term and the strictly earlier prefix. -/
theorem fin_sum_prefix_of_later_zero {L : ℕ} {A : Type*} [AddCommMonoid A]
    (t : Fin L) (f : Fin L → A) (hz : ∀ p, t.val < p.val → f p = 0) :
    (∑ p : Fin L, f p) = f t + ∑ p : Fin t.val, f ⟨p.val,lt_trans p.isLt t.isLt⟩ := by
  classical
  let S : Finset (Fin L) := Finset.univ.filter (fun p => p.val < t.val)
  have hprefix : (∑ p ∈ S, f p) = ∑ p : Fin t.val, f ⟨p.val,lt_trans p.isLt t.isLt⟩ := by
    apply Finset.sum_bij (fun p hp => (⟨p.val,(Finset.mem_filter.mp hp).2⟩ : Fin t.val))
    · intro p hp; simp
    · intro p hp q hq h; exact Fin.ext (congrArg (fun a : Fin t.val => a.val) h)
    · intro q hq
      refine ⟨⟨q.val,lt_trans q.isLt t.isLt⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.isLt⟩
      · rfl
    · intro p hp; rfl
  have ht : t ∉ S := by simp [S]
  have hsum : (∑ p : Fin L, f p) = ∑ p ∈ insert t S, f p := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro p hp hnot
    have hne : p ≠ t := by intro h; subst p; exact hnot (Finset.mem_insert_self _ _)
    have hnlt : ¬ p.val < t.val := by
      intro hlt
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
    apply hz
    have hv : p.val ≠ t.val := fun h => hne (Fin.ext h)
    omega
  rw [hsum, Finset.sum_insert ht, hprefix]

/-- The concrete cross-map is the sum of physical cross-link analyses. -/
theorem physicalCrossLayerMap_apply {K M N L : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (t p : Fin L) (x : Fin K → Fin (u p.val*2) → ℝ) :
    physicalCrossLayerMap u w H Ψ Φ j t p x =
      ∑ i : {i : Fin K // i ≠ j}, realFrame (Φ j t) (H j i (synthesize (Ψ i p) (x i))) := by
  simp [physicalCrossLayerMap, layerSynthesizeLinear]

/-- Cross-link analysis of an expanded signal equals the sum of all
input-layer cross-maps. -/
theorem physicalCross_expansion {K M N L m : ℕ} (u w : ℕ → ℕ)
    (H : Fin K → Fin K → (Fin M → ℂ) →ₗ[ℂ] (Fin N → ℂ))
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (u t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (w t.val) → Fin N → ℂ)
    (j : Fin K) (t : Fin L) (q : Fin m)
    (x : Fin K → LayerBlocks (fun a => u a*2) m L) :
    realFrame (Φ j t) (∑ i : {i : Fin K // i ≠ j}, H j i
      (∑ p : Fin L, synthesize (Ψ i p) (x i p q))) =
      ∑ p : Fin L, physicalCrossLayerMap u w H Ψ Φ j t p (fun i => x i p q) := by
  simp only [map_sum, physicalCrossLayerMap_apply]
  rw [Finset.sum_comm]

open Lean in
run_cmd do
  for decl in #[``layerSynthesizeLinear, ``physicalCrossLayerMap, ``physicalHigherLayerShift,
      ``fin_sum_prefix_of_later_zero, ``physicalCrossLayerMap_apply, ``physicalCross_expansion] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
