import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeDigitWords
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeCross
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VectorDigitFamily
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.FrameRate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeHighInput

/-! Distribution of physical projected interference from independent edge inputs. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter
open scoped Classical
variable {K M N a u m v : ℕ}

/-- Flatten a finite family of real high-coordinate vectors, user first. -/
def edgeFlatten {ι : Type*} [Fintype ι] (u : ℕ) :
    (ι → Fin (u*2) → ℝ) →ₗ[ℝ] (Fin ((Fintype.card ι*u)*2) → ℝ) where
  toFun x q :=
    let t := (finProdFinEquiv (m := Fintype.card ι*u) (n := 2)).symm q
    let z := (finProdFinEquiv (m := Fintype.card ι) (n := u)).symm t.1
    x ((Fintype.equivFin ι).symm z.1) (finProdFinEquiv (z.2,t.2))
  map_add' x y := by ext q; rfl
  map_smul' c x := by ext q; rfl

/-- Flattening the high-coordinate selections agrees with physical packing. -/
theorem edgePackHigh_eq_flatten {ι : Type*} [Fintype ι]
    (x : ι → Fin ((a+u)*2) → ℝ) :
    edgePackHigh x = edgeFlatten u (fun i => edgeHighCoordinates a u (x i)) := by
  funext q
  obtain ⟨⟨z,t⟩,rfl⟩ := (finProdFinEquiv (m := Fintype.card ι*u) (n := 2)).surjective q
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m := Fintype.card ι) (n := u)).surjective z
  simp only [edgePackHigh, edgeFlatten, LinearMap.coe_mk, AddHom.coe_mk,
    projectionRealVector, Equiv.symm_apply_apply]
  rw [edgeHighCoordinates_index]
  fin_cases t <;> rfl

/-- The high-coordinate action on an independent family of users. -/
def edgeFamilyLinear {ι : Type*} [Fintype ι] (B : Fin v → ι → Fin u → ℂ) :
    (ι → Fin (u*2) → ℝ) →ₗ[ℝ] (Fin (m*2) → ℝ) :=
  (edgeHighLinear B).comp (edgeFlatten u)


/-- Flattening preserves each complex scalar. -/
theorem edgeFlatten_complex {ι : Type} [Fintype ι]
    (x : ι → Fin (u*2) → ℝ) (i : ι) (k : Fin u) :
    projectionComplexVector (edgeFlatten u x) (finProdFinEquiv (Fintype.equivFin ι i,k)) =
      projectionComplexVector (x i) k := by
  apply Complex.ext
  · change edgeFlatten u x (finProdFinEquiv (finProdFinEquiv (Fintype.equivFin ι i,k),0)) =
      x i (finProdFinEquiv (k,0))
    simp only [edgeFlatten, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  · change edgeFlatten u x (finProdFinEquiv (finProdFinEquiv (Fintype.equivFin ι i,k),1)) =
      x i (finProdFinEquiv (k,1))
    simp only [edgeFlatten, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]

/-- On a high-coordinate tuple, the family map gives exactly the padded
complex matrix sum used in the finite alphabet count. -/
theorem edgeFamilyLinear_eq_padded {ι : Type} [Fintype ι] (hvm : v ≤ m)
    (B : Fin v → ι → Fin u → ℂ) (x : ι → Fin (u*2) → ℝ) :
    edgeFamilyLinear (m := m) B x = edgePaddedDigitVector (m := m) B (fun i k => projectionComplexVector (x i) k) := by
  have hrow (k : Fin m) :
      (∑ q, star (star (if hk : k.val < v then B ⟨k.val,hk⟩
        ((Fintype.equivFin ι).symm ((finProdFinEquiv (m := Fintype.card ι) (n := u)).symm q).1)
        ((finProdFinEquiv (m := Fintype.card ι) (n := u)).symm q).2 else 0)) *
        projectionComplexVector (edgeFlatten u x) q) =
      (if hk : k.val < v then ∑ i, ∑ l : Fin u, B ⟨k.val,hk⟩ i l *
        projectionComplexVector (x i) l else 0) := by
    by_cases hk : k.val < v
    · simp only [hk, dite_true, star_star]
      rw [← (finProdFinEquiv (m := Fintype.card ι) (n := u)).sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [← (Fintype.equivFin ι).sum_comp]
      simp only [Equiv.symm_apply_apply, edgeFlatten_complex]
    · simp [hk]
  funext q
  obtain ⟨⟨k,t⟩,rfl⟩ := (finProdFinEquiv (m := m) (n := 2)).surjective q
  change projectionRealVector (fun k => ∑ z, star (star (if hk : k.val < v then
      B ⟨k.val,hk⟩ ((Fintype.equivFin ι).symm ((finProdFinEquiv (m := Fintype.card ι)
        (n := u)).symm z).1) ((finProdFinEquiv (m := Fintype.card ι) (n := u)).symm z).2 else 0)) *
      projectionComplexVector (edgeFlatten u x) z) (finProdFinEquiv (k,t)) = _
  simp only [hrow, projectionRealVector, Equiv.symm_apply_apply]
  have hindex : (finProdFinEquiv (k,t)).val < v*2 ↔ k.val < v := by
    simp only [finProdFinEquiv_apply_val]
    have := t.isLt
    omega
  by_cases hk : k.val < v
  · have hi := hindex.mpr hk
    simp only [hk, dite_true, edgePaddedDigitVector, hi]
    have he : (⟨(finProdFinEquiv (k,t)).val, hi⟩ : Fin (v*2)) =
        finProdFinEquiv (⟨k.val,hk⟩,t) := Fin.ext rfl
    rw [he]
    simp [projectionRealVector]
  · have hi : ¬ (finProdFinEquiv (k,t)).val < v*2 := fun h => hk (hindex.mp h)
    simp only [hk, dite_false, edgePaddedDigitVector, hi, Complex.zero_re, Complex.zero_im, ite_self]

/-- Independent physical inputs with vector-digit high marginals induce the
corresponding product-alphabet digit law at a receiver. -/
theorem edgeFrameInterference_digitLaw {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (Hc : CrossArray K M N) (j : Fin K) (hvm : v ≤ m)
    (Φ : Fin m → Fin N → ℂ) (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (η : Fin K → Measure (Fin ((a+u)*2) → ℝ)) [∀ i, IsProbabilityMeasure (η i)]
    (digit : {i : Fin K // i ≠ j} → α → Fin (u*2) → ℝ)
    (hη : ∀ i : {i : Fin K // i ≠ j}, (η i.val).map (edgeHighCoordinates a u) =
      vectorDigitLaw p ρ (digit i))
    (hlo : ∀ i k (l : Fin a), edgeCrossCoeff Hc j i Φ Ψ k (Fin.castAdd u l) = 0)
    (hup : ∀ i (k : Fin m), v ≤ k.val → ∀ l, edgeCrossCoeff Hc j i Φ Ψ k l = 0) :
    frameInterference Hc j Φ Ψ η =
      vectorDigitLaw (Measure.pi (fun _ : {i : Fin K // i ≠ j} => p)) ρ
        (fun z => edgeFamilyLinear (edgeHighGain Hc j hvm Φ Ψ) (fun i => digit i (z i))) := by
  let I := {i : Fin K // i ≠ j}
  let B := edgeHighGain Hc j hvm Φ Ψ
  let f : (I → Fin ((a+u)*2) → ℝ) → (I → Fin M → ℂ) :=
    fun x i => synthesize (Ψ i.val) (x i)
  let g : (I → Fin ((a+u)*2) → ℝ) → (I → Fin (u*2) → ℝ) :=
    fun x i => edgeHighCoordinates a u (x i)
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    (continuous_synthesize (Ψ i.val)).measurable.comp (measurable_pi_apply i)
  have hg : Measurable g := measurable_pi_iff.mpr fun i =>
    (edgeHighCoordinates_continuous a u).measurable.comp (measurable_pi_apply i)
  have hphys (x : I → Fin ((a+u)*2) → ℝ) :
      projectedCross ((splitChannel K M N).symm (Hc,0)) j (realFrame Φ) (f x) =
        edgeFamilyLinear B (g x) := by
    rw [projectedCross_eq_edgeHighLinear Hc 0 j hvm Φ Ψ x hlo hup, edgePackHigh_eq_flatten]
    rfl
  unfold frameInterference projectedCrossLaw
  have hp : Measure.pi (fun i : I => frameInputs Ψ η i.val) =
      (Measure.pi fun i : I => η i.val).map f := by
    symm
    exact Measure.pi_map_pi (fun i => (continuous_synthesize (Ψ i.val)).measurable.aemeasurable)
  rw [hp, Measure.map_map (measurable_projectedCross _ _ _) hf]
  have he : (projectedCross ((splitChannel K M N).symm (Hc,0)) j (realFrame Φ) ∘ f) =
      (edgeFamilyLinear B) ∘ g := funext hphys
  rw [he, ← Measure.map_map (edgeFamilyLinear B).continuous_of_finiteDimensional.measurable hg]
  have hgpi : (Measure.pi fun i : I => η i.val).map g =
      Measure.pi (fun i : I => (η i.val).map (edgeHighCoordinates a u)) :=
    Measure.pi_map_pi (fun _ => (edgeHighCoordinates_continuous a u).measurable.aemeasurable)
  rw [hgpi]
  simp_rw [hη]
  exact vectorDigitLaw_pi_linear p ρ hρ digit (edgeFamilyLinear B)

/-- Exact dimensionality and the padded signed-alphabet word expansion,
conditional only on the cited finite-alphabet Feng--Hu theorem. -/
theorem edgeFrameInterference_exact_words {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : Measure α) [IsProbabilityMeasure p]
    (ρ : ℝ) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (Hc : CrossArray K M N) (j : Fin K) (hvm : v ≤ m)
    (Φ : Fin m → Fin N → ℂ) (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (η : Fin K → Measure (Fin ((a+u)*2) → ℝ)) [∀ i, IsProbabilityMeasure (η i)]
    (digit : {i : Fin K // i ≠ j} → α → Fin (u*2) → ℝ)
    (hη : ∀ i : {i : Fin K // i ≠ j}, (η i.val).map (edgeHighCoordinates a u) =
      vectorDigitLaw p ρ (digit i))
    (hlo : ∀ i k (l : Fin a), edgeCrossCoeff Hc j i Φ Ψ k (Fin.castAdd u l) = 0)
    (hup : ∀ i (k : Fin m), v ≤ k.val → ∀ l, edgeCrossCoeff Hc j i Φ Ψ k l = 0)
    {r l p₀ Q : ℕ} (e : Fin r → ℝ) (b : Module.Basis (Fin p₀) ℚ (gainSpan e l))
    (hgr : ∀ k i l, (edgeHighGain Hc j hvm Φ Ψ k i l).re ∈ Set.range e)
    (hgi : ∀ k i l, (edgeHighGain Hc j hvm Φ Ψ k i l).im ∈ Set.range e)
    (hdr : ∀ i z k, (projectionComplexVector (digit i z) k).re ∈ gainDigits b Q)
    (hdi : ∀ i z k, (projectionComplexVector (digit i z) k).im ∈ gainDigits b Q)
    (hF : FengHuVector ({i : Fin K // i ≠ j} → α)) :
    ∃ β : ℝ, IsExactDimensional (frameInterference Hc j Φ Ψ η) β ∧
      ∀ᵐ x ∂frameInterference Hc j Φ Ψ η,
        ∃ w : ℕ → ↥(paddedDigitVectors (Nat.mul_le_mul_right 2 hvm)
          (signedGainDigitSums e b (Fintype.card {i : Fin K // i ≠ j} * u * 2) Q)),
          x = digitSeries ρ Subtype.val w := by
  let I := {i : Fin K // i ≠ j}
  let B := edgeHighGain Hc j hvm Φ Ψ
  let D : (I → α) → Fin (m*2) → ℝ := fun z => edgeFamilyLinear B (fun i => digit i (z i))
  let A := paddedDigitVectors (Nat.mul_le_mul_right 2 hvm)
    (signedGainDigitSums e b (Fintype.card I * u * 2) Q)
  have hD (z : I → α) : D z ∈ A := by
    rw [show D z = edgePaddedDigitVector B
      (fun i k => projectionComplexVector (digit i (z i)) k) from edgeFamilyLinear_eq_padded hvm B _]
    exact edgePaddedDigitVector_mem e b hvm B _ hgr hgi (fun i k => hdr i (z i) k)
      (fun i k => hdi i (z i) k)
  have hlaw := edgeFrameInterference_digitLaw p ρ hρ Hc j hvm Φ Ψ η digit hη hlo hup
  change frameInterference Hc j Φ Ψ η = vectorDigitLaw (Measure.pi (fun _ : I => p)) ρ D at hlaw
  obtain ⟨β,hβ⟩ := hF (Measure.pi (fun _ : I => p)) ρ hρ (m*2) D
  refine ⟨β,?_,?_⟩
  · rwa [hlaw]
  · rw [hlaw]
    exact vectorDigitLaw_words_of_mem (Measure.pi (fun _ : I => p)) ρ hρ D A hD

open Lean in
run_cmd do
  for decl in #[``edgePackHigh_eq_flatten, ``edgeFlatten_complex, ``edgeFamilyLinear_eq_padded, ``edgeFrameInterference_digitLaw, ``edgeFrameInterference_exact_words] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
