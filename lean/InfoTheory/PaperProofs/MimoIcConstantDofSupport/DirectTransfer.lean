import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ChannelSections
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! Transfer of an almost-everywhere property of effective direct matrices
to the original direct links for fixed orthonormal frames. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory MeasureTheory.Measure
open scoped Classical

/-- Pull back a conull property along a surjective real-linear map. The
Haar scalar may be infinite when the kernel is nontrivial. -/
theorem ae_linear_surjection {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (ν : Measure F) [IsAddHaarMeasure μ] [IsAddHaarMeasure ν]
    (L : E →ₗ[ℝ] F) (hL : Function.Surjective L) {P : F → Prop} (hP : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ x ∂μ, P (L x) := by
  let := FiniteDimensional.proper ℝ E
  apply ae_of_ae_map L.continuous_of_finiteDimensional.aemeasurable
  obtain ⟨c,hc,hmap⟩ := L.exists_map_addHaar_eq_smul_addHaar μ ν hL
  rw [hmap, ae_ennreal_smul_measure_iff hc.ne']
  exact hP

variable {K M N m n : ℕ} (j : Fin K) (Φ : Fin m → Fin N → ℂ) (Ψ : Fin n → Fin M → ℂ)

/-- The effective direct matrix Φ* Hⱼⱼ Ψ with each entry recorded as a
pair of real quadratures, as in the restricted projection theorem. -/
def effectiveDirect : DirectArray K M N →ₗ[ℝ] (Fin m → Fin n → ℝ × ℝ) where
  toFun Hd a b :=
    let z := ∑ u, star (Φ a u) * (∑ v, Hd ⟨(j,j,u,v), by simp [offDiag]⟩ * Ψ b v)
    (z.re, z.im)
  map_add' H G := by
    funext a b
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add,
      Complex.add_re, Complex.add_im]
    rfl
  map_smul' r H := by
    funext a b
    simp only [RingHom.id_apply, Pi.smul_apply, smul_mul_assoc, mul_smul_comm,
      ← Finset.smul_sum, Complex.smul_re, Complex.smul_im]
    rfl

private theorem frame_right_cancel
    (hΨ : ∀ i k, ∑ v, star (Ψ i v) * Ψ k v = if i = k then (1 : ℂ) else 0)
    (C : Fin n → ℂ) (b : Fin n) :
    ∑ v, (∑ k, C k * star (Ψ k v)) * Ψ b v = C b := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hΨ]
  simp [mul_ite]

private theorem frame_left_cancel
    (hΦ : ∀ i k, ∑ u, star (Φ i u) * Φ k u = if i = k then (1 : ℂ) else 0)
    (C : Fin m → ℂ) (a : Fin m) :
    ∑ u, star (Φ a u) * (∑ l, Φ l u * C l) = C a := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hΦ]
  simp [ite_mul]

variable (hΦ : ∀ i k, ∑ u, star (Φ i u) * Φ k u = if i = k then (1 : ℂ) else 0)
    (hΨ : ∀ i k, ∑ v, star (Ψ i v) * Ψ k v = if i = k then (1 : ℂ) else 0)

include hΦ hΨ in
/-- A preimage is obtained by taking each direct matrix to be Φ D Ψ*. -/
theorem effectiveDirect_surjective : Function.Surjective (effectiveDirect j Φ Ψ) := by
  intro D
  let A := fun l k => (⟨(D l k).1,(D l k).2⟩ : ℂ)
  let C := fun u k => ∑ l, Φ l u * A l k
  let Hd : DirectArray K M N := fun t => ∑ k, C t.val.2.2.1 k * star (Ψ k t.val.2.2.2)
  refine ⟨Hd, ?_⟩
  funext a b
  have hz : ∑ u, star (Φ a u) * (∑ v, Hd ⟨(j,j,u,v), by simp [offDiag]⟩ * Ψ b v) =
      A a b := by
    simp only [Hd, frame_right_cancel Ψ hΨ]
    exact frame_left_cancel Φ hΦ (fun l => A l b) a
  simp only [effectiveDirect, LinearMap.coe_mk, AddHom.coe_mk, hz]
  rfl

set_option synthInstance.maxSize 256 in
include hΦ hΨ in
theorem ae_effectiveDirect {P : (Fin m → Fin n → ℝ × ℝ) → Prop}
    (hP : ∀ᵐ D ∂volume, P D) :
    ∀ᵐ Hd : DirectArray K M N ∂volume, P (effectiveDirect j Φ Ψ Hd) :=
  ae_linear_surjection volume volume _ (effectiveDirect_surjective j Φ Ψ hΦ hΨ) hP

open Lean in
run_cmd do
  for decl in #[``ae_linear_surjection, ``frame_right_cancel, ``frame_left_cancel,
      ``effectiveDirect_surjective, ``ae_effectiveDirect] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
