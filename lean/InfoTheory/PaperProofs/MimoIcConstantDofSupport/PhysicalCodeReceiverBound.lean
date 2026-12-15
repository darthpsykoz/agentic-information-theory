import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayeredEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.MimoFanoEntropy
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- Conditional on the remaining physical-noise entropy comparison, the
operational receiver and layered AJN inequalities give this finite-code bound. -/
theorem physical_code_receiver_bound_of_entropy_comparison {K M N L : ℕ}
    {Hc : CrossLink K M N} {p q : ℕ → DimensionPair M N}
    (F : TopFirstEdgeFlag (L := L) Hc p q) (hK : 0 < K)
    (Ψ : ∀ i : Fin K, layerFrameIndex (flagInputWidth p q) L → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hΨ : ∀ i a b, ∑ z, star (Ψ i a z) * Ψ i b z = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (Ψ i)) = ⊤)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i t a, Ψ i ⟨t,a⟩ ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (hAJN : Ajn2022FiniteRealLayer) (H : ConstantMimoChannel K M N) (δ : ℝ) (hδ : 0 < δ)
    (B : ℝ)
    (hcompare : ∀ (n : ℕ) (code : ConstantMimoCode K M N n) (j : Fin K),
      triangularOutputEntropy (fun a => flagOutputWidth p q a * 2)
        (physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q) Hc Φ j (δ^2)
          (fun i => codeInputLaw code i (codeUniformMessageLaw code i))).snd ≤
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
        (mimoNoisyInterferenceLaw code H j) + (n : ℝ)*B) :
    ∃ C : ℝ, ∀ (P : ℝ), 1 ≤ P → ∀ (n : ℕ), 0 < n → ∀ code : ConstantMimoCode K M N n,
      code.RespectsPower P →
      let v : ℝ≥0 := ⟨δ^2/2, by positivity⟩
      (1-code.averageError H)*(∑ j, Real.log (code.messages j)) +
      (∑ t : Fin L, ∑ i, Configuration.edgeSlope (p t.val) (q t.val) *
        physicalCodeLayerEntropy code Ψ v i t) ≤
        (n : ℝ)*(K : ℝ)*(N : ℝ)*Real.log P + (n : ℝ)*C := by
  obtain ⟨A,hA⟩ := physical_code_layered_entropy F hK Ψ Φ hΨ hspan hΦ hmΨ hmΦ hAJN
  let D : ℝ := ∑ j : Fin K, ((N : ℝ)*Real.log (2*Real.pi) + mimoReceiverGain H j +
    (mimoQuadratureCount N : ℝ)/2 + Real.log 2 + B)
  refine ⟨A+D,?_⟩
  intro P hP n hn code hpow
  have hl := hA n δ hδ code
  have hf (j : Fin K) := mimo_fano_interference_entropy code H j hP hpow
  have hc (j : Fin K) := hcompare n code j
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hf j)
  have hs' := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have ht : Real.log 2 ≤ (n : ℝ)*Real.log 2 := by nlinarith
  have htK := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  dsimp only at hl ⊢
  simp only [← Finset.mul_sum] at hl
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hs hs' ⊢
  dsimp [D]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  nlinarith
open Lean in
run_cmd do
  for decl in #[``physical_code_receiver_bound_of_entropy_comparison] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
