import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReverseHullEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeDirectBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeReceiverBound
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayerSumBox

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module Matrix
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000

/-- Assemble all uniform finite-code entropy bounds for a fixed reversed hull
flag. The only analytic premise beyond AJN is the physical receiver entropy
comparison stated explicitly in `hcompare`. -/
theorem physical_code_finite_bounds_of_comparison {K M N L : ℕ}
    {Hc : CrossLink K M N} (vtx : ℕ → DimensionPair M N)
    (F : TopFirstEdgeFlag (L := L) Hc (reverseHullLower L vtx) (reverseHullUpper L vtx))
    (hx : ∀ i < L, (vtx i).1.val ≤ (vtx (i+1)).1.val) (hK : 0 < K)
    (Ψ : ∀ i : Fin K, layerFrameIndex (flagInputWidth (reverseHullLower L vtx) (reverseHullUpper L vtx)) L → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth (reverseHullLower L vtx) (reverseHullUpper L vtx) t.val) → Fin N → ℂ)
    (hΨ : ∀ i a b, ∑ z, star (Ψ i a z) * Ψ i b z = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (Ψ i)) = ⊤)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i t a, Ψ i ⟨t,a⟩ ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (hAJN : Ajn2022FiniteRealLayer) (H : ConstantMimoChannel K M N) (δ : ℝ) (hδ : 0 < δ)
    (hpsd : ∀ j, (0 : Matrix (Fin (mimoQuadratureCount N)) (Fin (mimoQuadratureCount N)) ℝ) ≤
      1 - (δ • physicalNoiseMatrix (mimoDirectRealMap H j)) *
        (δ • physicalNoiseMatrix (mimoDirectRealMap H j))ᵀ)
    (B : ℝ)
    (hcompare : ∀ (n : ℕ) (code : ConstantMimoCode K M N n) (j : Fin K),
      triangularOutputEntropy (fun a => flagOutputWidth (reverseHullLower L vtx) (reverseHullUpper L vtx) a * 2)
        (physicalCrossOutputLaw (flagInputWidth (reverseHullLower L vtx) (reverseHullUpper L vtx))
          (flagOutputWidth (reverseHullLower L vtx) (reverseHullUpper L vtx)) Hc Φ j (δ^2)
          (fun i => codeInputLaw code i (codeUniformMessageLaw code i))).snd ≤
      canonicalDensityEntropy (Measure.pi (fun _ : Fin n => (volume : Measure (Fin (mimoQuadratureCount N) → ℝ))))
        (mimoNoisyInterferenceLaw code H j) + (n : ℝ)*B) :
    ∃ C : ℝ, 0 ≤ C ∧ UniformFiniteCodeEntropyBounds (L := L) H vtx C := by
  let u := flagInputWidth (reverseHullLower L vtx) (reverseHullUpper L vtx)
  let noise : ℝ≥0 := ⟨δ^2/2, by positivity⟩
  have hv : noise ≠ 0 := by
    intro h
    have hh := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    change δ^2/2 = 0 at hh
    have hp : 0 < δ^2/2 := by positivity
    linarith
  obtain ⟨Cr,hCr⟩ := physical_code_receiver_bound_of_entropy_comparison F hK Ψ Φ hΨ hspan hΦ hmΨ hmΦ hAJN H δ hδ B hcompare
  let Cd : ℝ := (K : ℝ) * (Real.log 2 + ∑ t : Fin L, layerEntropyLowerConstant (u t.val*2) noise)
  let Cb := physicalCodeLayerBoxConstant Ψ noise
  let C := max Cb (max Cd (max Cr 0))
  have hCb : Cb ≤ C := le_max_left _ _
  have hCd : Cd ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCr' : Cr ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : 0 ≤ C := (le_max_right Cr 0).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC,?_⟩
  intro P hP n hn code hpow
  let E : Fin L → ℝ := fun t => ∑ j, physicalCodeLayerEntropy code Ψ noise j t
  let ell : ℕ → ℝ := fun i => if hi : i < L then E (⟨i,hi⟩ : Fin L).rev else 0
  have hel (i : Fin L) : ell i.val = E i.rev := by simp [ell, i.isLt]
  have hsum : (∑ i ∈ Finset.range L, ell i) = ∑ t : Fin L, E t := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hel]
    exact reverse_hull_sum E
  have hweighted : (∑ i ∈ Finset.range L, layerCost vtx i * ell i) =
      ∑ t : Fin L, ∑ j, Configuration.edgeSlope (reverseHullLower L vtx t.val)
        (reverseHullUpper L vtx t.val) * physicalCodeLayerEntropy code Ψ noise j t := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hel, ← (reverse_hull_width_cost vtx _ (hx _ (Fin.isLt _))).2]
    simpa only [E, Finset.mul_sum] using (reverse_hull_sum (fun t => Configuration.edgeSlope
      (reverseHullLower L vtx t.val) (reverseHullUpper L vtx t.val) * E t))
  refine ⟨ell,?_,?_,?_⟩
  · intro i hi
    let t : Fin L := ⟨i,hi⟩
    have hb := physical_code_layer_sum_boxes code Ψ noise hv P (le_of_lt hP) hpow t.rev
    have hw := (reverse_hull_width_cost vtx t (hx i hi)).1
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have hh := mul_le_mul_of_nonneg_left hCb hn0
    dsimp only at hb
    simp only [ell, dif_pos hi]
    change -(n : ℝ)*C ≤ E t.rev ∧
      E t.rev ≤ (n : ℝ)*K*layerWidth vtx t.val*Real.log P+(n : ℝ)*C
    rw [← hw]
    simp only [Fin.val_rev] at hb
    constructor <;> dsimp [E] <;> nlinarith [hb.1,hb.2]
  · rw [hsum]
    have hd := physical_code_direct_bound code hn H Ψ hΨ hspan δ hδ hpsd
    have hh := mul_le_mul_of_nonneg_left hCd (show (0 : ℝ) ≤ n by positivity)
    dsimp only [E,Cd] at hd hh ⊢
    nlinarith
  · rw [hweighted]
    have hr := hCr P (le_of_lt hP) n hn code hpow
    have hh := mul_le_mul_of_nonneg_left hCr' (show (0 : ℝ) ≤ n by positivity)
    dsimp only at hr
    nlinarith

open Lean in
run_cmd do
  for decl in #[``physical_code_finite_bounds_of_comparison] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
