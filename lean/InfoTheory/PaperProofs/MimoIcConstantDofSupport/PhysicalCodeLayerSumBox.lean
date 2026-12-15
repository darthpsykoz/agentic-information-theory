import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCodeLayerBox

/-! A single code-independent entropy-box constant across users and layers. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory

def physicalCodeLayerBoxConstant {K L M : ℕ} {u : ℕ → ℕ}
    (Ψ : Fin K → layerFrameIndex u L → Fin M → ℂ) (v : ℝ≥0) : ℝ :=
  ∑ i : Fin K, ∑ t : Fin L,
    (layerEntropyLowerConstant (u t.val*2) v + physicalLayerUpperConstant (Ψ i) v t)

theorem physicalCodeLayerBoxConstant_nonneg {K L M : ℕ} {u : ℕ → ℕ}
    (Ψ : Fin K → layerFrameIndex u L → Fin M → ℂ) (v : ℝ≥0) :
    0 ≤ physicalCodeLayerBoxConstant Ψ v := by
  unfold physicalCodeLayerBoxConstant layerEntropyLowerConstant physicalLayerUpperConstant
  positivity

/-- One uniform constant controls the sum of user entropies on every layer. -/
theorem physical_code_layer_sum_boxes {K M N n L : ℕ} {u : ℕ → ℕ}
    (code : ConstantMimoCode K M N n) (Ψ : Fin K → layerFrameIndex u L → Fin M → ℂ)
    (v : ℝ≥0) (hv : v ≠ 0) (power : ℝ) (hp : 1 ≤ power)
    (hpow : code.RespectsPower power) (t : Fin L) :
    let C := physicalCodeLayerBoxConstant Ψ v;
    -(n : ℝ)*C ≤ ∑ i, physicalCodeLayerEntropy code Ψ v i t ∧
    (∑ i, physicalCodeLayerEntropy code Ψ v i t) ≤
      (n : ℝ)*K*(u t.val)*Real.log power + (n : ℝ)*C := by
  let C := physicalCodeLayerBoxConstant Ψ v
  let lo : ℝ := layerEntropyLowerConstant (u t.val*2) v
  let up := fun i : Fin K => physicalLayerUpperConstant (Ψ i) v t
  have hlo : 0 ≤ lo := by dsimp [lo,layerEntropyLowerConstant]; positivity
  have hup (i : Fin K) : 0 ≤ up i := abs_nonneg _
  have hall (i : Fin K) (q : Fin L) :
      0 ≤ layerEntropyLowerConstant (u q.val*2) v + physicalLayerUpperConstant (Ψ i) v q := by
    unfold layerEntropyLowerConstant physicalLayerUpperConstant
    positivity
  have hpoint (i : Fin K) : lo + up i ≤ ∑ q : Fin L,
      (layerEntropyLowerConstant (u q.val*2) v + physicalLayerUpperConstant (Ψ i) v q) :=
    Finset.single_le_sum (fun q _ => hall i q) (Finset.mem_univ t)
  have hsum : (K : ℝ)*lo + ∑ i, up i ≤ C := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    simpa only [C, physicalCodeLayerBoxConstant, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hh
  have hl : (K : ℝ)*lo ≤ C := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hup i)]
  have hu : (∑ i, up i) ≤ C := by nlinarith
  have hnl : (0 : ℝ) ≤ n := by positivity
  have hb := fun i : Fin K => physical_code_layer_entropy_bounds code Ψ v hv power hp hpow i t
  have hlow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).1)
  have hhigh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hb i).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hlow
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hhigh
  constructor
  · nlinarith [mul_nonneg hnl (sub_nonneg.mpr hl)]
  · nlinarith [mul_nonneg hnl (sub_nonneg.mpr hu)]

open Lean in
run_cmd do
  for decl in #[``physicalCodeLayerBoxConstant_nonneg, ``physical_code_layer_sum_boxes] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
