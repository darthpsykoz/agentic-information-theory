import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceTesting
import Lean

open InfoTheory.Bridge MeasureTheory
open scoped ENNReal
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section
private abbrev Φ := InfoTheory.Problems.CovertCommunicationSecondOrder.stdNormalCDF
private abbrev Q := InfoTheory.Problems.CovertCommunicationSecondOrder.gaussQinv

private theorem cdf_strict {a b : ℝ} (h : a < b) : Φ a < Φ b := by
  have hi := (normalCDF_increment_bounds h.le (K := |a| + |b|)
    (by linarith [neg_abs_le a, abs_nonneg b])
    (by linarith [le_abs_self b, abs_nonneg a])).1
  have hp := gaussianPdf1D_pos (by norm_num : (0 : ℝ) < 1) (|a| + |b|)
  have hm := mul_pos hp (sub_pos.mpr h)
  linarith

private theorem quantile_antitone {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a < b) : Q b < Q a := by
  have hca := gaussQinv_cdf ha (by linarith : a < 1)
  have hcb := gaussQinv_cdf (by linarith : 0 < b) hb
  by_contra! h
  rcases h.eq_or_lt with he | he
  · change Φ (Q b) = 1 - b at hcb
    rw [← he] at hcb
    linarith
  · have hh := cdf_strict he
    linarith

private theorem cdf_zero : Φ 0 = 1 / 2 := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  have hm : μ.map Neg.neg = μ := by
    simpa [μ] using (ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1))
  have hs : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by ext x; simp
  have he : μ (Set.Iic 0) = μ (Set.Ici 0) := by
    conv_lhs => rw [← hm]
    rw [Measure.map_apply measurable_neg measurableSet_Iic, hs]
  have hn : NullSingletonClass μ := ProbabilityTheory.nullSingletonClass_gaussianReal (by norm_num)
  have he' : μ (Set.Ici 0) = μ (Set.Ioi 0) := (measure_congr (μ := μ) Ioi_ae_eq_Ici).symm
  have hc := probReal_compl_eq_one_sub (μ := μ) (measurableSet_Iic (a := (0 : ℝ)))
  simp only [Set.compl_Iic] at hc
  have hf : gaussianPdf1D 1 = ProbabilityTheory.gaussianPDFReal 0 1 := funext (gaussianPdf1D_eq_gaussianPDFReal (by norm_num))
  have hcdf : Φ 0 = (μ (Set.Iic 0)).toReal := by
    change (∫ x, (Set.Iic (0 : ℝ)).indicator (gaussianPdf1D 1) x) = _
    rw [integral_indicator measurableSet_Iic, hf]
    rw [ProbabilityTheory.gaussianReal_apply_eq_integral _ (by norm_num), ENNReal.toReal_ofReal]
    exact integral_nonneg fun x => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
  rw [measureReal_def, measureReal_def, he, he'] at hc
  rw [hcdf, he, he']
  linarith

theorem tv_shift_margin {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1) :
    let s := 2 * Q ((1 - δ) / 2)
    0 < s ∧ ∃ p > 0, ∀ r : ℝ, 0 ≤ r → r ≤ s →
      2 * Φ (r / 2) - 1 + p * (s - r) ≤ δ := by
  dsimp only
  let q := Q ((1 - δ) / 2)
  have hqval : Φ q = (1 + δ) / 2 := by
    have h := gaussQinv_cdf (α := (1 - δ) / 2) (by linarith) (by linarith)
    dsimp [q]; linarith
  have hq : 0 < q := by
    by_contra! hn
    rcases hn.eq_or_lt with he | he
    · rw [he, cdf_zero] at hqval; linarith
    · have hh := cdf_strict he
      rw [cdf_zero] at hh
      linarith
  refine ⟨by change 0 < 2 * q; positivity, ?_⟩
  refine ⟨gaussianPdf1D 1 q, gaussianPdf1D_pos (by norm_num) _, ?_⟩
  intro r hr hrs
  change r ≤ 2 * q at hrs
  have hi := (normalCDF_increment_bounds (a := r / 2) (b := q) (K := q)
    (by linarith) (by linarith) (by rfl)).1
  change 2 * Φ (r / 2) - 1 + gaussianPdf1D 1 q * (2 * q - r) ≤ δ
  nlinarith

theorem md_shift_margin {α δ : ℝ} (ha : 0 < α) (hδ : 0 < δ) (had : δ < 1 - α) :
    let s := Q α - Q (α + δ)
    0 < s ∧ ∃ p > 0, ∀ r : ℝ, 0 ≤ r → r ≤ s →
      1 - α - δ + p * (s - r) ≤ Φ (Q α - r) := by
  dsimp only
  let a := Q (α + δ)
  let b := Q α
  have hab : a < b := quantile_antitone ha (by linarith) (by linarith)
  have hc : Φ a = 1 - α - δ := by
    have h := gaussQinv_cdf (α := α + δ) (by linarith) (by linarith)
    dsimp [a]; linarith
  refine ⟨by change 0 < b - a; linarith, ?_⟩
  refine ⟨gaussianPdf1D 1 (|a| + |b|), gaussianPdf1D_pos (by norm_num) _, ?_⟩
  intro r hr hrs
  change r ≤ b - a at hrs
  have hi := (normalCDF_increment_bounds (a := a) (b := b - r) (K := |a| + |b|)
    (by linarith) (by linarith [neg_abs_le a, abs_nonneg b])
    (by linarith [le_abs_self b, abs_nonneg a])).1
  change 1 - α - δ + gaussianPdf1D 1 (|a| + |b|) * (b - a - r) ≤ Φ (b - r)
  linarith
end
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

run_cmd do
  for n in [``InfoTheory.PaperProofs.CovertCommunicationSecondOrder.tv_shift_margin,
            ``InfoTheory.PaperProofs.CovertCommunicationSecondOrder.md_shift_margin] do
    let axioms ← Lean.collectAxioms n
    for ax in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on nonstandard axiom {ax}"
