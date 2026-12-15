import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionEnergy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Logic.Equiv.Option
import Mathlib.Analysis.Complex.Basic

/-! Uniform real-coordinate measures on bounded sets of complex projection
matrices and a one-row small-ball estimate. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Filter Set MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable def projectionUniformCoordinate (R : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2*R))⁻¹ • volume.restrict (Icc (-R) R)

theorem projectionUniformCoordinate_probability {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (projectionUniformCoordinate R) := by
  rw [isProbabilityMeasure_iff,projectionUniformCoordinate,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply_univ,Real.volume_Icc,show R-(-R) = 2*R by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

private theorem projectionUniformCoordinate_Icc_le {R l u : ℝ} (hR : 0 < R) :
    projectionUniformCoordinate R (Icc l u) ≤ ENNReal.ofReal ((u-l)/(2*R)) := by
  have h : projectionUniformCoordinate R (Icc l u) ≤
      (ENNReal.ofReal (2*R))⁻¹ * ENNReal.ofReal (u-l) := by
    rw [projectionUniformCoordinate,Measure.smul_apply,smul_eq_mul,← Real.volume_Icc]
    gcongr
    exact Measure.restrict_le_self
  rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < 2*R),div_eq_mul_inv,mul_comm]
  exact h

noncomputable def projectionUniformCell (R : ℝ) : Measure (ℝ × ℝ) :=
  (projectionUniformCoordinate R).prod (projectionUniformCoordinate R)

noncomputable def projectionUniformRow (n : ℕ) (R : ℝ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ => projectionUniformCell R)

noncomputable def projectionUniformMatrix (n m : ℕ) (R : ℝ) : Measure (Fin m → Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ => projectionUniformRow n R)

def projectionComplexCell (z : ℝ × ℝ) : ℂ := ⟨z.1,z.2⟩

theorem projectionComplexCell_continuous : Continuous projectionComplexCell :=
  Complex.equivRealProdCLM.symm.continuous

private theorem projectionUniformCell_mul_ball_le {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    {x : ℂ} (hx : x ≠ 0) (c : ℂ) :
    projectionUniformCell R {z | ‖projectionComplexCell z * x + c‖ ≤ r} ≤
      ENNReal.ofReal ((r/(R*‖x‖))^2) := by
  let d := -c / x
  let ρ := r / ‖x‖
  have hρ : 0 ≤ ρ := div_nonneg hr (norm_nonneg _)
  have hX : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hS : {z | ‖projectionComplexCell z * x + c‖ ≤ r} ⊆
      Icc (d.re-ρ) (d.re+ρ) ×ˢ Icc (d.im-ρ) (d.im+ρ) := by
    intro z hz
    have he : (projectionComplexCell z-d)*x = projectionComplexCell z*x+c := by
      unfold d
      rw [sub_mul,div_mul_cancel₀ _ hx,sub_neg_eq_add]
    have hb : ‖projectionComplexCell z-d‖ ≤ ρ := by
      apply (le_div_iff₀ hX).mpr
      rwa [← norm_mul,he]
    have h₁ : |z.1-d.re| ≤ ρ := (Complex.abs_re_le_norm (projectionComplexCell z-d)).trans hb
    have h₂ : |z.2-d.im| ≤ ρ := (Complex.abs_im_le_norm (projectionComplexCell z-d)).trans hb
    exact ⟨⟨by linarith only [(abs_le.mp h₁).1],by linarith only [(abs_le.mp h₁).2]⟩,
      ⟨by linarith only [(abs_le.mp h₂).1],by linarith only [(abs_le.mp h₂).2]⟩⟩
  have hval (a : ℝ) : (a+ρ-(a-ρ))/(2*R) = r/(R*‖x‖) := by
    dsimp [ρ]
    field_simp
    ring
  letI := projectionUniformCoordinate_probability hR
  apply (measure_mono hS).trans
  rw [projectionUniformCell,Measure.prod_prod]
  have hb := fun a => projectionUniformCoordinate_Icc_le (l := a-ρ) (u := a+ρ) hR
  simp_rw [hval] at hb
  calc
    _ ≤ ENNReal.ofReal (r/(R*‖x‖)) * ENNReal.ofReal (r/(R*‖x‖)) := by gcongr <;> exact hb _
    _ = _ := by rw [sq,ENNReal.ofReal_mul (by positivity)]

private noncomputable def rowSplit {n : ℕ} (k : Fin n) :
    (({i : Fin n // i ≠ k} → ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ (Fin n → ℝ × ℝ) :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option {i : Fin n // i ≠ k} => ℝ × ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ × ℝ) (Equiv.optionSubtypeNe k))

private theorem rowSplit_map {n : ℕ} {R : ℝ} (hR : 0 < R) (k : Fin n) :
    ((Measure.pi (fun _ : {i : Fin n // i ≠ k} => projectionUniformCell R)).prod
      (projectionUniformCell R)).map (rowSplit k) = projectionUniformRow n R := by
  letI := projectionUniformCoordinate_probability hR
  haveI : IsProbabilityMeasure (projectionUniformCell R) := by unfold projectionUniformCell; infer_instance
  rw [rowSplit,MeasurableEquiv.coe_trans,← Measure.map_map]
  · rw [Measure.pi_map_piOptionEquivProd (β := fun _ : Option {i : Fin n // i ≠ k} => ℝ × ℝ)
      (fun _ => projectionUniformCell R)]
    exact Measure.pi_map_piCongrLeft (Equiv.optionSubtypeNe k) (fun _ => projectionUniformCell R)
  · exact (MeasurableEquiv.piCongrLeft _ _).measurable
  · exact (MeasurableEquiv.piOptionEquivProd _).symm.measurable

/-- One nonzero coefficient controls a row, uniformly in its translation
and all other coefficients. -/
theorem projectionUniformRow_smallBall_le {n : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (x : Fin n → ℂ) (k : Fin n) (hx : x k ≠ 0) (c : ℂ) :
    projectionUniformRow n R {w | ‖(∑ i, projectionComplexCell (w i) * x i) + c‖ ≤ r} ≤
      ENNReal.ofReal ((r/(R*‖x k‖))^2) := by
  classical
  letI := projectionUniformCoordinate_probability hR
  haveI : IsProbabilityMeasure (projectionUniformCell R) := by unfold projectionUniformCell; infer_instance
  let A : Set (Fin n → ℝ × ℝ) := {w | ‖(∑ i, projectionComplexCell (w i) * x i) + c‖ ≤ r}
  have hA : MeasurableSet A := by
    apply measurableSet_le _ measurable_const
    exact (continuous_finsetSum _ (fun i _ =>
      (projectionComplexCell_continuous.comp (continuous_apply i)).mul continuous_const)).add
        continuous_const |>.norm.measurable
  rw [← rowSplit_map hR k,Measure.map_apply (rowSplit k).measurable hA,
    Measure.prod_apply ((rowSplit k).measurable hA)]
  have hφ (v : {i : Fin n // i ≠ k} → ℝ × ℝ) (z : ℝ × ℝ) :
      (∑ i, projectionComplexCell (rowSplit k (v,z) i) * x i) + c =
        projectionComplexCell z * x k + ((∑ i, projectionComplexCell (v i) * x i) + c) := by
    have he (i : Option {i : Fin n // i ≠ k}) :
        rowSplit k (v,z) (Equiv.optionSubtypeNe k i) = i.elim z v := by
      rw [rowSplit,MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
      cases i <;> rfl
    rw [← (Equiv.optionSubtypeNe k).sum_comp]
    simp only [he,Fintype.sum_option,Option.elim_none,Option.elim_some,
      Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some]
    ring
  calc
    _ ≤ ∫⁻ _v, ENNReal.ofReal ((r/(R*‖x k‖))^2) ∂(Measure.pi fun _ : {i : Fin n // i ≠ k} => projectionUniformCell R) := by
      apply lintegral_mono
      intro v
      change projectionUniformCell R {z | rowSplit k (v,z) ∈ A} ≤ _
      have he : {z | rowSplit k (v,z) ∈ A} =
        {z | ‖projectionComplexCell z * x k + ((∑ i, projectionComplexCell (v i) * x i) + c)‖ ≤ r} := by
        ext z
        simp only [A,mem_setOf_eq,hφ]
      rw [he]
      exact projectionUniformCell_mul_ball_le hR hr hx _
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

theorem projectionUniformMatrix_probability {R : ℝ} (hR : 0 < R) (n m : ℕ) :
    IsProbabilityMeasure (projectionUniformMatrix n m R) := by
  letI := projectionUniformCoordinate_probability hR
  unfold projectionUniformMatrix projectionUniformRow projectionUniformCell
  infer_instance

theorem projectionUniformMatrix_norm_ae {n m : ℕ} {R : ℝ} (hR : 0 < R) :
    ∀ᵐ D ∂projectionUniformMatrix n m R, ∀ j i, ‖projectionComplexCell (D j i)‖ ≤ 2*R := by
  letI := projectionUniformCoordinate_probability hR
  haveI : IsProbabilityMeasure (projectionUniformCell R) := by unfold projectionUniformCell; infer_instance
  have hcoord : ∀ᵐ v ∂projectionUniformCoordinate R, v ∈ Icc (-R) R :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have hcell : ∀ᵐ z ∂projectionUniformCell R, ‖projectionComplexCell z‖ ≤ 2*R := by
    unfold projectionUniformCell
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hcoord,
      Measure.quasiMeasurePreserving_snd.ae hcoord] with z h₁ h₂
    have hb := Complex.norm_le_abs_re_add_abs_im (projectionComplexCell z)
    change ‖projectionComplexCell z‖ ≤ |z.1| + |z.2| at hb
    exact hb.trans (by linarith only [abs_le.mpr h₁,abs_le.mpr h₂])
  haveI : IsProbabilityMeasure (projectionUniformRow n R) := by unfold projectionUniformRow; infer_instance
  have hrow : ∀ᵐ w ∂projectionUniformRow n R, ∀ i, ‖projectionComplexCell (w i)‖ ≤ 2*R := by
    refine ae_all_iff.mpr (fun i => ?_)
    exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => projectionUniformCell R) (i := i) hcell
  refine ae_all_iff.mpr (fun j => ?_)
  exact Measure.tendsto_eval_ae_ae (μ := fun _ : Fin m => projectionUniformRow n R) (i := j) hrow

/-- Independence of rows multiplies the small-ball estimates. -/
theorem projectionUniformMatrix_allRows_smallBall_le {n m : ℕ} {R r : ℝ} (hR : 0 < R) (hr : 0 ≤ r)
    (x : Fin n → ℂ) (k : Fin n) (hx : x k ≠ 0) (c : Fin m → ℂ) :
    projectionUniformMatrix n m R {D | ∀ j, ‖(∑ i, projectionComplexCell (D j i) * x i) + c j‖ ≤ r} ≤
      ENNReal.ofReal ((r/(R*‖x k‖))^(2*m)) := by
  letI := projectionUniformCoordinate_probability hR
  haveI : IsProbabilityMeasure (projectionUniformCell R) := by unfold projectionUniformCell; infer_instance
  haveI : IsProbabilityMeasure (projectionUniformRow n R) := by unfold projectionUniformRow; infer_instance
  let A := fun j : Fin m => {w : Fin n → ℝ × ℝ | ‖(∑ i, projectionComplexCell (w i) * x i) + c j‖ ≤ r}
  rw [show {D : Fin m → Fin n → ℝ × ℝ | ∀ j, ‖(∑ i, projectionComplexCell (D j i) * x i) + c j‖ ≤ r} =
    Set.univ.pi A by ext D; simp [Set.mem_pi,A]]
  unfold projectionUniformMatrix
  rw [Measure.pi_pi]
  calc
    _ ≤ ∏ _j : Fin m, ENNReal.ofReal ((r/(R*‖x k‖))^2) := by
      exact Finset.prod_le_prod (fun j _ => projectionUniformRow_smallBall_le hR hr x k hx (c j))
    _ = _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← ENNReal.ofReal_pow (by positivity),← pow_mul]

private theorem finite_pi_constant_smul {ι β : Type*} [Fintype ι] [MeasurableSpace β]
    (ν : Measure β) [SigmaFinite ν] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measure.pi (fun _ : ι => c • ν) = c^Fintype.card ι • Measure.pi (fun _ : ι => ν) := by
  letI : SigmaFinite (c • ν) := by
    lift c to ℝ≥0 using hc
    change SigmaFinite (c • ν)
    infer_instance
  apply Measure.pi_eq
  intro A hA
  simp only [smul_apply,smul_eq_mul,Measure.pi_pi,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

noncomputable def projectionMatrixBox (n m : ℕ) (R : ℝ) : Set (Fin m → Fin n → ℝ × ℝ) :=
  univ.pi fun _ => univ.pi fun _ => Icc (-R) R ×ˢ Icc (-R) R

theorem projectionMatrixBox_measurable (n m : ℕ) (R : ℝ) :
    MeasurableSet (projectionMatrixBox n m R) :=
  MeasurableSet.univ_pi (fun _ => MeasurableSet.univ_pi (fun _ => measurableSet_Icc.prod measurableSet_Icc))

/-- The sampling law on every box is a positive multiple of Lebesgue
measure restricted to that box, in ordinary real matrix coordinates. -/
theorem projectionUniformMatrix_eq_volume_restrict {R : ℝ} (hR : 0 < R) (n m : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      projectionUniformMatrix n m R = c • volume.restrict (projectionMatrixBox n m R) := by
  let h := (ENNReal.ofReal (2*R))⁻¹
  have hh₀ : h ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hh : h ≠ ∞ := ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨((h^2)^n)^m, pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ hh₀)),
    ENNReal.pow_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top hh)),?_⟩
  let Q : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc (-R) R
  have hcell : projectionUniformCell R = h^2 • volume.restrict Q := by
    change (h • volume.restrict (Icc (-R) R)).prod (h • volume.restrict (Icc (-R) R)) = _
    rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← sq,Measure.prod_restrict]
    rfl
  have hrow : projectionUniformRow n R = (h^2)^n • volume.restrict (univ.pi (fun _ : Fin n => Q)) := by
    unfold projectionUniformRow
    simp_rw [hcell]
    rw [finite_pi_constant_smul _ (ENNReal.pow_ne_top hh),Fintype.card_fin,← Measure.restrict_pi_pi,← volume_pi]
  unfold projectionUniformMatrix
  simp_rw [hrow]
  rw [finite_pi_constant_smul _ (ENNReal.pow_ne_top (ENNReal.pow_ne_top hh)),Fintype.card_fin,
    ← Measure.restrict_pi_pi,← volume_pi]
  rfl

open Lean in
run_cmd do
  for decl in #[``projectionUniformCoordinate_probability, ``projectionUniformRow_smallBall_le,
      ``projectionUniformMatrix_probability, ``projectionUniformMatrix_norm_ae,
      ``projectionUniformMatrix_allRows_smallBall_le, ``projectionUniformMatrix_eq_volume_restrict] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
