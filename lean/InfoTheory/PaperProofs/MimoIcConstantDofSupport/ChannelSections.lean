import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalMeasurability
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The Tonelli and real-power steps in the achievability proof. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter Set
open scoped Topology ENNReal
variable {K M N : ℕ}

abbrev HIndex (K M N : ℕ) := Fin K × Fin K × Fin N × Fin M

def offDiag (i : HIndex K M N) : Prop := i.1 ≠ i.2.1

abbrev CrossArray (K M N : ℕ) := {i : HIndex K M N // offDiag i} → ℂ
abbrev DirectArray (K M N : ℕ) := {i : HIndex K M N // ¬ offDiag i} → ℂ

open scoped Classical
def splitChannel (K M N : ℕ) :
    ConstantMimoChannel K M N ≃ᵐ CrossArray K M N × DirectArray K M N :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ => ℂ) offDiag

set_option synthInstance.maxSize 256

theorem section_transfer {P : ConstantMimoChannel K M N → Prop}
    (hmeas : MeasurableSet {H | P H})
    (h : ∀ᵐ Hc : CrossArray K M N, ∀ᵐ Hd : DirectArray K M N,
      P ((splitChannel K M N).symm (Hc,Hd))) :
    ∀ᵐ H : ConstantMimoChannel K M N, P H := by
  classical
  let e := splitChannel K M N
  have hp : MeasurePreserving e (volume : Measure (ConstantMimoChannel K M N)) volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ => ℂ) offDiag
  have hu : ∀ᵐ t : CrossArray K M N × DirectArray K M N, P (e.symm t) := by
    exact (Measure.ae_prod_iff_ae_ae (e.symm.measurable hmeas)).mpr h
  simpa using hp.quasiMeasurePreserving.ae hu

def symmetricRate (H : ConstantMimoChannel K M N) (P d : ℝ) :=
  mimoRateAchievable H P (fun _ => d * Real.log P)

theorem integer_rate_measurable (d : ℝ) :
    MeasurableSet {H : ConstantMimoChannel K M N |
      ∀ᶠ k : ℕ in atTop, symmetricRate H k d} := by
  simp only [eventually_atTop,ofPred_exists,ofPred_forall]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun l =>
    MeasurableSet.iInter fun _ => mimoRateAchievable_measurableSet _ _

theorem lift_symmetric_power {H : ConstantMimoChannel K M N} {c d : ℝ} (hcd : c < d)
    (hd : 0 ≤ d) (h : ∀ᶠ k : ℕ in atTop, symmetricRate H k d) :
    ∀ᶠ P : ℝ in atTop, symmetricRate H P c := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (k:ℝ),eventually_ge_atTop (2:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (d*Real.log 2/(d-c))] with P hP hP' hlarge
  let l := ⌊P⌋₊
  have hl : k ≤ l := Nat.le_floor hP
  have hle : (l:ℝ) ≤ P := Nat.floor_le (by linarith)
  have hl' : P < (l:ℝ)+1 := Nat.lt_floor_add_one P
  have hlp : 0 < (l:ℝ) := by linarith
  have hlog := Real.log_le_log (by linarith : 0 < P) (by linarith : P ≤ 2*l)
  rw [Real.log_mul (by norm_num) hlp.ne'] at hlog
  have hb := (div_le_iff₀ (sub_pos.mpr hcd)).mp hlarge
  have hr : c * Real.log P ≤ d * Real.log l := by
    linarith only [hb,mul_le_mul_of_nonneg_left hlog hd]
  have hlow : mimoRateAchievable H l (fun _ => c * Real.log P) :=
    mimoRateAchievable_mono_rate (hk l hl) (fun _ => hr)
  intro ε hε
  filter_upwards [hlow ε hε] with n hn
  obtain ⟨code,hpow,hmsg,herr⟩ := hn
  exact ⟨code,fun i w => (hpow i w).trans (mul_le_mul_of_nonneg_left hle (by positivity)),
    hmsg,herr⟩

/-- Passage from fixed-cross-link sections to a common set of channels for all errors. -/
theorem ae_symmetric_rate {d : ℝ} (hd : 0 < d)
    (h : ∀ᵐ Hc : CrossArray K M N, ∀ ε : ℝ, 0 < ε → ∀ᵐ Hd : DirectArray K M N,
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P (d-ε)) :
    ∀ᵐ H : ConstantMimoChannel K M N, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ P : ℝ in atTop, symmetricRate H P (d-ε) := by
  let err (n : ℕ) := (1 : ℝ) / (n + 1)
  have hg (n : ℕ) : ∀ᵐ H : ConstantMimoChannel K M N,
      ∀ᶠ k : ℕ in atTop, symmetricRate H k (d - err n) := by
    apply section_transfer (integer_rate_measurable _)
    filter_upwards [h] with Hc hh
    filter_upwards [hh (err n) (by unfold err; positivity)] with Hd ha
    exact tendsto_natCast_atTop_atTop.eventually ha
  filter_upwards [ae_all_iff.mpr hg] with H hH ε hε
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (lt_min hd hε))).exists
  have hb : err n < min d ε := hn
  exact lift_symmetric_power (sub_lt_sub_left (lt_min_iff.mp hb).2 d)
    (sub_nonneg.mpr (lt_min_iff.mp hb).1.le) (hH n)

theorem normalized_bounds (H : ConstantMimoChannel K M N) :
    atTop.IsBoundedUnder (· ≤ ·) (fun P : ℝ => mimoSumCapacity H P / Real.log P) ∧
    atTop.IsBoundedUnder (· ≥ ·) (fun P : ℝ => mimoSumCapacity H P / Real.log P) := by
  obtain ⟨B,hB,hb⟩ := mimoExtendedNormalizedCapacity_eventually_bounded H
  have hn : ∀ᶠ P : ℝ in atTop,
      mimoSumCapacity H P / Real.log P = (mimoExtendedNormalizedCapacity H P).toReal := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with P hP
    simp only [mimoExtendedNormalizedCapacity, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (Real.log_nonneg hP),mimoSumCapacity_eq_toReal H (by linarith)]
  constructor
  · refine ⟨B.toReal, eventually_map.mpr ?_⟩
    filter_upwards [hn,hb] with P he hp
    exact he.le.trans (ENNReal.toReal_mono hB hp)
  · refine ⟨0, eventually_map.mpr ?_⟩
    filter_upwards [hn] with P he
    exact ENNReal.toReal_nonneg.trans he.ge

theorem symmetric_sum_le {H : ConstantMimoChannel K M N} {c P : ℝ}
    (hc : 0 ≤ c) (hP : 1 < P) (h : symmetricRate H P c) :
    K * c ≤ mimoSumCapacity H P / Real.log P := by
  have hp := Real.log_pos hP
  rw [le_div_iff₀ hp, mul_assoc]
  unfold mimoSumCapacity
  apply le_csSup
  · refine ⟨1 + Real.log 2 + (K : ℝ)*N*Real.log (2*(mimoEnvelopeVariance H P : ℝ)), ?_⟩
    rintro _ ⟨R,_,hR,rfl⟩
    exact mimoRateAchievable_sum_le (by linarith) hR
  · exact ⟨_,fun _ => mul_nonneg hc hp.le,h,by simp⟩


/-- The operational lower DoF follows from arbitrarily accurate symmetric rates. -/
theorem lower_dof_of_symmetric {H : ConstantMimoChannel K M N} {d : ℝ} (hd : 0 < d)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (d-ε)) :
    K*d ≤ liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop := by
  obtain ⟨hu,hl⟩ := normalized_bounds H
  apply (le_liminf_iff hu.isCoboundedUnder_ge hl).mpr
  intro b hb
  have ht : Tendsto (fun n : ℕ => (K:ℝ) * (d - 1 / (n+1:ℝ))) atTop (𝓝 ((K:ℝ) * d)) := by
    simpa using (tendsto_const_nhds (x := (K:ℝ))).mul
      ((tendsto_const_nhds (x := d)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,he,hb'⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds hd)).and (ht.eventually (lt_mem_nhds hb))).exists
  have he' : 1 / (n+1:ℝ) < d := he
  filter_upwards [h (1 / (n+1:ℝ)) (by positivity),eventually_gt_atTop (1:ℝ)] with P hrate hp
  exact lt_of_lt_of_le hb' (symmetric_sum_le (sub_nonneg.mpr he'.le) hp hrate)

/-- The operational conclusion of Theorem 1 given the two internal inputs.
No measurability of the choice of codes or of exceptional sections is assumed. -/
theorem dof_of_sections {d : ℝ} (hd : 0 < d)
    (hsec : ∀ᵐ Hc : CrossArray K M N, ∀ ε : ℝ, 0 < ε → ∀ᵐ Hd : DirectArray K M N,
      ∀ᶠ P : ℝ in atTop, symmetricRate ((splitChannel K M N).symm (Hc,Hd)) P (d-ε))
    (hupper : ∀ᵐ H : ConstantMimoChannel K M N,
      limsup (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ≤ K*d) :
    ∀ᵐ H : ConstantMimoChannel K M N,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ P : ℝ in atTop, symmetricRate H P (d-ε)) ∧
      K*d ≤ liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop ∧
      Tendsto (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop (𝓝 (K*d)) := by
  filter_upwards [ae_symmetric_rate hd hsec,hupper] with H hr hu
  have hl := lower_dof_of_symmetric hd hr
  obtain ⟨hb,hb'⟩ := normalized_bounds H
  have hi := liminf_le_limsup hb hb'
  exact ⟨hr,hl,tendsto_of_liminf_eq_limsup (le_antisymm (hi.trans hu) hl)
    (le_antisymm hu (hl.trans hi)) hb hb'⟩


run_cmd do
  for result in #[``section_transfer, ``integer_rate_measurable, ``lift_symmetric_power, ``ae_symmetric_rate, ``normalized_bounds, ``symmetric_sum_le, ``lower_dof_of_symmetric, ``dof_of_sections] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
