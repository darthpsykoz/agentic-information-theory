import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalCapacity
import Mathlib.Topology.Order.LiminfLimsup

/-! Integer-power interpolation for the operational degrees of freedom. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Filter MeasureTheory
open scoped Topology ENNReal

private theorem log_succ_ratio_tendsto :
    Tendsto (fun n : ℕ => Real.log (n+1 : ℝ) / Real.log n) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun n : ℕ => Real.log 2 / Real.log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hT : Tendsto (fun n : ℕ => 1 + Real.log 2 / Real.log n) atTop (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hz
  have hn : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT ?_ ?_
  · filter_upwards [hn] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    exact (one_le_div hp).mpr (Real.log_le_log (by linarith) (by linarith))
  · filter_upwards [hn] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : 0 < (n : ℝ) := by linarith
    have hp : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    apply (div_le_iff₀ hp).mpr
    have h := Real.log_le_log (show 0 < (n+1 : ℝ) by linarith)
      (show (n+1 : ℝ) ≤ 2*n by linarith)
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn₀.ne'] at h
    calc
      Real.log (n+1 : ℝ) ≤ Real.log 2 + Real.log n := h
      _ = (1 + Real.log 2 / Real.log n) * Real.log n := by field_simp; ring

private theorem log_succ_ratioENN_tendsto :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.log (n+1 : ℝ)) / ENNReal.ofReal (Real.log n))
      atTop (𝓝 1) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp log_succ_ratio_tendsto
  rw [ENNReal.ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simpa only [Function.comp_apply] using (ENNReal.ofReal_div_of_pos (Real.log_pos (by linarith : 1 < (n : ℝ))))

private theorem log_succ_ratioENN_inv_tendsto :
    Tendsto (fun n : ℕ => ENNReal.ofReal (Real.log n) / ENNReal.ofReal (Real.log (n+1 : ℝ)))
      atTop (𝓝 1) := by
  have h := log_succ_ratioENN_tendsto.inv
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
    (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.log_pos (by linarith)))))

/-- Positive real powers and integer powers give the same lower and upper
limits after logarithmic normalization of any monotone capacity. -/
theorem mimoPowerGrid_liminf_limsup (C : ℝ → ℝ≥0∞) (hC : Monotone C) :
    let r := fun P : ℝ => C P / ENNReal.ofReal (Real.log P)
    let a := fun k : ℕ => r k
    liminf r atTop = liminf a atTop ∧ limsup r atTop = limsup a atTop := by
  let L := fun P : ℝ => ENNReal.ofReal (Real.log P)
  let r := fun P : ℝ => C P / L P
  let a := fun k : ℕ => r k
  let b := fun P : ℝ => ⌊P⌋₊
  let d := fun P : ℝ => b P + 1
  let R := fun k : ℕ => L (k+1) / L k
  let S := fun k : ℕ => L k / L (k+1)
  have hb : Tendsto b atTop atTop := tendsto_nat_floor_atTop
  have hd : Tendsto d atTop atTop := (tendsto_add_atTop_nat 1).comp hb
  have hg : ∀ᶠ P : ℝ in atTop, 2 ≤ b P := hb.eventually (eventually_ge_atTop 2)
  have hlog (x : ℝ) (hx : 1 < x) : L x ≠ 0 := ne_of_gt (by
    exact ENNReal.ofReal_pos.mpr (Real.log_pos hx))
  have hlo : ∀ᶠ P : ℝ in atTop, (a ∘ b) P * (S ∘ b) P ≤ r P := by
    filter_upwards [hg, eventually_ge_atTop (2 : ℝ)] with P hPb hP
    have hP₀ : 0 ≤ P := by linarith
    have hB : (b P : ℝ) ≤ P := Nat.floor_le hP₀
    have hD : P < (b P : ℝ)+1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ b P := by exact_mod_cast hPb
    change C (b P) / L (b P) * (L (b P) / L ((b P : ℝ)+1)) ≤ C P / L P
    rw [ENNReal.div_mul_div_cancel (hlog _ (by linarith)) ENNReal.ofReal_ne_top]
    apply ENNReal.div_le_div (hC hB)
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by linarith) hD.le)
  have hhi : ∀ᶠ P : ℝ in atTop, r P ≤ (a ∘ d) P * (R ∘ b) P := by
    filter_upwards [hg, eventually_ge_atTop (2 : ℝ)] with P hPb hP
    have hP₀ : 0 ≤ P := by linarith
    have hB : (b P : ℝ) ≤ P := Nat.floor_le hP₀
    have hD : P < (b P : ℝ)+1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ b P := by exact_mod_cast hPb
    change C P / L P ≤ C (↑(b P + 1 : ℕ)) / L (↑(b P + 1 : ℕ)) * (L ((b P : ℝ)+1) / L (b P))
    rw [Nat.cast_add, Nat.cast_one,
      ENNReal.div_mul_div_cancel (hlog _ (by linarith)) ENNReal.ofReal_ne_top]
    apply ENNReal.div_le_div (hC hD.le)
    exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by linarith) hB)
  have hR : Tendsto (R ∘ b) atTop (𝓝 1) := log_succ_ratioENN_tendsto.comp hb
  have hS : Tendsto (S ∘ b) atTop (𝓝 1) := log_succ_ratioENN_inv_tendsto.comp hb
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  change liminf r atTop = liminf a atTop ∧ limsup r atTop = limsup a atTop
  constructor
  · apply le_antisymm (hcast.liminf_le_liminf_comp (u := r))
    calc
      liminf a atTop ≤ liminf (a ∘ b) atTop := hb.liminf_le_liminf_comp
      _ = liminf (a ∘ b) atTop * liminf (S ∘ b) atTop := by rw [hS.liminf_eq, mul_one]
      _ ≤ liminf ((a ∘ b) * (S ∘ b)) atTop := ENNReal.le_liminf_mul
      _ ≤ liminf r atTop := liminf_le_liminf hlo
  · apply le_antisymm ?_ (hcast.limsup_comp_le_limsup (u := r))
    calc
      limsup r atTop ≤ limsup ((a ∘ d) * (R ∘ b)) atTop := limsup_le_limsup hhi
      _ ≤ limsup (a ∘ d) atTop * limsup (R ∘ b) atTop :=
        ENNReal.limsup_mul_le' (Or.inr (by rw [hR.limsup_eq]; simp))
          (Or.inr (by rw [hR.limsup_eq]; simp))
      _ = limsup (a ∘ d) atTop := by rw [hR.limsup_eq, mul_one]
      _ ≤ limsup a atTop := hd.limsup_comp_le_limsup

noncomputable def mimoExtendedNormalizedCapacity {K M N : ℕ}
    (H : ConstantMimoChannel K M N) (P : ℝ) : ℝ≥0∞ :=
  mimoExtendedSumCapacity H P / ENNReal.ofReal (Real.log P)

theorem mimoExtendedDof_measurable {K M N : ℕ} :
    Measurable (fun H : ConstantMimoChannel K M N => liminf (mimoExtendedNormalizedCapacity H) atTop) ∧
    Measurable (fun H : ConstantMimoChannel K M N => limsup (mimoExtendedNormalizedCapacity H) atTop) := by
  have hgrid (H : ConstantMimoChannel K M N) :=
    mimoPowerGrid_liminf_limsup (mimoExtendedSumCapacity H) (mimoExtendedSumCapacity_mono_power H)
  have hm (n : ℕ) : Measurable (fun H : ConstantMimoChannel K M N =>
      mimoExtendedNormalizedCapacity H n) := (mimoExtendedSumCapacity_measurable n).div_const _
  constructor
  · convert Measurable.liminf hm using 1
    ext H
    exact (hgrid H).1
  · convert Measurable.limsup hm using 1
    ext H
    exact (hgrid H).2

theorem mimoDof_measurable_of_eventual_bound {K M N : ℕ}
    (hb : ∀ H : ConstantMimoChannel K M N, ∃ B : ℝ≥0∞, B ≠ ∞ ∧
      ∀ᶠ P : ℝ in atTop, mimoExtendedNormalizedCapacity H P ≤ B) :
    Measurable (fun H : ConstantMimoChannel K M N =>
      liminf (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop) ∧
    Measurable (fun H : ConstantMimoChannel K M N =>
      limsup (fun P : ℝ => mimoSumCapacity H P / Real.log P) atTop) := by
  have hnorm (H : ConstantMimoChannel K M N) : ∀ᶠ P : ℝ in atTop,
      mimoSumCapacity H P / Real.log P = (mimoExtendedNormalizedCapacity H P).toReal := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with P hP
    simp only [mimoExtendedNormalizedCapacity,ENNReal.toReal_div,
      ENNReal.toReal_ofReal (Real.log_nonneg (by linarith)),mimoSumCapacity_eq_toReal H (by linarith)]
  constructor
  · convert (mimoExtendedDof_measurable (K := K) (M := M) (N := N)).1.ennreal_toReal using 1
    ext H
    obtain ⟨B,hB,hb⟩ := hb H
    rw [liminf_congr (hnorm H), ENNReal.liminf_toReal_eq hB hb]
  · convert (mimoExtendedDof_measurable (K := K) (M := M) (N := N)).2.ennreal_toReal using 1
    ext H
    obtain ⟨B,hB,hb⟩ := hb H
    rw [limsup_congr (hnorm H), ENNReal.limsup_toReal_eq hB hb]

open Lean in
run_cmd do
  for decl in #[``mimoPowerGrid_liminf_limsup, ``mimoExtendedDof_measurable,
      ``mimoDof_measurable_of_eventual_bound] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
