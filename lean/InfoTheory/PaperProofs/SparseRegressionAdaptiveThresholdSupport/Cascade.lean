import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-! Exact scalar cascade dynamics above and below the tangency. -/

open Real Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

/-- The manuscript's second-order critical constant. -/
noncomputable def criticalConstant : ℝ := 2 - log (4 * π)

noncomputable def cascadeParameter (c : ℝ) : ℝ := exp (-c/2) / sqrt (4*π)

theorem cascadeParameter_eq_exp (c : ℝ) :
    cascadeParameter c = exp ((criticalConstant-c)/2-1) := by
  unfold cascadeParameter criticalConstant
  have hp : 0 < (4*π : ℝ) := by positivity
  rw [show (2 - log (4 * π) - c) / 2 - 1 = -c/2 - log (4*π)/2 by ring,
    exp_sub, show exp (log (4*π)/2) = sqrt (4*π) by
      rw [sqrt_eq_rpow, rpow_def_of_pos hp]; congr 1; ring]

theorem cascadeParameter_supercritical (c : ℝ) :
    (exp 1)⁻¹ < cascadeParameter c ↔ c < criticalConstant := by
  rw [cascadeParameter_eq_exp, ← exp_neg, exp_lt_exp]
  constructor <;> intro h <;> linarith

theorem cascadeParameter_subcritical (c : ℝ) :
    cascadeParameter c < (exp 1)⁻¹ ↔ criticalConstant < c := by
  rw [cascadeParameter_eq_exp, ← exp_neg, exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- The exact minimum of the scalar increment in the escape calculation. -/
noncomputable def cascadeIncrement (H : ℝ) : ℝ := if H ≤ 1 then 1 + log H else H

theorem cascadeIncrement_le (H : ℝ) (hH : 0 < H) (x : ℝ) (hx : 0 ≤ x) :
    cascadeIncrement H ≤ H * exp x - x := by
  rw [cascadeIncrement]
  split_ifs with hu
  · have hb := add_one_le_exp (x + log H)
    rw [exp_add, exp_log hH, mul_comm] at hb
    linarith
  · have hb := mul_le_mul_of_nonneg_left (add_one_le_exp x) hH.le
    nlinarith [mul_nonneg (show 0 ≤ H-1 by linarith) hx]

theorem cascadeIncrement_min (H : ℝ) (hH : 0 < H) :
    IsLeast ((fun x : ℝ => H * exp x - x) '' Ici 0) (cascadeIncrement H) := by
  refine ⟨?_, ?_⟩
  · rw [cascadeIncrement]
    split_ifs with hu
    · refine ⟨-log H, mem_Ici.mpr (neg_nonneg.mpr (log_nonpos hH.le hu)), ?_⟩
      change H * exp (-log H) - (-log H) = 1 + log H
      rw [exp_neg, exp_log hH, mul_inv_cancel₀ hH.ne']
      ring
    · exact ⟨0, mem_Ici.mpr le_rfl, by simp⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact cascadeIncrement_le H hH x hx

theorem cascadeIncrement_pos {H : ℝ} (hH : (exp 1)⁻¹ < H) :
    0 < 1 + log H ∧ 1 + log H ≤ cascadeIncrement H := by
  have hH₀ : 0 < H := (inv_pos.mpr (exp_pos _)).trans hH
  have hl := log_lt_log (inv_pos.mpr (exp_pos 1)) hH
  rw [log_inv, log_exp] at hl
  refine ⟨by linarith, ?_⟩
  unfold cascadeIncrement
  split_ifs
  · exact le_rfl
  · linarith [log_le_sub_one_of_pos hH₀]

/-- Lemma 4 reaches or exceeds the threshold within the ceiling bound. -/
theorem cascade_escape {H U : ℝ} (hH : (exp 1)⁻¹ < H) (_hU : 0 < U)
    (x : ℕ → ℝ) (hx₀ : x 0 = 0)
    (hstep : ∀ r, 0 ≤ x r → x r ≤ U → H * exp (x r) ≤ x (r+1)) :
    ∃ r ≤ ⌈U / cascadeIncrement H⌉₊, U ≤ x r := by
  let Δ := cascadeIncrement H
  let R := ⌈U / Δ⌉₊
  have hH₀ : 0 < H := (inv_pos.mpr (exp_pos _)).trans hH
  obtain ⟨hd₀, hd₁⟩ := cascadeIncrement_pos hH
  have hd : 0 < Δ := hd₀.trans_le hd₁
  by_contra! h
  have hl : ∀ r ≤ R, (r : ℝ) * Δ ≤ x r := by
    intro r
    induction r with
    | zero => simp [hx₀]
    | succ r ih =>
      intro hr
      have hr' : r ≤ R := (Nat.le_succ r).trans hr
      have hlow := ih hr'
      have hx : 0 ≤ x r := (by positivity : 0 ≤ (r : ℝ) * Δ).trans hlow
      have hinc := cascadeIncrement_le H hH₀ (x r) hx
      have hs := hstep r hx (h r hr').le
      rw [Nat.cast_succ, add_mul, one_mul]
      change Δ ≤ H * exp (x r) - x r at hinc
      linarith
  have hu := (div_le_iff₀ hd).mp (Nat.le_ceil (U/Δ))
  exact (h R le_rfl).not_ge (hu.trans (hl R le_rfl))

private theorem strictMono_mul_exp_neg :
    StrictMonoOn (fun x : ℝ => x * exp (-x)) (Icc 0 1) := by
  intro x hx y hy hxy
  have hy₀ : 0 < y := hx.1.trans_lt hxy
  have hterm : x / y ≤ 1 + (x-y) := by
    apply (div_le_iff₀ hy₀).mpr
    have h := mul_nonneg (show 0 ≤ 1-y by linarith [hy.2]) (show 0 ≤ y-x by linarith)
    nlinarith
  have hlt : x / y < exp (x-y) := hterm.trans_lt (by
    simpa only [add_comm] using add_one_lt_exp (show x-y ≠ 0 by linarith))
  have h := (div_lt_iff₀ hy₀).mp hlt
  apply (mul_lt_mul_of_pos_right h (exp_pos (-x))).trans_eq
  change exp (x-y) * y * exp (-x) = y * exp (-y)
  rw [mul_comm (exp (x-y)) y, mul_assoc, ← exp_add]
  congr 2
  ring

private theorem fixedPoint_iff (H x : ℝ) :
    x = H * exp x ↔ x * exp (-x) = H := by
  rw [exp_neg, ← div_eq_mul_inv, div_eq_iff (exp_pos x).ne']

/-- The smaller fixed point is the unique one in `(0, 1)`. -/
theorem cascade_unique_fixedPoint {H : ℝ} (hH₀ : 0 < H) (hH : H < (exp 1)⁻¹) :
    ∃! s : ℝ, s ∈ Ioo 0 1 ∧ s = H * exp s := by
  let f (x : ℝ) := x * exp (-x)
  have hf : Continuous f := by fun_prop
  have hHmem : H ∈ Icc (f 0) (f 1) := by
    constructor
    · simpa [f] using hH₀.le
    · simpa [f, exp_neg] using hH.le
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hHmem
  have hs₀ : 0 < s := by
    by_contra! hn
    have he' : s = 0 := le_antisymm hn hs.1
    subst s
    rw [← he] at hH₀
    simp [f] at hH₀
  have hs₁ : s < 1 := by
    by_contra! hn
    have he' : s = 1 := le_antisymm hs.2 hn
    subst s
    rw [← he] at hH
    simp [f, exp_neg] at hH
  refine ⟨s, ⟨⟨hs₀,hs₁⟩, (fixedPoint_iff H s).mpr he⟩, ?_⟩
  intro x hx
  exact strictMono_mul_exp_neg.injOn ⟨hx.1.1.le,hx.1.2.le⟩ hs
    (((fixedPoint_iff H x).mp hx.2).trans he.symm)

theorem cascade_stalls {H : ℝ} (hH₀ : 0 < H) (hH : H < (exp 1)⁻¹)
    (x : ℕ → ℝ) (hx₀ : x 0 = 0) (hstep : ∀ r, x (r+1) = H * exp (x r)) :
    ∃ s ∈ Ioo 0 1, s = H * exp s ∧ StrictMono x ∧ (∀ r, x r < s) ∧ Tendsto x atTop (𝓝 s) := by
  obtain ⟨s, ⟨hs, hsfix⟩, hu⟩ := cascade_unique_fixedPoint hH₀ hH
  have hmono : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro r
    induction r with
    | zero => rw [hstep, hx₀, exp_zero, mul_one]; exact hH₀
    | succ r ih =>
      calc
        x (r+1) = H * exp (x r) := hstep r
        _ < H * exp (x (r+1)) := mul_lt_mul_of_pos_left (exp_lt_exp.mpr ih) hH₀
        _ = x (r+1+1) := (hstep (r+1)).symm
  have hb : ∀ r, x r < s := by
    intro r
    induction r with
    | zero => simpa [hx₀] using hs.1
    | succ r ih =>
      rw [hstep, hsfix]
      exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr ih) hH₀
  have hl := tendsto_atTop_ciSup hmono.monotone ⟨s, fun _ ⟨r,hr⟩ => hr ▸ (hb r).le⟩
  let z := sSup (range x)
  change Tendsto x atTop (𝓝 z) at hl
  have hz₀ : 0 < z := by
    have hz : x 1 ≤ z := le_csSup ⟨s, fun _ ⟨r,hr⟩ => hr ▸ (hb r).le⟩ (mem_range_self 1)
    apply lt_of_lt_of_le _ hz
    rw [show (1 : ℕ) = 0+1 by rfl, hstep, hx₀, exp_zero, mul_one]
    exact hH₀
  have hz₁ : z < 1 := (csSup_le ⟨x 0, mem_range_self 0⟩ fun _ ⟨r,hr⟩ => hr ▸ (hb r).le).trans_lt hs.2
  have hshift : Tendsto (fun r : ℕ => x (r+1)) atTop (𝓝 z) :=
    hl.comp (tendsto_add_atTop_nat 1)
  have hmap : Tendsto (fun r : ℕ => H * exp (x r)) atTop (𝓝 (H * exp z)) :=
    tendsto_const_nhds.mul (continuous_exp.continuousAt.tendsto.comp hl)
  have hzfix : z = H * exp z := tendsto_nhds_unique hshift (by simpa only [hstep] using hmap)
  have hz : z = s := hu z ⟨⟨hz₀,hz₁⟩, hzfix⟩
  exact ⟨s, hs, hsfix, hmono, hb, hz ▸ hl⟩

/-- Theorem 2(a), with the principal fixed point characterized by its unique
location in `(0, 1)` instead of introducing a separate Lambert function. -/
theorem critical_cascade_stalls {c : ℝ} (hc : criticalConstant < c) (x : ℕ → ℝ)
    (hx₀ : x 0 = 0) (hstep : ∀ r, x (r+1) = cascadeParameter c * exp (x r)) :
    ∃ s ∈ Ioo 0 1, s = cascadeParameter c * exp s ∧ StrictMono x ∧
      (∀ r, x r < s) ∧ Tendsto x atTop (𝓝 s) :=
  cascade_stalls (by unfold cascadeParameter; positivity) ((cascadeParameter_subcritical c).mpr hc) x hx₀ hstep

/-- The principal real Lambert branch on the negative interval used in this paper.
Its value is characterized by the unique solution in the interval from minus one to zero. -/
noncomputable def principalLambertOnNegative (t : ℝ) : ℝ :=
  sSup {w : ℝ | w ∈ Icc (-1) 0 ∧ w * exp w = t}

theorem principalLambertOnNegative_fixedPoint {H s : ℝ}
    (hs : s ∈ Icc 0 1) (hf : s = H * exp s) :
    principalLambertOnNegative (-H) = -s := by
  have hfs := (fixedPoint_iff H s).mp hf
  have heq : {w : ℝ | w ∈ Icc (-1) 0 ∧ w * exp w = -H} = {-s} := by
    ext w
    constructor
    · rintro ⟨hw, hf'⟩
      have hneg : -w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have he : (-w) * exp (-(-w)) = H := by rw [neg_neg, neg_mul, hf', neg_neg]
      have hid : -w = s := strictMono_mul_exp_neg.injOn hneg hs (he.trans hfs.symm)
      exact mem_singleton_iff.mpr (by linarith)
    · intro h
      rw [mem_singleton_iff] at h
      subst w
      refine ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rwa [neg_mul, neg_inj]
  rw [principalLambertOnNegative, heq, csSup_singleton]

/-- Exact Lambert-branch form of the subcritical clause of the converse. -/
theorem critical_cascade_stalls_at_lambert {c : ℝ} (hc : criticalConstant < c) (x : ℕ → ℝ)
    (hx₀ : x 0 = 0) (hstep : ∀ r, x (r+1) = cascadeParameter c * exp (x r)) :
    let s := -principalLambertOnNegative (-cascadeParameter c)
    s ∈ Ioo 0 1 ∧ StrictMono x ∧ Tendsto x atTop (𝓝 s) := by
  obtain ⟨s, hs, hfix, hm, _, hlim⟩ := critical_cascade_stalls hc x hx₀ hstep
  simpa [principalLambertOnNegative_fixedPoint ⟨hs.1.le, hs.2.le⟩ hfix] using
    (show s ∈ Ioo 0 1 ∧ StrictMono x ∧ Tendsto x atTop (𝓝 s) from ⟨hs,hm,hlim⟩)

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
