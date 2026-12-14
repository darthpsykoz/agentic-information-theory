import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.SignedScan
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The asymptotic success regime of the exhaustive signed scan. -/

open MeasureTheory Real Filter Asymptotics
open scoped BigOperators Topology NNReal

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

def ambientDimension (β : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ)^β⌋₊

def spikeSparsity (α β : ℝ) (n : ℕ) : ℕ := ⌊(ambientDimension β n : ℝ)^α⌋₊

def signalStrength (γ : ℝ) (n : ℕ) : ℝ≥0 :=
  ⟨(n : ℝ)^(-γ), rpow_nonneg (Nat.cast_nonneg n) _⟩

private theorem scan_dimensions_valid {α β : ℝ} (hα : 0 ≤ α) (ha : α ≤ 1) (hβ : 0 ≤ β)
    {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ spikeSparsity α β n ∧ spikeSparsity α β n ≤ ambientDimension β n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 1 ≤ ambientDimension β n := (Nat.one_le_floor_iff _).mpr (one_le_rpow hn' hβ)
  have hp' : (1 : ℝ) ≤ ambientDimension β n := by exact_mod_cast hp
  refine ⟨(Nat.one_le_floor_iff _).mpr (one_le_rpow hp' hα), ?_⟩
  have h := rpow_le_rpow_of_exponent_le hp' ha
  rw [rpow_one] at h
  exact Nat.floor_le_of_le h

private theorem scan_log_entropy_bound {α β : ℝ} (hα : 0 ≤ α) (ha : α ≤ 1) (hβ : 0 ≤ β)
    {n : ℕ} (hn : 1 ≤ n) :
    let p := ambientDimension β n
    let k := spikeSparsity α β n
    (k : ℝ)*log (2*exp 1*p/k) ≤ (n : ℝ)^(α*β) * (log (2*exp 1) + β*log n) := by
  intro p k
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  obtain ⟨hk,hkp⟩ := scan_dimensions_valid hα ha hβ hn
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast ((zero_lt_one.trans_le hk).trans_le hkp)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (p : ℝ) ≤ (n : ℝ)^β := Nat.floor_le (rpow_nonneg hn0.le _)
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hkr : (k : ℝ) ≤ (n : ℝ)^(α*β) := by
    calc
      _ ≤ (p : ℝ)^α := Nat.floor_le (rpow_nonneg hp0.le _)
      _ ≤ ((n : ℝ)^β)^α := rpow_le_rpow hp0.le hp hα
      _ = _ := by rw [← rpow_mul hn0.le, mul_comm β]
  have hlog : log (2*exp 1*p/k) ≤ log (2*exp 1) + β*log n := by
    rw [← log_rpow hn0, ← log_mul (by positivity) (by positivity)]
    apply log_le_log (by positivity)
    calc
      _ ≤ 2*exp 1*p := div_le_self (by positivity) hk'
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  have hlog0 : 0 ≤ log (2*exp 1)+β*log (n : ℝ) := by
    have h : 1 ≤ 2*exp (1 : ℝ) := by
      have he := exp_le_exp.mpr (zero_le_one : (0 : ℝ) ≤ 1)
      rw [exp_zero] at he
      linarith
    exact add_nonneg (log_nonneg h) (mul_nonneg hβ (log_nonneg hn'))
  exact (mul_le_mul_of_nonneg_left hlog hk0).trans (mul_le_mul_of_nonneg_right hkr hlog0)

/-- A common lower bound for both rate exponents in the finite-sample scan. -/
private theorem scan_exponents_lower {n : ℕ} (hn : 1 ≤ n) (γ : ℝ) :
    let lam := (signalStrength γ n : ℝ)
    let s := min 1 (1-2*γ)
    (n : ℝ)^s/24 ≤ n*lam^2/(16+8*lam) ∧
      (n : ℝ)^s/64 ≤ n*lam^2/(16*(1+lam)^2) := by
  intro lam s
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn'
  have hl0 : 0 < lam := rpow_pos_of_pos hn0 _
  have hnum : (n : ℝ)*lam^2 = (n : ℝ)^(1-2*γ) := by
    change (n : ℝ)*((n : ℝ)^(-γ))^2 = _
    calc
      _ = (n : ℝ)^(1+(-γ+-γ)) := by rw [rpow_add hn0, rpow_one, rpow_add hn0, pow_two]
      _ = _ := by congr 1; ring
  by_cases hg : 0 ≤ γ
  · have hs : s = 1-2*γ := min_eq_right (by linarith)
    have hl : lam ≤ 1 := by
      change (n : ℝ)^(-γ) ≤ 1
      simpa using rpow_le_rpow_of_exponent_le hn' (neg_nonpos.mpr hg)
    rw [hs, hnum]
    refine ⟨?_, ?_⟩
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (by linarith [hl0] : 0 ≤ 3+lam)]
  · have hg' : γ ≤ 0 := (not_le.mp hg).le
    have hs : s = 1 := min_eq_left (by linarith)
    have hl : 1 ≤ lam := one_le_rpow hn' (neg_nonneg.mpr hg')
    rw [hs, rpow_one]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hx : 0 ≤ 24*lam+16 := by linarith
      have hbase : 16+8*lam ≤ 24*lam^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hx]
      nlinarith only [mul_le_mul_of_nonneg_left hbase hn0.le]
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hbase : 16*(1+lam)^2 ≤ 64*lam^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (by linarith [hl] : 0 ≤ 3*lam+1)]
      exact by nlinarith only [mul_le_mul_of_nonneg_left hbase hn0.le]

private theorem entropy_le_scan_power_eventually {a s β : ℝ} (h : a < s) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^a * (log (2*exp 1)+β*log n) ≤ (n : ℝ)^s/48 := by
  have hs := sub_pos.mpr h
  have hconst : (fun _ : ℝ => log (2*exp 1)) =o[atTop] (fun x : ℝ => x^(s-a)) :=
    isLittleO_const_left.2 (Or.inr ((tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hs))))
  have hlog := hconst.add ((isLittleO_log_rpow_atTop hs).const_mul_left β)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ‖log (2*exp 1)+β*log (n : ℝ)‖ ≤ 1/48 * ‖(n : ℝ)^(s-a)‖ :=
    tendsto_natCast_atTop_atTop.eventually (hlog.def (by norm_num))
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with n hnsmall hn
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
  have hb : log (2*exp 1) + β*log n ≤ (1/48)*(n : ℝ)^(s-a) := by
    refine (le_abs_self _).trans ?_
    simpa [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hn0.le (s-a))] using hnsmall
  have hm := mul_le_mul_of_nonneg_left hb (rpow_nonneg hn0.le a)
  have he : (n : ℝ)^a * (1/48*(n : ℝ)^(s-a)) = (n : ℝ)^s/48 := by
    rw [mul_left_comm, ← rpow_add hn0, show a + (s-a) = s by ring]
    ring
  exact hm.trans_eq he

/-- Proposition 1's rectangular asymptotic regime, including the
nonvanishing and increasing signal strengths. -/
theorem signedScan_error_tendsto_zero {α β γ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1/2))
    (hβ : 0 < β) (hab : α*β < 1) (hγ : α*β < 1-2*γ) :
    Tendsto (fun n : ℕ =>
      let p := ambientDimension β n
      let k := spikeSparsity α β n
      let lam := signalStrength γ n
      (noiseMatrix n p).real (rejects n p k lam) +
        (∑ v : SpikeIndex p k, (plantedMatrix n lam (spikeVector v)).real (rejects n p k lam)ᶜ) /
          (Fintype.card (SpikeIndex p k) : ℝ)) atTop (𝓝 0) := by
  let s := min 1 (1-2*γ)
  have hs : α*β < s := lt_min hab hγ
  have hs0 : 0 < s := (mul_pos hα.1 hβ).trans hs
  have hpow : Tendsto (fun n : ℕ => (n : ℝ)^s) atTop atTop :=
    (tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop
  have htail (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => exp (-((n : ℝ)^s/c))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.atTop_div_const hc hpow))
  have hupper : Tendsto (fun n : ℕ => exp (-((n : ℝ)^s/48)) + exp (-((n : ℝ)^s/64))) atTop (𝓝 0) := by
    simpa using (htail 48 (by norm_num)).add (htail 64 (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall (fun n => add_nonneg measureReal_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) (Nat.cast_nonneg _)))
  · filter_upwards [eventually_ge_atTop (1 : ℕ), entropy_le_scan_power_eventually (β := β) hs]
      with n hn hentropy
    let p := ambientDimension β n
    let k := spikeSparsity α β n
    let lam := signalStrength γ n
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hn)
    have hl : 0 < (lam : ℝ) := rpow_pos_of_pos hn0 _
    have ha : α ≤ 1 := hα.2.le.trans (by norm_num)
    obtain ⟨hk,hkp⟩ := scan_dimensions_valid hα.1.le ha hβ.le hn
    have hlog := (scan_log_entropy_bound hα.1.le ha hβ.le hn).trans hentropy
    obtain ⟨h₁,h₂⟩ := scan_exponents_lower hn γ
    apply add_le_add
    · refine (scan_typeI n p k hk hkp hl).trans (exp_le_exp.mpr ?_)
      linarith only [hlog,h₁]
    · refine (scan_typeII n p k hk hkp hl).trans (exp_le_exp.mpr ?_)
      calc
        _ = -((n : ℝ)*(lam : ℝ)^2/(16*(1+(lam : ℝ))^2)) := by ring
        _ ≤ _ := neg_le_neg h₂

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
