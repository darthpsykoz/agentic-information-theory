import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic

/-! The two scalar entropy bounds for the identical-row high-SNR limit. -/

open Set Real

namespace InfoTheory.PaperProofs.OneBitMimoConstellations

noncomputable section

private def logOdds (s : ℝ) : ℝ := (log (1 + s) - log (1 - s)) / 2

private theorem logOdds_hasDerivAt {s : ℝ} (hs₀ : -1 < s) (hs₁ : s < 1) :
    HasDerivAt logOdds (1 / (1 - s ^ 2)) s := by
  have h₀ : 0 < 1 + s := by linarith
  have h₁ : 0 < 1 - s := by linarith
  have ha := (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
  have hb := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
  have h := ((ha.log h₀.ne').sub (hb.log h₁.ne')).div_const 2
  have hprod : 1 - s ^ 2 = (1 + s) * (1 - s) := by ring
  have he : (1 / (1 + s) - -1 / (1 - s)) / 2 = 1 / (1 - s ^ 2) := by
    rw [hprod]
    field_simp
    ring
  change HasDerivAt (fun r : ℝ => (log (1 + r) - log (1 - r)) / 2) _ s
  simpa only [Pi.add_apply, Pi.sub_apply, id_eq, zero_add, zero_sub, he] using h

private theorem logOdds_convex : ConvexOn ℝ (Ico 0 1) logOdds := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 1) ?_ ?_ ?_
  · intro s hs
    exact (logOdds_hasDerivAt (by linarith [hs.1]) hs.2).continuousAt.continuousWithinAt
  · rw [interior_Ico]
    exact fun s hs => (logOdds_hasDerivAt (by linarith [hs.1]) hs.2).differentiableAt.differentiableWithinAt
  · rw [interior_Ico]
    intro s hs t ht hst
    change s ∈ Ioo 0 1 at hs
    change t ∈ Ioo 0 1 at ht
    rw [(logOdds_hasDerivAt (by linarith [hs.1]) hs.2).deriv,
      (logOdds_hasDerivAt (by linarith [ht.1]) ht.2).deriv]
    apply one_div_le_one_div_of_le
    · nlinarith [mul_pos (show 0 < 1 - t by linarith [ht.2]) (show 0 < 1 + t by linarith [ht.1])]
    · exact sub_le_sub_left (pow_le_pow_left₀ hs.1.le hst 2) _

private theorem logOdds_div_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    logOdds s / s ≤ logOdds t / t := by
  have hz : logOdds 0 = 0 := by simp [logOdds]
  have h := logOdds_convex.secant_mono (a := 0) (x := s) (y := t)
    (by norm_num) ⟨hs.le, hst.trans_lt ht⟩ ⟨hs.le.trans hst, ht⟩ hs.ne'
    (hs.trans_le hst).ne' hst
  simpa only [hz, sub_zero] using h

/-- The divergence of a bit of bias s from a fair bit, in nats. -/
def bitBiasDivergence (s : ℝ) : ℝ := log 2 - binEntropy ((1 + s) / 2)

private theorem bitBiasDivergence_hasDerivAt {s : ℝ} (hs₀ : -1 < s) (hs₁ : s < 1) :
    HasDerivAt bitBiasDivergence (logOdds s) s := by
  have h₀ : 0 < (1 + s) / 2 := by linarith
  have h₁ : (1 + s) / 2 < 1 := by linarith
  have harg := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)).div_const 2
  have h := (hasDerivAt_const s (log 2)).sub
    ((hasDerivAt_binEntropy h₀.ne' h₁.ne).comp s harg)
  have he : -( (log (1 - (1 + s) / 2) - log ((1 + s) / 2)) * (1 / 2)) = logOdds s := by
    rw [show 1 - (1+s)/2 = (1-s)/2 by ring,
      log_div (by linarith) (by norm_num), log_div (by linarith) (by norm_num)]
    unfold logOdds
    ring
  change HasDerivAt bitBiasDivergence
    (0 - (log (1 - (1 + s) / 2) - log ((1 + s) / 2)) * ((0 + 1) / 2)) s at h
  simpa only [zero_add, zero_sub, he] using h

private theorem bitBiasDivergence_sqrt_hasDerivAt {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun p => bitBiasDivergence (sqrt p)) (logOdds (sqrt p) / (2 * sqrt p)) p := by
  have h₀ : 0 ≤ sqrt p := sqrt_nonneg _
  have h₁ : sqrt p < 1 := (sqrt_lt (by linarith [hp.1]) (by norm_num)).mpr (by simpa using hp.2)
  simpa [Function.comp_def, div_eq_mul_inv] using
    (bitBiasDivergence_hasDerivAt (by linarith) h₁).comp p (hasDerivAt_sqrt hp.1.ne')

private theorem bitBiasDivergence_sqrt_convex :
    ConvexOn ℝ (Icc 0 1) (fun p => bitBiasDivergence (sqrt p)) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) (by unfold bitBiasDivergence; fun_prop) ?_ ?_
  · rw [interior_Icc]
    exact fun _ hp => (bitBiasDivergence_sqrt_hasDerivAt hp).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro p hp q hq hpq
    rw [(bitBiasDivergence_sqrt_hasDerivAt hp).deriv, (bitBiasDivergence_sqrt_hasDerivAt hq).deriv]
    have h := logOdds_div_mono (sqrt_pos.2 hp.1) (sqrt_le_sqrt hpq)
      ((sqrt_lt hq.1.le (by norm_num)).mpr (by simpa using hq.2))
    simpa only [div_div, mul_comm (2 : ℝ)] using div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 2)

/-- The pointwise entropy lower bound that controls arbitrary input laws
in the identical-row upper bound. -/
theorem binEntropy_ge_parabola {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    4 * log 2 * p * (1 - p) ≤ binEntropy p := by
  have hcase (q : ℝ) (hq : 1 / 2 ≤ q) (hq₁ : q ≤ 1) :
      4 * log 2 * q * (1 - q) ≤ binEntropy q := by
    let s := 2 * q - 1
    have hs₀ : 0 ≤ s := by dsimp [s]; linarith
    have hs₁ : s ≤ 1 := by dsimp [s]; linarith
    have hu : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (show 0 ≤ 1 + s by linarith)]
    have h := bitBiasDivergence_sqrt_convex.2
      (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
      (sub_nonneg.mpr hu) (sq_nonneg s) (show (1 - s ^ 2) + s ^ 2 = 1 by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, sqrt_zero, sqrt_one, sqrt_sq hs₀] at h
    have h0 : bitBiasDivergence 0 = 0 := by
      unfold bitBiasDivergence
      rw [show (1 + 0) / 2 = (2 : ℝ)⁻¹ by norm_num, binEntropy_two_inv, sub_self]
    have h1 : bitBiasDivergence 1 = log 2 := by norm_num [bitBiasDivergence]
    have hq' : (1+s)/2 = q := by dsimp [s]; ring
    rw [h0, h1, mul_zero, zero_add, bitBiasDivergence, hq'] at h
    have he : 4 * log 2 * q * (1 - q) = log 2 - s ^ 2 * log 2 := by dsimp [s]; ring
    linarith only [h, he]
  by_cases hh : 1 / 2 ≤ p
  · exact hcase p hh hp.2
  · have h := hcase (1 - p) (by linarith) (by linarith [hp.1])
    rw [binEntropy_one_sub] at h
    linarith only [h, show 4 * log 2 * p * (1 - p) = 4 * log 2 * (1 - p) * (1 - (1 - p)) by ring]

/-- The limiting information as a function of the disagreement
probability after applying the conditional entropy bound. -/
def disagreementPotential (q : ℝ) : ℝ := log 2 + binEntropy q - 4 * log 2 * q

theorem disagreementPotential_at_optimum : disagreementPotential (1 / 17) = log (17 / 8) := by
  unfold disagreementPotential binEntropy
  have he₁ : log (1 - (1 / 17 : ℝ)) = 4 * log 2 - log 17 := by
    rw [show 1 - (1 / 17 : ℝ) = 2 ^ (4 : ℕ) / 17 by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  rw [log_inv, log_inv, he₁, log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (17 : ℝ) ≠ 0), log_one,
    log_div (by norm_num : (17 : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0)]
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, log_pow]
  ring

/-- The exact upper bound ln(17/8) over all disagreement probabilities. -/
theorem disagreementPotential_le {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    disagreementPotential q ≤ log (17 / 8) := by
  rw [← disagreementPotential_at_optimum]
  have hcv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => -disagreementPotential t) := by
    have hlin : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => 4 * log 2 * t) := by
      refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ _ => ?_⟩
      simp only [smul_eq_mul]
      ring_nf
      exact le_rfl
    exact (((strictConcave_binEntropy.concaveOn.add_const (log 2)).sub hlin).neg).congr
      (fun t _ => by simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, disagreementPotential]; ring)
  have h0 : HasDerivAt (fun t => -disagreementPotential t) 0 (1 / 17) := by
    have h := ((hasDerivAt_const (1 / 17 : ℝ) (log 2)).add
      (hasDerivAt_binEntropy (by norm_num : (1 / 17 : ℝ) ≠ 0) (by norm_num))).sub
      ((hasDerivAt_id (1 / 17 : ℝ)).const_mul (4 * log 2))
    have he : log (1 - (1 / 17 : ℝ)) - log (1 / 17) = 4 * log 2 := by
      rw [← log_div (by norm_num) (by norm_num), show (1-(1/17:ℝ))/(1/17)=2^(4:ℕ) by norm_num,
        log_pow]
      norm_num
    have hh := h.neg
    change HasDerivAt (fun t => -disagreementPotential t)
      (-(0 + (log (1 - (1 / 17 : ℝ)) - log (1 / 17)) - 4 * log 2 * 1)) (1 / 17) at hh
    simpa only [zero_add, mul_one, he, sub_self, neg_zero] using hh
  have hz : derivWithin (fun t => -disagreementPotential t) (Ioi (1 / 17)) (1 / 17) = 0 :=
    h0.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  have hm := hcv.isMinOn_of_rightDeriv_eq_zero (by rw [interior_Icc]; norm_num) hz
  exact neg_le_neg_iff.mp (hm hq)

end
end InfoTheory.PaperProofs.OneBitMimoConstellations
