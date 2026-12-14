import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Binary relative entropy and the scalar reverse-KL estimates for the Boolean slice. -/

namespace InfoTheory.PaperProofs.BooleanSliceSharpMlsi

open Set Real
open scoped Topology

/-- Binary KL divergence in nats, as in the manuscript. -/
noncomputable def binaryKL (x q : ℝ) : ℝ :=
  x * log (x / q) + (1 - x) * log ((1 - x) / (1 - q))

/-- Log-odds in nats. -/
noncomputable def logOdds (x : ℝ) : ℝ := log (x / (1 - x))

private theorem logOdds_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    logOdds x = log x - log (1 - x) :=
  log_div hx.1.ne' (sub_pos.mpr hx.2).ne'

private theorem binaryKL_eq {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    binaryKL x q =
      x * (log x - log q) + (1 - x) * (log (1 - x) - log (1 - q)) := by
  rw [binaryKL, log_div hx.1.ne' hq.1.ne',
    log_div (sub_pos.mpr hx.2).ne' (sub_pos.mpr hq.2).ne']

private theorem log_one_sub_hasDerivAt {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun z : ℝ => log (1 - z)) (-(1 - x)⁻¹) x := by
  have h : HasDerivAt (fun z : ℝ => 1 - z) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  simpa [div_eq_mul_inv] using h.log (sub_pos.mpr hx).ne'

private theorem logOdds_hasDerivAt {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt logOdds (1 / (x * (1 - x))) x := by
  have h := (hasDerivAt_log hx.1.ne').fun_sub (log_one_sub_hasDerivAt hx.2)
  have heq : logOdds =ᶠ[𝓝 x] fun z => log z - log (1 - z) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using logOdds_eq hy
  convert h.congr_of_eventuallyEq heq using 1
  field_simp [hx.1.ne', (sub_pos.mpr hx.2).ne'] <;> ring

private theorem binaryKL_hasDerivAt {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => binaryKL z q) (logOdds x - logOdds q) x := by
  have hleft := (hasDerivAt_id x).fun_mul ((hasDerivAt_log hx.1.ne').sub_const (log q))
  have hone : HasDerivAt (fun z : ℝ => 1 - z) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hright := hone.mul ((log_one_sub_hasDerivAt hx.2).sub_const (log (1 - q)))
  have heq : (fun z => binaryKL z q) =ᶠ[𝓝 x]
      fun z => z * (log z - log q) + (1 - z) * (log (1 - z) - log (1 - q)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using binaryKL_eq hy hq
  have h := (hleft.fun_add hright).congr_of_eventuallyEq heq
  convert h using 1
  rw [logOdds_eq hx, logOdds_eq hq]
  simp only [id_eq, one_mul, mul_neg, mul_inv_cancel₀ hx.1.ne',
    mul_inv_cancel₀ (sub_pos.mpr hx.2).ne']
  ring

private theorem le_of_interval_deriv_nonneg {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (hs : ∀ t ∈ Ioo a b, 0 ≤ f' t) :
    f a ≤ f b := by
  rcases hab.eq_or_lt with rfl | hab
  · rfl
  have hcont : ContinuousOn f (Icc a b) := fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope f f' hab hcont
    (fun t ht => hd t ⟨ht.1.le, ht.2.le⟩)
  have h := hs t ht
  rw [heq] at h
  have hmul := mul_nonneg h (sub_nonneg.mpr hab.le)
  rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hmul
  exact sub_nonneg.mp hmul

private theorem quadratic_lower {x q C : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1)
    (hC : ∀ z ∈ Icc (min x q) (max x q), 2 * C ≤ 1 / (z * (1 - z))) :
    C * (x - q) ^ 2 ≤ binaryKL x q := by
  let J := Icc (min x q) (max x q)
  have hJ (z : ℝ) (hz : z ∈ J) : z ∈ Ioo (0 : ℝ) 1 :=
    ⟨(lt_min hx.1 hq.1).trans_le hz.1, hz.2.trans_lt (max_lt hx.2 hq.2)⟩
  let g : ℝ → ℝ := fun z => logOdds z - (2 * C) * (z - q)
  have hg : MonotoneOn g J := by
    intro a ha b hb hab
    have hsub : Icc a b ⊆ J := fun _ hz => ⟨ha.1.trans hz.1, hz.2.trans hb.2⟩
    apply le_of_interval_deriv_nonneg (f' := fun z => 1 / (z * (1 - z)) - 2 * C) hab
    · intro z hz
      have hlin := ((hasDerivAt_id z).sub_const q).const_mul (2 * C)
      simpa [g] using (logOdds_hasDerivAt (hJ z (hsub hz))).fun_sub hlin
    · intro z hz
      exact sub_nonneg.mpr (hC z (hsub ⟨hz.1.le, hz.2.le⟩))
  let f : ℝ → ℝ := fun z => binaryKL z q - C * (z - q) ^ 2
  have hd (z : ℝ) (hz : z ∈ J) : HasDerivAt f (g z - g q) z := by
    have hs := (((hasDerivAt_id z).sub_const q).pow 2).const_mul C
    convert (binaryKL_hasDerivAt (hJ z hz) hq).fun_sub hs using 1 <;> simp [f, g] <;> ring
  have hqJ : q ∈ J := ⟨min_le_right _ _, le_max_right _ _⟩
  have hxJ : x ∈ J := ⟨min_le_left _ _, le_max_left _ _⟩
  have hfq : f q = 0 := by
    simp [f, binaryKL, div_self hq.1.ne', div_self (sub_pos.mpr hq.2).ne']
  have hmin : f q ≤ f x := by
    rcases le_total q x with h | h
    · have hsub : Icc q x ⊆ J := fun _ hz => ⟨hqJ.1.trans hz.1, hz.2.trans hxJ.2⟩
      exact le_of_interval_deriv_nonneg h (fun z hz => hd z (hsub hz))
        (fun z hz => sub_nonneg.mpr (hg hqJ (hsub ⟨hz.1.le, hz.2.le⟩) hz.1.le))
    · have hsub : Icc x q ⊆ J := fun _ hz => ⟨hxJ.1.trans hz.1, hz.2.trans hqJ.2⟩
      have hneg := le_of_interval_deriv_nonneg (f := fun z => -f z) h
        (fun z hz => (hd z (hsub hz)).neg)
        (fun z hz => neg_nonneg.mpr (sub_nonpos.mpr
          (hg (hsub ⟨hz.1.le, hz.2.le⟩) hqJ hz.2.le)))
      linarith
  exact sub_nonneg.mp (hfq ▸ hmin)

/-- Lemma 8. The two quadratic lower bounds for the same natural-log binary KL. -/
theorem binaryKL_quadratic_lower {x q : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    2 * (x - q) ^ 2 ≤ binaryKL x q ∧
      (x - q) ^ 2 / (2 * max x q) ≤ binaryKL x q := by
  have hM : 0 < max x q := hx.1.trans_le (le_max_left _ _)
  have hbt (z : ℝ) (hz : z ∈ Icc (min x q) (max x q)) :
      0 < z * (1 - z) := by
    exact mul_pos ((lt_min hx.1 hq.1).trans_le hz.1)
      (sub_pos.mpr (hz.2.trans_lt (max_lt hx.2 hq.2)))
  constructor
  · apply quadratic_lower hx hq
    intro z hz
    exact (le_div_iff₀ (hbt z hz)).mpr (by nlinarith [sq_nonneg (2 * z - 1)])
  · rw [div_eq_mul_inv, mul_comm]
    apply quadratic_lower hx hq
    intro z hz
    have heq : 2 * (2 * max x q)⁻¹ = (max x q)⁻¹ := by
      field_simp [hM.ne']
    rw [heq]
    have hle : z * (1 - z) ≤ max x q := by
      nlinarith only [hz.2, sq_nonneg z]
    simpa only [one_div] using inv_anti₀ (hbt z hz) hle

/-- Lemma 9. A likelihood-ratio bound converts reverse KL into forward KL. -/
theorem scalar_reverse_to_forward_KL {M t : ℝ} (hM : 1 ≤ M) (ht : 0 < t) (htM : t ≤ M) :
    t * log t - t + 1 ≤ (1 + log M) * (t - 1 - log t) := by
  have hrem : 0 ≤ t - 1 - log t := sub_nonneg.mpr (log_le_sub_one_of_pos ht)
  have hfactor (z : ℝ) (hz : 0 < z) (hzM : z ≤ M) :
      1 + log z ≤ 1 + log M :=
    add_le_add_right (log_le_log hz hzM) 1
  by_cases ht1 : 1 ≤ t
  · have hL : 0 ≤ log t := log_nonneg ht1
    have hexp := quadratic_le_exp_of_nonneg hL
    rw [exp_log ht] at hexp
    calc
      t * log t - t + 1 ≤ (1 + log t) * (t - 1 - log t) := by nlinarith only [hexp]
      _ ≤ (1 + log M) * (t - 1 - log t) :=
        mul_le_mul_of_nonneg_right (hfactor t ht htM) hrem
  · have ht1 : t ≤ 1 := le_of_not_ge ht1
    let f : ℝ → ℝ := fun x => (1 + x) * log x - 2 * (x - 1)
    have hd (z : ℝ) (hz : z ∈ Icc t 1) :
        HasDerivAt f (log z + z⁻¹ - 1) z := by
      have hz0 := ht.trans_le hz.1
      have hlin := (hasDerivAt_const z (1 : ℝ)).fun_add (hasDerivAt_id z)
      have h₂ := ((hasDerivAt_id z).sub_const 1).const_mul (2 : ℝ)
      convert (hlin.fun_mul (hasDerivAt_log hz0.ne')).fun_sub h₂ using 1 <;>
        simp only [id_eq, zero_add, mul_one, one_mul] <;> field_simp [hz0.ne'] <;> ring
    have hf : f t ≤ f 1 := le_of_interval_deriv_nonneg ht1 hd (fun z hz => by
      have hz0 := ht.trans hz.1
      have h := log_le_sub_one_of_pos (inv_pos.mpr hz0)
      rw [log_inv] at h
      linarith)
    have hf₁ : f 1 = 0 := by simp [f]
    rw [hf₁] at hf
    calc
      t * log t - t + 1 ≤ t - 1 - log t := by dsimp [f] at hf; nlinarith only [hf]
      _ ≤ (1 + log M) * (t - 1 - log t) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show 1 ≤ 1 + log M by linarith [log_nonneg hM]) hrem

/-- The numerator of the dictator quotient is the sum of the two binary KLs. -/
theorem binaryKL_symmetrized {x q : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) :
    (x - q) * (logOdds x - logOdds q) = binaryKL x q + binaryKL q x := by
  rw [logOdds_eq hx, logOdds_eq hq, binaryKL_eq hx hq, binaryKL_eq hq hx]
  ring

/-- Binary KL conversion with the exact constant used in the sparse estimate. -/
theorem binaryKL_le_log_mul_reverse {x q : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hqhalf : q ≤ 1 / 2) :
    binaryKL x q ≤ (1 + log (1 / q)) * binaryKL q x := by
  have hq' : 0 < 1 - q := sub_pos.mpr hq.2
  have hx' : 0 < 1 - x := sub_pos.mpr hx.2
  have hM : 1 ≤ 1 / q := (le_div_iff₀ hq.1).mpr (by linarith [hq.2])
  have h₁ := scalar_reverse_to_forward_KL hM (div_pos hx.1 hq.1)
    (div_le_div_of_nonneg_right hx.2.le hq.1.le)
  have h₂ := scalar_reverse_to_forward_KL hM (div_pos hx' hq')
    ((div_le_div_iff₀ hq' hq.1).mpr (by
      nlinarith [mul_nonneg hx.1.le hq.1.le]))
  have hξ := add_le_add (mul_le_mul_of_nonneg_left h₁ hq.1.le)
    (mul_le_mul_of_nonneg_left h₂ hq'.le)
  have ha : q * (x / q * log (x / q) - x / q + 1) +
      (1 - q) * ((1 - x) / (1 - q) * log ((1 - x) / (1 - q)) -
        (1 - x) / (1 - q) + 1) = binaryKL x q := by
    unfold binaryKL
    field_simp [hq.1.ne', hq'.ne'] <;> ring
  have hb : q * (x / q - 1 - log (x / q)) +
      (1 - q) * ((1 - x) / (1 - q) - 1 - log ((1 - x) / (1 - q))) = binaryKL q x := by
    rw [binaryKL_eq hq hx, log_div hx.1.ne' hq.1.ne', log_div hx'.ne' hq'.ne']
    field_simp [hq.1.ne', hq'.ne'] <;> ring
  rw [ha] at hξ
  convert hξ using 1
  rw [← hb]
  ring

/-- The exact infimum over nonconstant one-coordinate tilts, denoted (c(q)). -/
noncomputable def dictatorConstant (q : ℝ) : ℝ :=
  sInf {v | ∃ x ∈ Ioo (0 : ℝ) 1, x ≠ q ∧
    v = (x - q) * (logOdds x - logOdds q) / binaryKL x q}

/-- The nonasymptotic lower bound in Lemma 2(d). -/
theorem dictatorConstant_lower {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (hhalf : q ≤ 1 / 2) :
    1 + 1 / (1 + log (1 / q)) ≤ dictatorConstant q := by
  have hqM : 1 ≤ 1 / q := (le_div_iff₀ hq.1).mpr (by linarith [hq.2])
  have hL : 0 < 1 + log (1 / q) := by linarith [log_nonneg hqM]
  unfold dictatorConstant
  apply le_csInf
  · refine ⟨_, (q + 1) / 2, ⟨by linarith [hq.1], by linarith [hq.2]⟩, ?_, rfl⟩
    intro h
    linarith [hq.2]
  · rintro _ ⟨x, hx, hne, rfl⟩
    have hden : 0 < binaryKL x q :=
      (mul_pos two_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))).trans_le (binaryKL_quadratic_lower hx hq).1
    rw [binaryKL_symmetrized hx hq, le_div_iff₀ hden, add_mul, one_mul]
    have hmul := binaryKL_le_log_mul_reverse hx hq hhalf
    have hmul' := (div_le_iff₀ hL).mpr (show binaryKL x q ≤
      binaryKL q x * (1 + log (1 / q)) by simpa [mul_comm] using hmul)
    rw [one_div_mul_eq_div]
    linarith only [hmul']

end InfoTheory.PaperProofs.BooleanSliceSharpMlsi
