import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.EmptyPool
import Mathlib.Topology.Order.Compact

/-! The uniform approximation of the noisy group-testing deletion term. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

noncomputable def logLikelihoodStep (p : ℝ) : ℝ := Real.log ((1 - p) / p)

noncomputable def tiltGain (p s : ℝ) : ℝ :=
  1 - (1 - p) * Real.exp (-s * logLikelihoodStep p) -
    p * Real.exp (s * logLikelihoodStep p)

noncomputable def logMoment (p s q : ℝ) : ℝ :=
  -Real.log (1 - q * tiltGain p s)

noncomputable def rowDeletion (θ p x : ℝ) : ℝ :=
  sSup ((fun s => x * logMoment p s (Real.exp (-x)) / (θ + s * (1 - θ))) ''
    Set.Icc 0 (1 / 2 : ℝ))

/-- The single-letter log moment divided by the tilted sparsity weight. -/
noncomputable def normalizedLogMoment (θ p q s : ℝ) : ℝ :=
  logMoment p s q / (θ + s * (1 - θ))

/-- The maximum of the Appendix B deletion objective before multiplication
by the normalized pool size. -/
noncomputable def deletionTiltMaximum (θ p q : ℝ) : ℝ :=
  sSup (normalizedLogMoment θ p q '' Set.Icc 0 (1 / 2))

private theorem tiltGain_bounds {p s : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |tiltGain p s| ≤ 1 ∧ tiltGain p s ≤ 1 - p := by
  have hp₁ : 0 ≤ 1 - p := by linarith
  have hs₀ : 0 ≤ s := hs.1
  have hs₁ : s ≤ 1 := hs.2.trans (by norm_num)
  have hratio : 0 < (1 - p) / p := div_pos (by linarith) hp
  have hstep : 0 ≤ logLikelihoodStep p := by
    apply Real.log_nonneg
    exact (one_le_div hp).mpr (by linarith)
  have hlow : 1 ≤ Real.exp (s * logLikelihoodStep p) :=
    Real.one_le_exp_iff.mpr (mul_nonneg hs₀ hstep)
  have hhigh : Real.exp (s * logLikelihoodStep p) ≤ (1 - p) / p := by
    rw [← Real.exp_log hratio]
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_left hstep hs₁)
  have hn : Real.exp (-s * logLikelihoodStep p) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs₀) hstep)
  have h₁ := mul_le_of_le_one_right hp₁ hn
  have h₂ : p * Real.exp (s * logLikelihoodStep p) ≤ 1 - p := by
    rwa [mul_comm, ← le_div_iff₀ hp]
  have h₃ : p ≤ p * Real.exp (s * logLikelihoodStep p) :=
    le_mul_of_one_le_right hp.le hlow
  unfold tiltGain
  constructor
  · exact abs_le.mpr ⟨by linarith, by
      linarith [mul_nonneg hp₁ (Real.exp_pos (-s * logLikelihoodStep p)).le,
        mul_nonneg hp.le (Real.exp_pos (s * logLikelihoodStep p)).le]⟩
  · linarith [mul_nonneg hp₁ (Real.exp_pos (-s * logLikelihoodStep p)).le]

private theorem logMoment_arg_ge {p q s : ℝ} (hp : 0 < p) (hp' : p < 1 / 2)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    p ≤ 1 - q * tiltGain p s := by
  have h := mul_le_mul_of_nonneg_left (tiltGain_bounds hp hp' hs).2 hq.1
  have hb : q * (1 - p) ≤ 1 - p := mul_le_of_le_one_left (by linarith) hq.2
  linarith

private theorem denom_ge {θ s : ℝ} (hθ : θ < 1) (hs : 0 ≤ s) :
    θ ≤ θ + s * (1 - θ) := le_add_of_nonneg_right (mul_nonneg hs (sub_nonneg.mpr hθ.le))

private theorem tiltMoment_continuous {θ p q : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : 0 < p) (hp' : p < 1 / 2) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousOn (normalizedLogMoment θ p q) (Set.Icc 0 (1 / 2)) := by
  unfold normalizedLogMoment logMoment
  have harg : Continuous (fun s : ℝ => 1 - q * tiltGain p s) := by
    unfold tiltGain
    fun_prop
  refine (harg.continuousOn.log (fun s hs => (hp.trans_le (logMoment_arg_ge hp hp' hq hs)).ne')).neg.div
    (by fun_prop) (fun s hs => (hθ.trans_le (denom_ge hθ' hs.1)).ne')

private theorem tiltInterval_nonempty : (Set.Icc (0 : ℝ) (1 / 2)).Nonempty :=
  ⟨0, le_rfl, by norm_num⟩

/-- The supremum defining the tilt objective is a maximum on the exact
interval of allowed tilts. -/
theorem deletionTiltMaximum_attained {θ p q : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : 0 < p) (hp' : p < 1 / 2) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s ∈ Set.Icc (0 : ℝ) (1 / 2),
      deletionTiltMaximum θ p q = logMoment p s q / (θ + s * (1 - θ)) := by
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn tiltInterval_nonempty
    (tiltMoment_continuous hθ hθ' hp hp' hq)
  refine ⟨s, hs, IsGreatest.csSup_eq ⟨⟨s, hs, rfl⟩, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  exact hmax ht

private theorem abs_log_sub_log_le {p u v : ℝ} (hp : 0 < p)
    (hu : p ≤ u) (hv : p ≤ v) :
    |Real.log u - Real.log v| ≤ |u - v| / p := by
  suffices h : ∀ a b : ℝ, p ≤ a → p ≤ b → b ≤ a →
      Real.log a - Real.log b ≤ (a - b) / p by
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (hp.trans_le hu) huv)),
        abs_of_nonpos (sub_nonpos.mpr huv), neg_sub, neg_sub]
      exact h v u hv hu huv
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hp.trans_le hv) hvu)),
        abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact h u v hu hv hvu
  intro a b ha hb hba
  have hb₀ := hp.trans_le hb
  calc
    Real.log a - Real.log b = Real.log (a / b) :=
      (Real.log_div (hp.trans_le ha).ne' hb₀.ne').symm
    _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos (hp.trans_le ha) hb₀)
    _ = (a - b) / b := by rw [sub_div, div_self hb₀.ne']
    _ ≤ (a - b) / p := div_le_div_of_nonneg_left (sub_nonneg.mpr hba) hp hb

private theorem tiltMoment_lipschitz {θ p q q' s : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : 0 < p) (hp' : p < 1 / 2) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hq' : q' ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |normalizedLogMoment θ p q s - normalizedLogMoment θ p q' s| ≤
      |q - q'| / (p * θ) := by
  have hb := denom_ge hθ' hs.1
  have hb₀ := hθ.trans_le hb
  have harg := abs_log_sub_log_le hp (logMoment_arg_ge hp hp' hq hs)
    (logMoment_arg_ge hp hp' hq' hs)
  rw [show (1 - q * tiltGain p s) - (1 - q' * tiltGain p s) = -(q - q') * tiltGain p s by ring,
    abs_mul, abs_neg] at harg
  unfold normalizedLogMoment logMoment
  rw [← sub_div, abs_div, abs_of_pos hb₀, neg_sub_neg, abs_sub_comm]
  calc
    _ ≤ ((|q - q'| * |tiltGain p s|) / p) / (θ + s * (1 - θ)) :=
      div_le_div_of_nonneg_right harg hb₀.le
    _ ≤ (|q - q'| / p) / (θ + s * (1 - θ)) := by
      gcongr
      exact mul_le_of_le_one_right (abs_nonneg _) (tiltGain_bounds hp hp' hs).1
    _ ≤ (|q - q'| / p) / θ := div_le_div_of_nonneg_left (by positivity) hθ hb
    _ = _ := by rw [div_div]

private theorem deletionTiltMaximum_lipschitz {θ p q q' : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : 0 < p) (hp' : p < 1 / 2) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (hq' : q' ∈ Set.Icc (0 : ℝ) 1) :
    |deletionTiltMaximum θ p q - deletionTiltMaximum θ p q'| ≤ |q - q'| / (p * θ) := by
  suffices h : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      deletionTiltMaximum θ p u - deletionTiltMaximum θ p v ≤ |u - v| / (p * θ) by
    refine abs_le.mpr ⟨?_, h q q' hq hq'⟩
    have hrev := h q' q hq' hq
    rw [abs_sub_comm q' q] at hrev
    linarith
  intro u v hu hv
  obtain ⟨s, hs, hmax⟩ := deletionTiltMaximum_attained hθ hθ' hp hp' hu
  have hdom : normalizedLogMoment θ p v s ≤ deletionTiltMaximum θ p v :=
    le_csSup (isCompact_Icc.bddAbove_image (tiltMoment_continuous hθ hθ' hp hp' hv)) ⟨s, hs, rfl⟩
  calc
    _ ≤ normalizedLogMoment θ p u s - normalizedLogMoment θ p v s := by
      rw [hmax]; exact sub_le_sub_left hdom _
    _ ≤ _ := (le_abs_self _).trans (tiltMoment_lipschitz hθ hθ' hp hp' hu hv hs)

/-- Pull out the nonnegative normalized row size from the deletion maximum. -/
theorem rowDeletion_eq_mul_max {θ p x : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : 0 < p) (hp' : p < 1 / 2) (hx : 0 ≤ x) :
    rowDeletion θ p x = x * deletionTiltMaximum θ p (Real.exp (-x)) := by
  have hq : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
  obtain ⟨s, hs, hmax⟩ := deletionTiltMaximum_attained hθ hθ' hp hp' hq
  rw [hmax, ← mul_div_assoc]
  refine IsGreatest.csSup_eq ⟨⟨s, hs, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  change x * logMoment p t (Real.exp (-x)) / (θ + t * (1 - θ)) ≤
    x * logMoment p s (Real.exp (-x)) / (θ + s * (1 - θ))
  rw [mul_div_assoc, mul_div_assoc, ← hmax]
  exact mul_le_mul_of_nonneg_left (le_csSup (isCompact_Icc.bddAbove_image
    (tiltMoment_continuous hθ hθ' hp hp' hq)) ⟨t, ht, rfl⟩) hx

private theorem abs_exp_neg_sub_le {u x y : ℝ} (hx : u ≤ x) (hy : u ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ Real.exp (-u) * |x - y| := by
  suffices h : ∀ a b : ℝ, u ≤ a → a ≤ b →
      Real.exp (-a) - Real.exp (-b) ≤ Real.exp (-u) * (b - a) by
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy))),
        abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact h x y hx hxy
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hyx))),
        abs_of_nonneg (sub_nonneg.mpr hyx), neg_sub]
      exact h y x hy hyx
  intro a b ha hab
  have he : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = Real.exp (-a) * (1 - Real.exp (a - b)) := by rw [he]; ring
    _ ≤ Real.exp (-a) * (b - a) := by
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (a - b)])
        (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ha))
      (sub_nonneg.mpr hab)

private theorem mul_exp_neg_half_le (x : ℝ) : x * Real.exp (-x / 2) ≤ 2 := by
  have h := (Real.mul_exp_neg_le_exp_neg_one (x / 2)).trans
    (Real.exp_le_one_iff.mpr (by norm_num))
  rw [neg_div]
  linarith

private theorem sq_mul_exp_neg_half_le {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x / 2) ≤ 16 := by
  have h := (Real.mul_exp_neg_le_exp_neg_one (x / 4)).trans
    (Real.exp_le_one_iff.mpr (by norm_num))
  have hsq := mul_le_mul h h (by positivity) zero_le_one
  rw [show -x / 2 = -(x / 4) + -(x / 4) by ring, Real.exp_add]
  nlinarith only [hsq]

/-- A row-size independent bound for the weighted difference between the
Bernoulli empty-pool probability and the exponential approximation.
Here `α` is the unthinned fraction and `η` is the thinning fraction. -/
theorem weightedBernoulliPoolError {α η : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hη : η ∈ Set.Icc (0 : ℝ) (1 / 2)) {r : ℕ} (hr : 1 ≤ r) :
    let ρ := (1 - η) * α
    let x := α * r
    x * |(1 - ρ) ^ (r - 1) - Real.exp (-x)| ≤ Real.exp 1 * (16 * η + 34 * ρ) := by
  dsimp only
  let ρ := (1 - η) * α
  let x := α * (r : ℝ)
  let m : ℝ := (r - 1 : ℕ)
  let u := m * ρ
  let d := -(m * Real.log (1 - ρ))
  change x * |(1 - ρ) ^ (r - 1) - Real.exp (-x)| ≤ Real.exp 1 * (16 * η + 34 * ρ)
  have hη₀ := hη.1
  have hη₁ := hη.2
  have hρ₀ : 0 ≤ ρ := mul_nonneg (by linarith) hα.1
  have hρ₁ : ρ ≤ 1 / 2 :=
    (mul_le_of_le_one_left hα.1 (sub_le_self _ hη₀)).trans hα.2
  have hx : 0 ≤ x := mul_nonneg hα.1 (Nat.cast_nonneg _)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hu : u = (1 - η) * x - ρ := by
    dsimp [u, m, x, ρ]
    rw [Nat.cast_sub hr, Nat.cast_one]
    ring
  have hηx : 0 ≤ η * x := mul_nonneg hη₀ hx
  have hu_le : u ≤ x := by rw [hu]; nlinarith
  have hhalf : x / 2 - ρ ≤ u := by
    rw [hu]
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ 1 - η by linarith) hx
    linarith
  have hpos : 0 < 1 - ρ := by linarith
  have hlog₀ : ρ ≤ -Real.log (1 - ρ) := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlog₁ : -Real.log (1 - ρ) ≤ ρ + 2 * ρ ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos hpos
    have he : (1 - ρ)⁻¹ - 1 = ρ / (1 - ρ) := by
      field_simp [hpos.ne']
      ring
    have hbound : ρ / (1 - ρ) ≤ ρ + 2 * ρ ^ 2 := by
      apply (div_le_iff₀ hpos).mpr
      have hmul := mul_nonneg (sq_nonneg ρ) (show 0 ≤ 1 - 2 * ρ by linarith)
      nlinarith only [hmul]
    linarith
  have hud : u ≤ d := by
    change m * ρ ≤ -(m * Real.log (1 - ρ))
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left hlog₀ hm
  have hd : d ≤ u + 2 * ρ * x := by
    have h := mul_le_mul_of_nonneg_left hlog₁ hm
    have h' := mul_le_mul_of_nonneg_left hu_le (show 0 ≤ 2 * ρ by positivity)
    change 2 * ρ * (m * ρ) ≤ 2 * ρ * x at h'
    dsimp [d, u]
    nlinarith only [h, h']
  have hdist : |d - x| ≤ (η + 2 * ρ) * x + ρ := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [hu] at hud
      nlinarith only [hud, mul_nonneg hρ₀ hx]
    · nlinarith only [hd, hu_le, hηx, hρ₀]
  have hq : (1 - ρ) ^ (r - 1) = Real.exp (-d) := by
    dsimp [d, m]
    rw [neg_neg, Real.exp_nat_mul, Real.exp_log hpos]
  have htail : Real.exp (-u) ≤ Real.exp 1 * Real.exp (-x / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hweighted : x * Real.exp (-x / 2) * ((η + 2 * ρ) * x + ρ) ≤
      16 * η + 34 * ρ := by
    calc
      _ = (η + 2 * ρ) * (x ^ 2 * Real.exp (-x / 2)) +
          ρ * (x * Real.exp (-x / 2)) := by ring
      _ ≤ (η + 2 * ρ) * 16 + ρ * 2 := add_le_add
        (mul_le_mul_of_nonneg_left (sq_mul_exp_neg_half_le hx) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_exp_neg_half_le x) hρ₀)
      _ = _ := by ring
  rw [hq]
  calc
    _ ≤ x * (Real.exp (-u) * |d - x|) :=
      mul_le_mul_of_nonneg_left (abs_exp_neg_sub_le hud hu_le) hx
    _ ≤ x * ((Real.exp 1 * Real.exp (-x / 2)) * ((η + 2 * ρ) * x + ρ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul htail hdist (abs_nonneg _) (by positivity)) hx
    _ = Real.exp 1 * (x * Real.exp (-x / 2) * ((η + 2 * ρ) * x + ρ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweighted (Real.exp_pos _).le

/-- Appendix B, uniform approximation of the row-wise deletion term.
The cutoff is independent of the row size and hence of the array of rows.
The estimate in fact holds without the manuscript's upper row-size bound. -/
theorem uniformRowDeletion (θ p : ℝ) (hθ : 0 < θ) (hθ' : θ < 1)
    (hp : 0 < p) (hp' : p < 1 / 2) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      let k := ⌊(n : ℝ) ^ θ⌋₊
      let ρ := (1 - 1 / Real.log n) * ((k : ℝ) / n)
      let x := normalizedPool n k r
      |x * deletionTiltMaximum θ p ((1 - ρ) ^ (r - 1)) - rowDeletion θ p x| < ε := by
  intro ε hε
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp hNat
  have hη : Tendsto (fun n : ℕ => 1 / Real.log n) atTop (𝓝 0) := by
    refine hLog.inv_tendsto_atTop.congr' (Eventually.of_forall ?_)
    intro n
    exact (one_div (Real.log n)).symm
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ θ / n) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ')).comp hNat).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (n : ℝ) ^ (-(1 - θ)) = (n : ℝ) ^ θ / n
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub (Nat.cast_pos.mpr hn), Real.rpow_one]
  let a := min (1 / 2) (ε * (p * θ) / (100 * Real.exp 1))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hLog.eventually_ge_atTop (2 : ℝ),
    hη.eventually (gt_mem_nhds ha), hsmall.eventually (gt_mem_nhds ha)] with
      n hn hLn hηa hαa
  dsimp only at hηa hαa ⊢
  intro r hr
  let k := ⌊(n : ℝ) ^ θ⌋₊
  let α := (k : ℝ) / n
  let η := 1 / Real.log n
  let ρ := (1 - η) * α
  let x := normalizedPool n k r
  let q := (1 - ρ) ^ (r - 1)
  change |x * deletionTiltMaximum θ p q - rowDeletion θ p x| < ε
  have hη₀ : 0 ≤ η := div_nonneg zero_le_one (by linarith)
  have hη₁ : η ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hLn
  have hα₀ : 0 ≤ α := by positivity
  have hαUpper : α ≤ (n : ℝ) ^ θ / n := div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)
  have haHalf : a ≤ 1 / 2 := min_le_left _ _
  have hα₁ : α ≤ 1 / 2 := (hαUpper.trans_lt hαa).le.trans haHalf
  have hρ₀ : 0 ≤ ρ := mul_nonneg (by linarith) hα₀
  have hρ₁ : ρ ≤ α := mul_le_of_le_one_left hα₀ (sub_le_self _ hη₀)
  have hρa : ρ < a := (hρ₁.trans hαUpper).trans_lt hαa
  have hx : x = α * r := by dsimp [x, normalizedPool, α]; ring
  have hx₀ : 0 ≤ x := hx.symm ▸ mul_nonneg hα₀ (Nat.cast_nonneg r)
  have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg (by linarith [hρ₁.trans hα₁]) _, pow_le_one₀
      (by linarith [hρ₁.trans hα₁]) (by linarith)⟩
  have hq' : Real.exp (-x) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx₀)⟩
  have hprob : x * |q - Real.exp (-x)| ≤ Real.exp 1 * (16 * η + 34 * ρ) := by
    rw [hx]
    exact weightedBernoulliPoolError ⟨hα₀, hα₁⟩ ⟨hη₀, hη₁⟩ hr
  rw [rowDeletion_eq_mul_max hθ hθ' hp hp' hx₀, ← mul_sub, abs_mul, abs_of_nonneg hx₀]
  calc
    _ ≤ x * (|q - Real.exp (-x)| / (p * θ)) :=
      mul_le_mul_of_nonneg_left (deletionTiltMaximum_lipschitz hθ hθ' hp hp' hq hq') hx₀
    _ = (x * |q - Real.exp (-x)|) / (p * θ) := by rw [mul_div_assoc]
    _ ≤ (Real.exp 1 * (16 * η + 34 * ρ)) / (p * θ) :=
      div_le_div_of_nonneg_right hprob (mul_nonneg hp.le hθ.le)
    _ < ε := by
      apply (div_lt_iff₀ (mul_pos hp hθ)).mpr
      have haUpper : a ≤ ε * (p * θ) / (100 * Real.exp 1) := min_le_right _ _
      have haMul := (le_div_iff₀ (show 0 < 100 * Real.exp 1 by positivity)).mp haUpper
      have hηa' : η < a := hηa
      have hmul := mul_lt_mul_of_pos_left (show 16 * η + 34 * ρ < 100 * a by linarith)
        (Real.exp_pos (1 : ℝ))
      nlinarith only [hmul, haMul]

open Lean in
run_cmd do
  let axioms ← Lean.collectAxioms ``rowDeletion_eq_mul_max
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "rowDeletion_eq_mul_max depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
