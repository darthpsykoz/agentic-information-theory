import InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrtSupport.Minoration
import InfoTheory.Solutions.UndetectedErrorExponentDmcSupport.ProductVariance

/-! # Free-energy derivative for centered product scores

Retain the Gibbs average on the right of the coordinate gain inequality to
control the derivative of the expected log partition sum.
-/

namespace InfoTheory.Solutions.UndetectedErrorExponentDmcSupport

open InfoTheory.PaperProofs.UndetectedZeroRateDmcSqrt
open scoped BigOperators

variable {Y I : Type*} [Fintype Y] [Fintype I] [Nonempty I] {n : ℕ}

/-- The expected log partition sum, with no normalization by blocklength. -/
noncomputable def freeEnergy (q : Fin n → Y → ℝ) (g : I → Fin n → Y → ℝ) (t : ℝ) : ℝ :=
  pmean q (fun y => Real.log (∑ i, Real.exp (t * lscore g i y)))

/-- The derivative is the expected Gibbs average of the scores. -/
theorem hasDerivAt_freeEnergy (q : Fin n → Y → ℝ) (g : I → Fin n → Y → ℝ) (t : ℝ) :
    HasDerivAt (freeEnergy q g)
      (pmean q (fun y => ∑ i, lgibbs g t y i * lscore g i y)) t := by
  have hlog (y : Fin n → Y) :
      HasDerivAt (fun u => Real.log (∑ i, Real.exp (u * lscore g i y)))
        (∑ i, lgibbs g t y i * lscore g i y) t := by
    have hz : 0 < ∑ i, Real.exp (t * lscore g i y) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hsum : HasDerivAt (fun u => ∑ i, Real.exp (u * lscore g i y))
        (∑ i, Real.exp (t * lscore g i y) * lscore g i y) t := by
      apply HasDerivAt.fun_sum
      intro i _
      simpa using (((hasDerivAt_id t).mul_const (lscore g i y)).exp)
    convert hsum.log hz.ne' using 1
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by simp only [lgibbs]; ring
  unfold freeEnergy pmean
  exact HasDerivAt.fun_sum (fun y _ => (hlog y).const_mul (pmass q y))

/-- Summing the cavity gains gives a lower bound with the full random
pairwise increment energy retained inside the Gibbs average. -/
theorem freeEnergy_deriv_ge_weighted_incr {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (g : I → Fin n → Y → ℝ) {A t : ℝ} (hA : ∀ i k y, |g i k y| ≤ A)
    (hc : ∀ i k, ∑ y, q k y * g i k y = 0) (ht : 0 ≤ t) :
    t * Real.exp (-(6 * t * A)) / 2 *
        pmean q (fun y => ∑ i, ∑ j, lgibbs g t y i * lgibbs g t y j * ∑ k, incr q g k i j) ≤
      deriv (freeEnergy q g) t := by
  rw [(hasDerivAt_freeEnergy q g t).deriv]
  have hsplit : (fun y => ∑ i, ∑ j, lgibbs g t y i * lgibbs g t y j * ∑ k, incr q g k i j) =
      fun y => ∑ k, ∑ i, ∑ j, lgibbs g t y i * lgibbs g t y j * incr q g k i j := by
    funext y
    simp_rw [Finset.mul_sum]
    symm
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset I))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset I))]
  rw [hsplit, pmean_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ k, pmean q (fun y => ∑ i, lgibbs g t y i * g i k (y k)) :=
      Finset.sum_le_sum fun k _ => coord_gain hq g hA hc ht k
    _ = _ := by
      rw [← pmean_sum]
      congr 1
      funext y
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [lscore, Finset.mul_sum]

/-- The gap between the log partition sum and the largest rescaled score. -/
noncomputable def partitionGap (g : I → Fin n → Y → ℝ) (t : ℝ) (y : Fin n → Y) : ℝ :=
  Real.log (∑ i, Real.exp (t * lscore g i y)) - t * lmax g y

theorem lgibbs_le_exp_neg_partitionGap (g : I → Fin n → Y → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (y : Fin n → Y) (i : I) :
    lgibbs g t y i ≤ Real.exp (-partitionGap g t y) := by
  have hz : 0 < ∑ j, Real.exp (t * lscore g j y) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [partitionGap, neg_sub, Real.exp_sub, Real.exp_log hz, lgibbs]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (lscore_le_lmax g y i) ht)) hz.le

/-- On outputs with a large partition gap the weights on distinct indices
carry most of the pair mass. This turns an off-diagonal increment-energy
floor into a derivative lower bound. -/
theorem freeEnergy_deriv_ge_of_gap {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (g : I → Fin n → Y → ℝ) {A t d γ : ℝ} (hA : ∀ i k y, |g i k y| ≤ A)
    (hc : ∀ i k, ∑ y, q k y * g i k y = 0) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (hsep : ∀ i j, i ≠ j → d ≤ ∑ k, incr q g k i j) :
    t * Real.exp (-(6 * t * A)) / 2 *
        (d * (1 - Real.exp (-γ)) * pprob q (fun y => γ ≤ partitionGap g t y)) ≤
      deriv (freeEnergy q g) t := by
  classical
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (freeEnergy_deriv_ge_weighted_incr hq g hA hc ht)
  apply mul_pprob_le_pmean hq
  · intro y
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (lgibbs_nonneg g t y i) (lgibbs_nonneg g t y j))
        (Finset.sum_nonneg fun k _ =>
          Finset.sum_nonneg fun c _ => mul_nonneg (hq.1 k c) (sq_nonneg _))
  · intro y hy
    let w := lgibbs g t y
    have hw0 : ∀ i, 0 ≤ w i := lgibbs_nonneg g t y
    have hw1 : ∑ i, w i = 1 := lgibbs_sum g t y
    have hsmall (i : I) : w i ≤ Real.exp (-γ) :=
      (lgibbs_le_exp_neg_partitionGap g ht y i).trans (Real.exp_le_exp.mpr (neg_le_neg hy))
    have hrow (i : I) :
        ∑ j, w i * w j * (if i = j then 0 else d) = w i * (1 - w i) * d := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [ite_true, mul_zero, add_zero]
      rw [Finset.sum_congr rfl (fun j hj => by
        rw [ite_eq_right (Finset.ne_of_mem_erase hj).symm])]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hs := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
      rw [hw1] at hs
      rw [show (∑ j ∈ Finset.univ.erase i, w j) = 1 - w i by linarith]
    calc
      d * (1 - Real.exp (-γ)) = ∑ i, w i * (1 - Real.exp (-γ)) * d := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hw1]
        ring
      _ ≤ ∑ i, w i * (1 - w i) * d := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_left (hsmall i) 1) (hw0 i)) hd
      _ = ∑ i, ∑ j, w i * w j * (if i = j then 0 else d) := by simp_rw [hrow]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw0 i) (hw0 j))
        by_cases hij : i = j
        · subst j
          simp [incr]
        · simpa [hij] using hsep i j hij

private theorem pmean_lmax_le_freeEnergy_one {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (g : I → Fin n → Y → ℝ) : pmean q (lmax g) ≤ freeEnergy q g 1 := by
  apply pmean_mono hq
  intro y
  obtain ⟨i, hi⟩ := exists_lscore_eq_lmax g y
  rw [← hi, ← Real.log_exp (lscore g i y)]
  apply Real.log_le_log (Real.exp_pos _)
  simpa using (Finset.single_le_sum (s := Finset.univ)
    (f := fun j => Real.exp (lscore g j y)) (fun j _ => (Real.exp_pos _).le)
    (Finset.mem_univ i))

private theorem pprob_partitionGap_ge {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (g : I → Fin n → Y → ℝ) {t γ V : ℝ} (ht : 0 ≤ t) (hγ : 0 < γ)
    (hmean : 2 * γ ≤ freeEnergy q g t - t * freeEnergy q g 1)
    (hvar : pmean q (fun y => (partitionGap g t y - pmean q (partitionGap g t)) ^ 2) ≤ V) :
    1 - V / γ ^ 2 ≤ pprob q (fun y => γ ≤ partitionGap g t y) := by
  have hgap : 2 * γ ≤ pmean q (partitionGap g t) := by
    unfold partitionGap
    rw [pmean_sub, pmean_smul]
    exact hmean.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (pmean_lmax_le_freeEnergy_one hq g) ht) _)
  have hbad : γ ^ 2 * pprob q (fun y => ¬ γ ≤ partitionGap g t y) ≤ V := by
    refine (mul_pprob_le_pmean hq (fun _ => sq_nonneg _) ?_).trans hvar
    intro y hy
    have hdev : γ ≤ -(partitionGap g t y - pmean q (partitionGap g t)) := by
      linarith [lt_of_not_ge hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hdev)
      (show 0 ≤ -(partitionGap g t y - pmean q (partitionGap g t)) + γ by linarith)]
  rw [pprob_compl hq, mul_comm] at hbad
  have hdiv := (le_div_iff₀ (sq_pos_of_pos hγ)).2 hbad
  linarith

/-- The first crossing yields a lower bound on the expected log partition sum at
temperature parameter one. The hypothesis supplies a uniform upper bound on the
variance of the partition gap. Here `d` is the unnormalized pairwise energy. -/
theorem freeEnergy_one_ge_of_gap_variance {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (g : I → Fin n → Y → ℝ) {A γ d V : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ i k y, |g i k y| ≤ A) (hc : ∀ i k, ∑ y, q k y * g i k y = 0)
    (hγ : 0 < γ) (hd : 0 ≤ d) (hsep : ∀ i j, i ≠ j → d ≤ ∑ k, incr q g k i j)
    (hstart : 2 * γ < freeEnergy q g 0) (hV : V ≤ γ ^ 2)
    (hvar : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      pmean q (fun y => (partitionGap g t y - pmean q (partitionGap g t)) ^ 2) ≤ V) :
    ∃ s ∈ Set.Ioc (0 : ℝ) 1,
      (freeEnergy q g 0 - 2 * γ) / s +
        d * (1 - Real.exp (-γ)) * (1 - V / γ ^ 2) * s * Real.exp (-(6 * s * A)) / 4 ≤
      freeEnergy q g 1 := by
  let f := freeEnergy q g
  have hf : Differentiable ℝ f := fun t => (hasDerivAt_freeEnergy q g t).differentiableAt
  let lineGap : ℝ → ℝ := fun t => f t - t * f 1
  have hcont : Continuous lineGap := hf.continuous.sub (continuous_id.mul continuous_const)
  have hzero : 2 * γ < lineGap 0 := by simpa [lineGap, f] using hstart
  have hone : lineGap 1 ≤ 2 * γ := by
    simp only [lineGap, one_mul, sub_self]
    positivity
  let level : Set ℝ := Set.Icc 0 1 ∩ lineGap ⁻¹' {2 * γ}
  have hlevel : IsCompact level :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hcont)
  obtain ⟨u, hu, hue⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn
      (show 2 * γ ∈ Set.Icc (lineGap 1) (lineGap 0) from ⟨hone, hzero.le⟩)
  obtain ⟨s, hs⟩ := hlevel.exists_isLeast ⟨u, hu, hue⟩
  have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hs.1.1
  have hseq : lineGap s = 2 * γ := hs.1.2
  have hspos : 0 < s := by
    by_contra! h
    have hEq : s = 0 := le_antisymm h hs01.1
    exact hzero.ne' (hEq ▸ hseq)
  have habove (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) s) : 2 * γ ≤ lineGap t := by
    by_contra! hbelow
    obtain ⟨v, hv, hva⟩ :=
      intermediate_value_Icc' ht.1.le hcont.continuousOn
        (show 2 * γ ∈ Set.Icc (lineGap t) (lineGap 0) from ⟨hbelow.le, hzero.le⟩)
    have hsv : s ≤ v := hs.2 ⟨⟨hv.1, hv.2.trans (ht.2.le.trans hs01.2)⟩, hva⟩
    exact ht.2.not_ge (hsv.trans hv.2)
  let gain := d * (1 - Real.exp (-γ)) * (1 - V / γ ^ 2) * Real.exp (-(6 * s * A)) / 4
  have hspread : 0 ≤ 1 - Real.exp (-γ) := by
    rw [sub_nonneg, Real.exp_le_one_iff]
    linarith
  have hprob : 0 ≤ 1 - V / γ ^ 2 :=
    sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hγ)).2 hV)
  have hderiv (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) s) : gain * (2 * t) ≤ deriv f t := by
    have ht0 : 0 ≤ t := ht.1.le
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hs01.2⟩
    have htail := pprob_partitionGap_ge hq g ht.1.le hγ (habove t ht) (hvar t ht01)
    have hExp : Real.exp (-(6 * s * A)) ≤ Real.exp (-(6 * t * A)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2.le) hA0]
    calc
      gain * (2 * t) = t * Real.exp (-(6 * s * A)) / 2 *
          (d * (1 - Real.exp (-γ)) * (1 - V / γ ^ 2)) := by dsimp [gain]; ring
      _ ≤ t * Real.exp (-(6 * t * A)) / 2 *
          (d * (1 - Real.exp (-γ)) * pprob q (fun y => γ ≤ partitionGap g t y)) := by
        gcongr
      _ ≤ deriv f t := freeEnergy_deriv_ge_of_gap hq g hA hc ht.1.le hd hsep
  let adjusted : ℝ → ℝ := fun t => f t - gain * t ^ 2
  have hadj (t : ℝ) : HasDerivAt adjusted (deriv f t - gain * (2 * t)) t := by
    have hquadratic : HasDerivAt (fun u : ℝ => gain * u ^ 2) (gain * (2 * t)) t := by
      simpa using (((hasDerivAt_id t).pow 2).const_mul gain)
    exact (hf t).hasDerivAt.fun_sub hquadratic
  have hmono : MonotoneOn adjusted (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hadj t).continuousAt.continuousWithinAt)
      (fun t _ => (hadj t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hadj t).deriv]
    exact sub_nonneg.mpr (hderiv t ht)
  have hend := hmono (show 0 ∈ Set.Icc 0 s from ⟨le_rfl, hspos.le⟩)
    (show s ∈ Set.Icc 0 s from ⟨hspos.le, le_rfl⟩) hspos.le
  refine ⟨s, ⟨hspos, hs01.2⟩, ?_⟩
  change (f 0 - 2 * γ) / s + _ ≤ f 1
  rw [show d * (1 - Real.exp (-γ)) * (1 - V / γ ^ 2) * s *
      Real.exp (-(6 * s * A)) / 4 = gain * s by dsimp [gain]; ring,
    div_add' _ _ _ hspos.ne', div_le_iff₀ hspos]
  dsimp [adjusted] at hend
  dsimp [lineGap] at hseq
  nlinarith

private theorem partitionGap_coordinate_oscillation
    (g : I → Fin n → Y → ℝ) {A t : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ i k y, |g i k y| ≤ A) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (k : Fin n) (y z : Fin n → Y) (hyz : ∀ j, j ≠ k → y j = z j) :
    |partitionGap g t y - partitionGap g t z| ≤ 4 * A := by
  have ht0 : 0 ≤ t := ht.1
  have hscore (u v : Fin n → Y) (huv : ∀ j, j ≠ k → u j = v j) (i : I) :
      lscore g i u - lscore g i v ≤ 2 * A := by
    classical
    rw [lscore, lscore, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · linarith [(abs_le.mp (hA i k (u k))).2, (abs_le.mp (hA i k (v k))).1]
    · intro j _ hj
      rw [huv j hj, sub_self]
    · simp
  let logZ (u : Fin n → Y) := Real.log (∑ i, Real.exp (t * lscore g i u))
  have hlog (u v : Fin n → Y) (huv : ∀ j, j ≠ k → u j = v j) :
      logZ u - logZ v ≤ 2 * A := by
    let Z (w : Fin n → Y) := ∑ i, Real.exp (t * lscore g i w)
    have hp (w : Fin n → Y) : 0 < Z w :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hmul : Z u ≤ Real.exp (2 * t * A) * Z v := by
      unfold Z
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (hscore u v huv i) ht0]
    have h := Real.log_le_log (hp u) hmul
    rw [Real.log_mul (Real.exp_pos _).ne' (hp v).ne', Real.log_exp] at h
    change logZ u ≤ 2 * t * A + logZ v at h
    nlinarith [mul_le_mul_of_nonneg_right ht.2 hA0]
  have hmax (u v : Fin n → Y) (huv : ∀ j, j ≠ k → u j = v j) :
      t * lmax g u - t * lmax g v ≤ 2 * A := by
    obtain ⟨i, hi⟩ := exists_lscore_eq_lmax g u
    have h := (hscore u v huv i).trans' (sub_le_sub_left (lscore_le_lmax g v i) _)
    rw [hi] at h
    nlinarith [mul_le_mul_of_nonneg_left h ht0, mul_le_mul_of_nonneg_right ht.2 hA0]
  have hzy (j : Fin n) (hj : j ≠ k) : z j = y j := (hyz j hj).symm
  change |logZ y - t * lmax g y - (logZ z - t * lmax g z)| ≤ 4 * A
  exact abs_le.mpr ⟨by linarith [hlog z y hzy, hmax y z hyz],
    by linarith [hlog y z hyz, hmax z y hzy]⟩

/-- For inverse temperatures in `[0,1]`, the partition gap has variance at
most `16 * n * A^2`. -/
theorem partitionGap_variance_le {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (g : I → Fin n → Y → ℝ) {A t : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ i k y, |g i k y| ≤ A) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    pmean q (fun y => (partitionGap g t y - pmean q (partitionGap g t)) ^ 2) ≤
      16 * n * A ^ 2 := by
  calc
    _ ≤ n * (4 * A) ^ 2 := pmean_variance_le_of_coordinate_oscillation hq
      (partitionGap g t) (partitionGap_coordinate_oscillation g hA0 hA ht)
    _ = _ := by ring

/-- Finite-block lower bound at parameter one for centered, bounded product scores.
Both `d` and the free energy are unnormalized. -/
theorem freeEnergy_one_ge_of_separation {q : Fin n → Y → ℝ} (hq : IsLaw q)
    (g : I → Fin n → Y → ℝ) {A γ d : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ i k y, |g i k y| ≤ A) (hc : ∀ i k, ∑ y, q k y * g i k y = 0)
    (hγ : 0 < γ) (hd : 0 ≤ d) (hsep : ∀ i j, i ≠ j → d ≤ ∑ k, incr q g k i j)
    (hstart : 2 * γ < freeEnergy q g 0) (hV : 16 * n * A ^ 2 ≤ γ ^ 2) :
    ∃ s ∈ Set.Ioc (0 : ℝ) 1,
      (freeEnergy q g 0 - 2 * γ) / s +
        d * (1 - Real.exp (-γ)) * (1 - 16 * n * A ^ 2 / γ ^ 2) *
          s * Real.exp (-(6 * s * A)) / 4 ≤ freeEnergy q g 1 :=
  freeEnergy_one_ge_of_gap_variance hq g hA0 hA hc hγ hd hsep hstart hV
    (fun _ ht => partitionGap_variance_le hq g hA0 hA ht)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.Solutions.UndetectedErrorExponentDmcSupport
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if namespaceName.isPrefixOf (Lean.privateToUserName name) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no declarations."
  logInfo m!"Axiom guard passed for {checked} declarations."

end InfoTheory.Solutions.UndetectedErrorExponentDmcSupport
