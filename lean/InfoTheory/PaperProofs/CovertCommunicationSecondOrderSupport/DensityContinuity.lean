import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-! Continuity of KL relative to a common finite null law. -/

open InfoTheory Real Set

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

private theorem neg_log_bound {z : ℝ} (hz : 0 ≤ z) :
    -(z * log z) ≤ 4 / exp 1 * z ^ (3/4 : ℝ) := by
  rcases hz.eq_or_lt with h|h
  · subst z; simp
  let u := z ^ (1/4 : ℝ)
  have hu : 0 < u := by unfold u; positivity
  have h1 := self_sub_one_le_mul_log (mul_pos (exp_pos 1) hu).le
  rw [log_mul (exp_pos _).ne' hu.ne', log_exp,
    show log u = 1/4 * log z from log_rpow h _] at h1
  have hz' : u * z ^ (3/4 : ℝ) = z := by
    unfold u
    rw [← rpow_add h, show (1:ℝ)/4 + 3/4 = 1 by norm_num, rpow_one]
  have h2 : -(u * log z) ≤ 4 / exp 1 :=
    (le_div_iff₀ (exp_pos 1)).mpr (by linarith)
  calc
    _ = -(u * log z) * z ^ (3/4 : ℝ) := by
      rw [neg_mul, mul_right_comm u, hz']
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)


private theorem quadratic_minus_log : MonotoneOn (fun x : ℝ => x^2/2 - x*log x) (Ici 0) := by
  have hd (x : ℝ) (hx : x ∈ interior (Ici (0:ℝ))) :
      HasDerivAt (fun x => x^2/2 - x*log x) (x - (log x+1)) x := by
    rw [interior_Ici, mem_Ioi] at hx
    convert (((hasDerivAt_id' x).pow 2).div_const 2).sub (hasDerivAt_mul_log hx.ne') using 1
    norm_num
  refine monotoneOn_of_deriv_nonneg (convex_Ici _)
    ((show Continuous (fun x : ℝ => x^2/2) by fun_prop).sub continuous_mul_log).continuousOn
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [(hd x hx).deriv]
  rw [interior_Ici, mem_Ioi] at hx
  linarith [log_le_sub_one_of_pos hx]

private theorem ordered_mul_log {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    |x*log x - y*log y| ≤ 4 / exp 1 * (x-y) ^ (3/4 : ℝ) + (x-y)*(x+y)/2 := by
  have hx := hy.trans h
  have hz := sub_nonneg.mpr h
  have hsum : y*log y + (x-y)*log (x-y) ≤ x*log x := by
    have hle (u : ℝ) (h0 : 0 ≤ u) (hu : u ≤ x) : u*log u ≤ u*log x := by
      rcases h0.eq_or_lt with rfl|hp
      · simp
      exact mul_le_mul_of_nonneg_left (log_le_log hp hu) h0
    linarith [hle y hy h, hle (x-y) hz (by linarith)]
  have hu := quadratic_minus_log hy hx h
  dsimp at hu
  apply abs_le.mpr
  constructor
  · linarith [neg_log_bound hz, mul_nonneg hz (add_nonneg hx hy)]
  · linarith [show 0 ≤ 4 / exp 1 * (x-y) ^ (3/4 : ℝ) by positivity]


theorem mul_log_continuity_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x*log x - y*log y| ≤ 4 / exp 1 * |x-y| ^ (3/4 : ℝ) + |x-y| *(x+y)/2 := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact ordered_mul_log hy h
  rw [abs_sub_comm x, abs_sub_comm (x*log x), add_comm x y, abs_of_nonneg (sub_nonneg.mpr h)]
  exact ordered_mul_log hx h


variable {Ω : Type*} [Fintype Ω]

noncomputable def nullNorm (N : ProbDist Ω) (f : Ω → ℝ) :=
  Real.sqrt (∑ z, N.pmf z * (f z)^2)

private theorem holder_sum (N : ProbDist Ω) (f : Ω → ℝ) :
    (∑ z, N.pmf z * |f z| ^ (3/4 : ℝ)) ≤ nullNorm N f ^ (3/4 : ℝ) := by
  have h := (Real.concaveOn_rpow (p := 3/8) (by norm_num) (by norm_num)).le_map_sum
    (p := fun z => f z ^ 2) (w := N.pmf) (fun i _ => N.nonneg i)
    N.sum_one (fun i _ => sq_nonneg (f i))
  have he (x : ℝ) : (x^2) ^ (3/8 : ℝ) = |x| ^ (3/4 : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, ← Real.rpow_mul (sq_nonneg x)]
    norm_num
  simp only [smul_eq_mul, he] at h
  unfold nullNorm
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul
    (Finset.sum_nonneg fun i _ => mul_nonneg (N.nonneg i) (sq_nonneg _))]
  norm_num
  exact h

private theorem cross_sum (N : ProbDist Ω) (f g : Ω → ℝ) :
    (∑ z, N.pmf z * |f z| * g z) ≤ nullNorm N f * nullNorm N g := by
  have h := Real.sum_sqrt_mul_sqrt_le Finset.univ
    (f := fun z => N.pmf z * (f z)^2) (g := fun z => N.pmf z * (g z)^2)
    (fun z => mul_nonneg (N.nonneg z) (sq_nonneg _))
    (fun z => mul_nonneg (N.nonneg z) (sq_nonneg _))
  refine le_trans (Finset.sum_le_sum ?_) h
  intro z _
  rw [Real.sqrt_mul (N.nonneg z), Real.sqrt_mul (N.nonneg z),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, mul_mul_mul_comm, Real.mul_self_sqrt (N.nonneg z),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (N.nonneg _) (abs_nonneg _))


private theorem kl_density (F N : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z) :
    klNats F N = ∑ z, N.pmf z * ((F.pmf z/N.pmf z)*log (F.pmf z/N.pmf z)) := by
  rw [klNats_eq_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (hN z).ne']
  split
  · rename_i h
    rw [le_antisymm h (F.nonneg z), zero_mul]
  · rfl

/-- The finite KL estimate in Lemma 1(2) with both displayed constants. -/
theorem kl_l2_continuity (F G N : ProbDist Ω) (hN : ∀ z, 0 < N.pmf z) :
    let f := fun z => F.pmf z / N.pmf z
    let g := fun z => G.pmf z / N.pmf z
    let d := nullNorm N (fun z => f z - g z)
    |klNats F N - klNats G N| ≤ 4 / exp 1 * d ^ (3/4 : ℝ) +
      d * (nullNorm N f + nullNorm N g) / 2 := by
  intro f g d
  let u := fun z => f z - g z
  rw [kl_density F N hN, kl_density G N hN, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ z, (4 / exp 1 * (N.pmf z * |u z| ^ (3/4 : ℝ)) +
        (N.pmf z * |u z| * f z + N.pmf z * |u z| * g z)/2) := by
      apply Finset.sum_le_sum
      intro z _
      rw [← mul_sub, abs_mul, abs_of_pos (hN z)]
      have h := mul_log_continuity_bound (div_nonneg (F.nonneg z) (hN z).le)
        (div_nonneg (G.nonneg z) (hN z).le)
      refine (mul_le_mul_of_nonneg_left h (hN z).le).trans_eq ?_
      unfold u f g
      ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_add_distrib, mul_add d]
      exact add_le_add (mul_le_mul_of_nonneg_left (holder_sum N u) (by positivity))
        (div_le_div_of_nonneg_right (add_le_add (cross_sum N u f) (cross_sum N u g))
          (by norm_num))


/-- Pearson divergence between the alternatives, with the same reference
density as used for the L² norm in the shell comparison. -/
noncomputable def shellChiSq (F G N : ProbDist Ω) :=
  ∑ z, N.pmf z * ((F.pmf z / N.pmf z - G.pmf z / N.pmf z)^2 / (G.pmf z / N.pmf z))

theorem kl_le_shellChiSq (F G N : ProbDist Ω)
    (hG : ∀ z, 0 < G.pmf z) (hN : ∀ z, 0 < N.pmf z) :
    klNats F G ≤ shellChiSq F G N := by
  rw [kl_density F G hG]
  calc
    _ ≤ ∑ z, (N.pmf z * ((F.pmf z / N.pmf z - G.pmf z / N.pmf z)^2 / (G.pmf z / N.pmf z))
        + (F.pmf z - G.pmf z)) := by
      apply Finset.sum_le_sum
      intro z _
      have h := hG z
      have hn := hN z
      rcases (F.nonneg z).eq_or_lt with he|hp
      · rw [← he]
        apply le_of_eq
        field_simp; ring
      have ht := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp h)) hp.le
      rw [← mul_assoc, mul_div_cancel₀ _ h.ne']
      refine ht.trans_eq ?_
      field_simp
      ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, F.sum_one, G.sum_one,
                    sub_self, add_zero]; rfl

private theorem ratio_abs {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (_hc : 0 ≤ C)
    (h : x ≤ C*y) : |x-y| ≤ (C+1)*y := by
  rw [abs_le]
  constructor <;> nlinarith

theorem shellChiSq_le_norm (F G N : ProbDist Ω) (hG : ∀ z, 0 < G.pmf z)
    (hN : ∀ z, 0 < N.pmf z) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, F.pmf z / N.pmf z ≤ C * (G.pmf z / N.pmf z)) :
    shellChiSq F G N ≤ (C+1) * nullNorm N (fun z => F.pmf z/N.pmf z - G.pmf z/N.pmf z) := by
  let u := fun z => F.pmf z/N.pmf z - G.pmf z/N.pmf z
  have hs := cross_sum N u (fun _ => 1)
  have h1 : nullNorm N (fun _ => 1) = 1 := by simp [nullNorm, N.sum_one]
  simp only [h1, mul_one] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ C+1))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  rw [mul_left_comm (C+1)]
  apply mul_le_mul_of_nonneg_left _ (N.nonneg z)
  have hy := div_pos (hG z) (hN z)
  have hr := ratio_abs (div_nonneg (F.nonneg z) (hN z).le) hy hc (h z)
  apply (div_le_iff₀ hy).mpr
  change (u z)^2 ≤ _
  rw [← sq_abs, sq, mul_right_comm (C+1)]
  exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)


run_cmd do
  for result in #[``mul_log_continuity_bound, ``kl_l2_continuity, ``kl_le_shellChiSq, ``shellChiSq_le_norm] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
