import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DensityContinuity

/-! Inverse moments of sparse product likelihoods and a threshold estimate
for the sharper binary chi-square comparison. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Ω Z I : Type*} [Fintype Ω] [Fintype Z] [Fintype I]

noncomputable def inverseMoment (G N : ProbDist Ω) (t : ℝ) :=
  ∑ z, N.pmf z * exp (-t * log (G.pmf z / N.pmf z))

private theorem tilt_exp {s t : ℝ} (hs : |s| ≤ 1/2) (ht : 0 ≤ t) (hst : 2*t*|s| ≤ 1) :
    exp (-t * log (1+s)) ≤ 1 - t*s + (2*t + 4*t^2)*s^2 := by
  have hp : 0 < 1+s := by linarith [(abs_le.mp hs).1]
  have hl : s - 2*s^2 ≤ log (1+s) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hp)
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1+2*s by linarith [(abs_le.mp hs).1])]
  have h : |-t * (s - 2*s^2)| ≤ 2*t*|s| := by
    rw [abs_mul, abs_neg, abs_of_nonneg ht]
    have hh : |s - 2*s^2| ≤ 2*|s| := by
      rw [abs_le]
      constructor <;> nlinarith [neg_abs_le s, le_abs_self s, sq_abs s, abs_nonneg s]
    nlinarith [mul_le_mul_of_nonneg_left hh ht]
  refine (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr ht))).trans ?_
  have hu := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans hst))
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow (2*t) |s|, sq_abs] at hs2
  linarith only [hu,hs2]

private theorem inverse_product (G N : ProbDist Z) (hG : ∀ z, 0 < G.pmf z)
    (hN : ∀ z, 0 < N.pmf z) (n : ℕ) (t : ℝ) :
    inverseMoment (iidDist G n) (iidDist N n) t = inverseMoment G N t ^ n := by
  let f := fun (_ : Fin n) z => N.pmf z * exp (-t * log (G.pmf z/N.pmf z))
  calc
    _ = ∑ x : Fin n → Z, ∏ i, f i (x i) := by
      apply sum_congr rfl
      intro x _
      unfold f
      rw [prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum,
        ← Real.log_prod (fun i _ => (div_pos (hG (x i)) (hN (x i))).ne'), prod_div_distrib]
      rfl
    _ = _ := by rw [← Fintype.prod_sum f]; simp [f,inverseMoment]


/-- Uniform product estimate, for any order t, once the single-letter
perturbation has size at most 1/(2t). -/
theorem reference_inverseMoment (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) (n : ℕ) (m : I → ℕ)
    (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2)
    {e t : ℝ} (he : ∀ z, |referenceScore Q₀ Q n m z| ≤ e)
    (ht : 0 ≤ t) (hte : 2*t*e ≤ 1) :
    inverseMoment (iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n) (iidDist Q₀ n) t ≤
      exp (n * ((2*t+4*t^2)*e^2)) := by
  let s := referenceScore Q₀ Q n m
  let G := referenceMarginal Q₀ Q hQ₀ n m hs
  have hG (z) : 0 < G.pmf z := mul_pos (hQ₀ z)
    (show 0 < 1+referenceScore Q₀ Q n m z by linarith [(abs_le.mp (hs z)).1])
  rw [inverse_product G Q₀ hG hQ₀, Real.exp_nat_mul]
  have h0 : 0 ≤ inverseMoment G Q₀ t :=
    sum_nonneg fun z _ => mul_nonneg (Q₀.nonneg _) (exp_pos _).le
  apply pow_le_pow_left₀ h0
  let C := (2*t+4*t^2)*e^2
  calc
    _ ≤ ∑ z, (Q₀.pmf z * (C+1) - t*(Q₀.pmf z * s z)) := by
      apply sum_le_sum
      intro z _
      have hh : G.pmf z / Q₀.pmf z = 1+s z :=
        mul_div_cancel_left₀ _ (hQ₀ z).ne'
      rw [hh]
      have h := tilt_exp (hs z) ht
        ((mul_le_mul_of_nonneg_left (he z) (by positivity : 0 ≤ 2*t)).trans hte)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (he z) 2
      rw [sq_abs] at hsq
      have hb := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2*t+4*t^2)
      have hi : exp (-t * log (1+s z)) ≤ 1-t*s z+C := by unfold s C; linarith
      exact (mul_le_mul_of_nonneg_left hi (Q₀.nonneg z)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_sub_distrib, ← sum_mul, ← mul_sum, Q₀.sum_one, one_mul]
      unfold s
      rw [referenceScore_centered Q₀ Q hQ₀, mul_zero, sub_zero]
      exact add_one_le_exp _


private theorem threshold_point {f g C t u : ℝ} (hf : 0 ≤ f) (hg : 0 < g)
    (hc : f ≤ C*g) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (f-g)^2 / g ≤ exp u * (f-g)^2 + (C+1)^2 * exp (-t*u) * exp (-t*log g) := by
  rcases le_total (-u) (log g) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [div_eq_mul_inv, mul_comm, ← Real.exp_log hg, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (sq_nonneg _)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 : g ≤ 1 := (log_nonpos_iff hg.le).mp (by linarith)
    have h2 : 1 ≤ exp (-t*u) * exp (-t*log g) := by
      rw [← exp_add, one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left h ht]
    have h3 : |f-g| ≤ (C+1)*g := by
      rw [abs_le]
      constructor <;> nlinarith
    rw [mul_assoc]
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) h2)
    rw [div_le_iff₀ hg]
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, mul_pow] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _))


/-- Split according to whether the density of G falls below exp(-u). -/
theorem shellChiSq_threshold (F G N : ProbDist Ω)
    (hG : ∀ z, 0 < G.pmf z) (hN : ∀ z, 0 < N.pmf z)
    {C t u : ℝ} (hc : ∀ z, F.pmf z / N.pmf z ≤ C*(G.pmf z / N.pmf z))
    (ht : 0 ≤ t) (hu : 0 ≤ u) :
    shellChiSq F G N ≤ exp u * (nullNorm N (fun z => F.pmf z/N.pmf z - G.pmf z/N.pmf z))^2
      + (C+1)^2 * exp (-t*u) * inverseMoment G N t := by
  unfold shellChiSq inverseMoment nullNorm
  rw [Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (N.nonneg z) (sq_nonneg _)),
    mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro z _
  have h := threshold_point (div_nonneg (F.nonneg z) (hN z).le) (div_pos (hG z) (hN z))
    (hc z) ht hu
  exact (mul_le_mul_of_nonneg_left h (N.nonneg z)).trans_eq (by ring)


run_cmd do
  for result in #[``reference_inverseMoment, ``shellChiSq_threshold] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
