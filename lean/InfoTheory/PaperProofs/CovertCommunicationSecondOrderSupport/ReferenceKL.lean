import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The KL estimate in the Gaussian reference-laws lemma. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Y Z I : Type*} [Fintype Y] [Fintype Z] [Fintype I]

/-- KL divergence in the manuscript's natural-log units. -/
noncomputable def klNats (P P₀ : ProbDist Y) : ℝ :=
  Real.log 2 * InfoTheory.klDivergence P P₀

theorem klNats_eq_sum (P P₀ : ProbDist Y) :
    klNats P P₀ = ∑ y, if P.pmf y ≤ 0 then 0 else P.pmf y * Real.log (P.pmf y / P₀.pmf y) := by
  unfold klNats InfoTheory.klDivergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs
  · simp
  · unfold InfoTheory.log2
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private theorem klNats_fullSupport (P Q : ProbDist Z) (hP : ∀ z, 0 < P.pmf z) :
    klNats P Q = ∑ z, P.pmf z * Real.log (P.pmf z / Q.pmf z) := by
  rw [klNats_eq_sum]
  exact Finset.sum_congr rfl fun z _ => ite_eq_right (hP z).not_ge

private theorem klNats_iid (P Q : ProbDist Z)
    (hP : ∀ z, 0 < P.pmf z) (hQ : ∀ z, 0 < Q.pmf z) (n : ℕ) :
    klNats (iidDist P n) (iidDist Q n) = n * klNats P Q := by
  have hp (x : Fin n → Z) : 0 < (iidDist P n).pmf x := by
    change 0 < ∏ i, P.pmf (x i)
    exact Finset.prod_pos fun i _ => hP (x i)
  rw [klNats_fullSupport _ _ hp, klNats_fullSupport _ _ hP]
  have he (x : Fin n → Z) : Real.log ((iidDist P n).pmf x / (iidDist Q n).pmf x) =
      ∑ i, Real.log (P.pmf (x i) / Q.pmf (x i)) := by
    change Real.log ((∏ i, P.pmf (x i)) / ∏ i, Q.pmf (x i)) = _
    rw [← Finset.prod_div_distrib, Real.log_prod]
    exact fun i _ => div_ne_zero (hP (x i)).ne' (hQ (x i)).ne'
  simp_rw [he, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _ : Fin n, ∑ z, P.pmf z * Real.log (P.pmf z / Q.pmf z) :=
      Finset.sum_congr rfl fun i _ => iidDist_sum_coord P (fun z => Real.log (P.pmf z / Q.pmf z)) i
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]

/-- The cubic remainder of the single-letter log tilt in its Taylor range. -/
theorem log_quadratic_remainder {t : ℝ} (ht : |t| ≤ 1/2) :
    |Real.log (1+t) - t + t^2/2| ≤ 2 * |t|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -t)
    (by rw [abs_neg]; linarith) 2
  have hsum : (∑ i ∈ Finset.range 2, (-t) ^ (i + 1) / ((i : ℝ) + 1)) = -t + t^2/2 := by
    norm_num [Finset.sum_range_succ]
  rw [hsum, abs_neg, sub_neg_eq_add] at h
  have hh : |t| ^ 3 / (1 - |t|) ≤ 2 * |t|^3 := by
    apply (div_le_iff₀ (by linarith)).2
    have hnon := mul_nonneg (show 0 ≤ |t|^3 from by positivity) (show 0 ≤ 1-2*|t| by linarith)
    nlinarith only [hnon]
  calc
    _ = |-t + t^2/2 + Real.log (1+t)| := by congr 1; ring
    _ ≤ _ := h.trans hh

/-- The cubic remainder for the same log tilt under the tilted law. -/
theorem tilted_log_quadratic {t : ℝ} (ht : |t| ≤ 1/2) :
    |(1+t) * Real.log (1+t) - t - t^2/2| ≤ 4 * |t|^3 := by
  have h1 : 0 ≤ 1+t := by linarith [(abs_le.mp ht).1]
  have h2 : 1+t ≤ 3/2 := by linarith [(abs_le.mp ht).2]
  calc
    _ = |(1+t) * (Real.log (1+t) - t + t^2/2) + (-(t^3/2))| := by congr 1; ring
    _ ≤ |(1+t) * (Real.log (1+t) - t + t^2/2)| + |-(t^3/2)| := abs_add_le _ _
    _ = (1+t) * |Real.log (1+t) - t + t^2/2| + |t|^3/2 := by
      rw [abs_mul, abs_of_nonneg h1, abs_neg, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    _ ≤ (3/2) * (2 * |t|^3) + |t|^3/2 := by
      gcongr
      exact log_quadratic_remainder ht
    _ ≤ _ := by nlinarith only [show 0 ≤ |t|^3 by positivity]

/-- The single-letter density tilt in the sparse product law. -/
noncomputable def referenceScore (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (n : ℕ) (m : I → ℕ) (z : Z) : ℝ :=
  (∑ i, (m i : ℝ) * ((Q i).pmf z / Q₀.pmf z - 1)) / n

/-- The sparse single-letter density tilt has zero mean under the innocent law. -/
theorem referenceScore_centered (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) (n : ℕ) (m : I → ℕ) :
    ∑ z, Q₀.pmf z * referenceScore Q₀ Q n m z = 0 := by
  unfold referenceScore
  have he (z : Z) :
      Q₀.pmf z * ((∑ i, (m i : ℝ) * ((Q i).pmf z / Q₀.pmf z - 1)) / n) =
        (∑ i, (m i : ℝ) * ((Q i).pmf z - Q₀.pmf z)) / n := by
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp [(hQ₀ z).ne']
  simp_rw [he, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, (Q _).sum_one, Q₀.sum_one]
  simp

/-- The marginal of the sparse product law when its tilt lies in the local
Taylor range. The hypothesis is established uniformly below for sparse counts. -/
noncomputable def referenceMarginal (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) (n : ℕ) (m : I → ℕ)
    (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2) : ProbDist Z where
  pmf z := Q₀.pmf z * (1 + referenceScore Q₀ Q n m z)
  nonneg z := mul_nonneg (Q₀.nonneg z) (by linarith [(abs_le.mp (hs z)).1])
  sum_one := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, referenceScore_centered Q₀ Q hQ₀, Q₀.sum_one, add_zero]

private theorem referenceMarginal_pos (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) (n : ℕ) (m : I → ℕ)
    (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2) (z : Z) :
    0 < (referenceMarginal Q₀ Q hQ₀ n m hs).pmf z :=
  mul_pos (hQ₀ z) (by linarith [(abs_le.mp (hs z)).1])

/-- Finite-blocklength KL expansion with a cubic remainder for the actual
sparse product and innocent product laws. -/
theorem referenceKL_finite (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) (n : ℕ) (m : I → ℕ)
    (hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2) :
    let G := iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n
    |klNats G (iidDist Q₀ n) -
      (n : ℝ)/2 * ∑ z, Q₀.pmf z * referenceScore Q₀ Q n m z ^ 2| ≤
        4*(n : ℝ) * ∑ z, Q₀.pmf z * |referenceScore Q₀ Q n m z| ^ 3 := by
  dsimp only
  let P := referenceMarginal Q₀ Q hQ₀ n m hs
  let s := referenceScore Q₀ Q n m
  have hP := referenceMarginal_pos Q₀ Q hQ₀ n m hs
  rw [klNats_iid P Q₀ hP hQ₀, klNats_fullSupport P Q₀ hP]
  have he (z : Z) :
      P.pmf z * Real.log (P.pmf z / Q₀.pmf z) =
          Q₀.pmf z * ((1+s z) * Real.log (1+s z)) := by
    change Q₀.pmf z * (1+s z) * Real.log (Q₀.pmf z * (1+s z) / Q₀.pmf z) = _
    rw [mul_div_cancel_left₀ _ (hQ₀ z).ne', mul_assoc]
  simp_rw [he]
  have hc : ∑ z, Q₀.pmf z * s z = 0 := referenceScore_centered Q₀ Q hQ₀ n m
  have hr :
      (n : ℝ) * (∑ z, Q₀.pmf z * ((1+s z) * Real.log (1+s z))) -
          (n : ℝ)/2 * ∑ z, Q₀.pmf z * s z ^ 2 =
        (n : ℝ) * ∑ z, Q₀.pmf z * ((1+s z)*Real.log (1+s z) - s z - s z^2/2) := by
    have he' (z : Z) : Q₀.pmf z * ((1+s z)*Real.log (1+s z) - s z - s z^2/2) =
        Q₀.pmf z * ((1+s z)*Real.log (1+s z)) - Q₀.pmf z * s z - (Q₀.pmf z * s z^2)/2 := by ring
    simp_rw [he', Finset.sum_sub_distrib, ← Finset.sum_div, hc, sub_zero]
    ring
  rw [hr, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    _ ≤ (n : ℝ) * ∑ z, |Q₀.pmf z * ((1+s z)*Real.log (1+s z) - s z - s z^2/2)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg n)
    _ ≤ (n : ℝ) * ∑ z, Q₀.pmf z * (4 * |s z|^3) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      exact Finset.sum_le_sum fun z _ => by
        rw [abs_mul, abs_of_nonneg (Q₀.nonneg z)]
        exact mul_le_mul_of_nonneg_left (tilted_log_quadratic (hs z)) (Q₀.nonneg z)
    _ = _ := by simp_rw [mul_left_comm (Q₀.pmf _) 4, ← Finset.mul_sum]; ring


/-- The paper's radius rₙ, computed using the weighted L² norm of Um / √n. -/
noncomputable def referenceRadius (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (n : ℕ) (m : I → ℕ) : ℝ :=
  Real.sqrt (∑ z, Q₀.pmf z *
    ((∑ i, (m i : ℝ) * ((Q i).pmf z / Q₀.pmf z - 1)) / Real.sqrt n) ^ 2)

/-- The squared reference radius is the blocklength times the single-letter tilt energy. -/
theorem referenceRadius_sq (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    {n : ℕ} (hn : 0 < n) (m : I → ℕ) :
    referenceRadius Q₀ Q n m ^ 2 =
      (n : ℝ) * ∑ z, Q₀.pmf z * referenceScore Q₀ Q n m z ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold referenceRadius
  rw [Real.sq_sqrt (Finset.sum_nonneg fun z _ => mul_nonneg (Q₀.nonneg z) (sq_nonneg _)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  let u : ℝ := ∑ i, (m i : ℝ) * ((Q i).pmf z / Q₀.pmf z - 1)
  change Q₀.pmf z * (u / Real.sqrt n)^2 = (n : ℝ) * (Q₀.pmf z * (u / n)^2)
  rw [div_pow, div_pow, Real.sq_sqrt hn'.le]
  field_simp [hn'.ne']

/-- The exact KL part of the Gaussian reference laws lemma. The O(n⁻¹ᐟ²)
constant is uniform over all active compositions with weight at most C₀√n. -/
theorem referenceKL_uniform (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m : I → ℕ,
      ((∑ i, m i : ℕ) : ℝ) ≤ C₀ * Real.sqrt n →
        ∃ hs : ∀ z, |referenceScore Q₀ Q n m z| ≤ 1/2,
          |klNats (iidDist (referenceMarginal Q₀ Q hQ₀ n m hs) n) (iidDist Q₀ n) -
            referenceRadius Q₀ Q n m ^ 2 / 2| ≤ C / Real.sqrt n := by
  let B : ℝ := 1 + ∑ i, ∑ z, |(Q i).pmf z / Q₀.pmf z - 1|
  let A := C₀ * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := mul_pos hC₀ hB
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 ((2*A)^2))
  refine ⟨4*A^3, by positivity, N, fun n hn m hw => ?_⟩
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by linarith [le_max_left (1 : ℝ) ((2*A)^2)]
  have hroot : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn'
  have hh : 2*A ≤ Real.sqrt (n : ℝ) := by
    have hl : (2*A)^2 ≤ (n : ℝ) := (le_max_right _ _).trans (hN.trans hnR)
    have he := Real.sqrt_le_sqrt hl
    rwa [Real.sqrt_sq (by positivity)] at he
  have hrows (i : I) (z : Z) : |(Q i).pmf z / Q₀.pmf z - 1| ≤ B := by
    have hz := Finset.single_le_sum
      (fun a (_ : a ∈ (Finset.univ : Finset Z)) => abs_nonneg ((Q i).pmf a / Q₀.pmf a - 1))
      (Finset.mem_univ z)
    have hi : (∑ a : Z, |(Q i).pmf a / Q₀.pmf a - 1|) ≤
        ∑ j : I, ∑ a : Z, |(Q j).pmf a / Q₀.pmf a - 1| := Finset.single_le_sum
      (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
        Finset.sum_nonneg fun a _ => abs_nonneg ((Q j).pmf a / Q₀.pmf a - 1))
      (Finset.mem_univ i)
    dsimp [B]
    linarith only [hz, hi]
  have hscore (z : Z) : |referenceScore Q₀ Q n m z| ≤ A / Real.sqrt n := by
    have hweighted : (∑ i, (m i : ℝ)) ≤ C₀ * Real.sqrt n := by
      exact_mod_cast hw
    have hsum : |∑ i, (m i : ℝ) * ((Q i).pmf z / Q₀.pmf z - 1)| ≤ A * Real.sqrt n := by
      calc
        _ ≤ ∑ i, |(m i : ℝ) * ((Q i).pmf z / Q₀.pmf z - 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, (m i : ℝ) * B := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hrows i z) (Nat.cast_nonneg _)
        _ ≤ (C₀ * Real.sqrt n) * B := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right hweighted hB.le
        _ = _ := by dsimp [A]; ring
    unfold referenceScore
    rw [abs_div, abs_of_nonneg hn'.le]
    calc
      _ ≤ (A * Real.sqrt n) / n := div_le_div_of_nonneg_right hsum hn'.le
      _ = _ := by
        field_simp [hn'.ne', hroot.ne']
        exact Real.sq_sqrt hn'.le
  have hs (z : Z) : |referenceScore Q₀ Q n m z| ≤ 1/2 :=
    (hscore z).trans ((div_le_iff₀ hroot).2 (by linarith))
  refine ⟨hs, ?_⟩
  have hcast : 0 < n := by exact_mod_cast hn'
  rw [referenceRadius_sq Q₀ Q hcast]
  have h := referenceKL_finite Q₀ Q hQ₀ n m hs
  rw [show (n : ℝ) * (∑ z, Q₀.pmf z * referenceScore Q₀ Q n m z ^ 2) / 2 =
    (n : ℝ)/2 * ∑ z, Q₀.pmf z * referenceScore Q₀ Q n m z ^ 2 by ring]
  refine h.trans ?_
  calc
    _ ≤ 4 * (n : ℝ) * ∑ z, Q₀.pmf z * (A / Real.sqrt n)^3 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hscore z) 3) (Q₀.nonneg z)
    _ = 4*A^3/Real.sqrt n := by
      rw [← Finset.sum_mul, Q₀.sum_one, one_mul, div_pow]
      have he := Real.sq_sqrt hn'.le
      field_simp [hroot.ne']
      exact he.symm

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
