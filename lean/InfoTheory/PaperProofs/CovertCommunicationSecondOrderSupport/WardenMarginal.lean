import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MarginalKL
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageTV
import InfoTheory.Bridge.RateDistortion
import InfoTheory.Bridge.Coding

/-! Exact marginal law and covertness bound for finite binary warden codebooks. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {A Z : Type*} [Fintype A] [Fintype Z]

/-- The memoryless warden law, mixing codewords according to the key-message law. -/
def codebookWardenLaw {n : ℕ} (W : DMC Bool Z) (π : ProbDist A)
    (enc : A → Fin n → Bool) : ProbDist (Fin n → Z) :=
  mixtureDist π (fun a => dmcRow (W.power n) (enc a))

/-- With uniform independent key and message, the finite output law agrees
with the coding model used in the average-error theorem. -/
theorem codebookWardenLaw_uniform_eq_keyed {n m K : ℕ} (hm : 0 < m) (hK : 0 < K)
    (W : DMC Bool Z) (enc : Fin K → Fin m → Fin n → Bool) :
    letI : Nonempty (Fin K × Fin m) := ⟨⟨⟨0, hK⟩, ⟨0, hm⟩⟩⟩
    (codebookWardenLaw W (ProbDist.uniform : ProbDist (Fin K × Fin m))
      (fun a => enc a.1 a.2)).pmf = keyedWardenLaw W enc := by
  funext z
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hK' : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simp only [codebookWardenLaw, mixtureDist, ProbDist.uniform, dmcRow, keyedWardenLaw,
    keylessWardenLaw, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_div]
  field_simp [hm'.ne', hK'.ne']

/-- The mean number of active positions over the key-message law. -/
def averageActiveWeight {n : ℕ} (π : ProbDist A) (enc : A → Fin n → Bool) : ℝ :=
  ∑ a, π.pmf a * ∑ i, if enc a i then 1 else 0

private theorem product_coordinate {n : ℕ} (W : DMC Bool Z) (x : Fin n → Bool)
    (i : Fin n) (f : Z → ℝ) :
    ∑ y, (W.power n).trans x y * f (y i) = ∑ z, W.trans (x i) z * f z := by
  classical
  let F : Fin n → Z → ℝ := fun j z => if j = i then W.trans (x j) z * f z else W.trans (x j) z
  have he y : (W.power n).trans x y * f (y i) = ∏ j, F j (y j) := by
    change (∏ j, W.trans (x j) (y j)) * f (y i) = _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => W.trans (x j) (y j)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => F j (y j)) (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, F j (y j) =
        ∏ j ∈ Finset.univ.erase i, W.trans (x j) (y j) :=
      Finset.prod_congr rfl fun j hj => by simp [F, (Finset.mem_erase.mp hj).1]
    rw [hrest]
    simp [F, mul_right_comm]
  simp_rw [he]
  rw [← Fintype.prod_sum F,
    ← Finset.mul_prod_erase Finset.univ (fun j => ∑ z, F j z) (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i, (∑ z, F j z) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    simp [F, (Finset.mem_erase.mp hj).1, W.sum_one]
  rw [hrest, mul_one]
  simp [F]

private theorem sum_codebookWarden_coord {n : ℕ} (W : DMC Bool Z) (π : ProbDist A)
    (enc : A → Fin n → Bool) (i : Fin n) (f : Z → ℝ) :
    ∑ x, (codebookWardenLaw W π enc).pmf x * f (x i) =
      ∑ a, π.pmf a * ∑ z, W.trans (enc a i) z * f z := by
  simp only [codebookWardenLaw, mixtureDist, dmcRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, product_coordinate]

/-- The code-induced coordinate-average warden marginal is exactly the
innocent row plus the expected active fraction times the row difference. -/
theorem codebookWarden_marginal {n : ℕ} (hn : 0 < n) (W : DMC Bool Z) (π : ProbDist A)
    (enc : A → Fin n → Bool) (z : Z) :
    (coordinateAverage hn (codebookWardenLaw W π enc)).pmf z =
      W.trans false z + averageActiveWeight π enc / n * (W.trans true z - W.trans false z) := by
  classical
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let R := codebookWardenLaw W π enc
  let f (y : Z) : ℝ := if y = z then 1 else 0
  have h := coordinateAverage_expectation hn R f
  have hf : (∑ y, (coordinateAverage hn R).pmf y * f y) = (coordinateAverage hn R).pmf z := by
    simp [f, mul_ite]
  rw [hf] at h
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simp_rw [show R = codebookWardenLaw W π enc from rfl, sum_codebookWarden_coord, f,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [Finset.sum_comm] at h
  have he (a : A) (i : Fin n) : W.trans (enc a i) z =
      W.trans false z + (if enc a i then 1 else 0) * (W.trans true z - W.trans false z) := by
    cases enc a i <;> simp
  have hsum (a : A) : (∑ i, W.trans (enc a i) z) =
      n * W.trans false z + (∑ i, if enc a i then (1 : ℝ) else 0) *
        (W.trans true z - W.trans false z) := by
    simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp [nsmul_eq_mul]
  simp_rw [← Finset.mul_sum, hsum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    π.sum_one, one_mul] at h
  simp_rw [← mul_assoc] at h
  rw [← Finset.sum_mul] at h
  unfold averageActiveWeight
  field_simp [hn'.ne']
  linarith only [h]

/-- Exact finite square-root weight bound for a binary codebook under KL
covertness. It holds without a reliability hypothesis or a key-size restriction. -/
theorem averageActiveWeight_sq_le_kl {n : ℕ} (hn : 0 < n) (W : DMC Bool Z) (π : ProbDist A)
    (enc : A → Fin n → Bool) (hN : ∀ z, 0 < W.trans false z) :
    2 * averageActiveWeight π enc ^ 2 * tvDistance (dmcRow W true) (dmcRow W false) ^ 2 ≤
      (n : ℝ) * klNats (codebookWardenLaw W π enc) (iidDist (dmcRow W false) n) := by
  let R := codebookWardenLaw W π enc
  let Q₀ := dmcRow W false
  let Q₁ := dmcRow W true
  let Qbar := coordinateAverage hn R
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw : 0 ≤ averageActiveWeight π enc :=
    Finset.sum_nonneg fun a _ => mul_nonneg (π.nonneg a)
      (Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num)
  have hep : tvDistance Qbar Q₀ = averageActiveWeight π enc / n * tvDistance Q₁ Q₀ := by
    unfold tvDistance
    have he (z : Z) : Qbar.pmf z - Q₀.pmf z =
        averageActiveWeight π enc / n * (Q₁.pmf z - Q₀.pmf z) := by
      have h := codebookWarden_marginal hn W π enc z
      change Qbar.pmf z = Q₀.pmf z + _ * (Q₁.pmf z - Q₀.pmf z) at h
      rw [h, add_sub_cancel_left]
    simp_rw [he, abs_mul, abs_of_nonneg (div_nonneg hw hn'.le), ← Finset.mul_sum]
    ring
  have h1 := Bridge.pinsker_inequality Qbar Q₀ (fun z h => ((hN z).ne' h).elim)
  rw [hep] at h1
  have h2 := marginalShiftKL_lower_bound hn R Q₀ hN
  have h3 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ))).trans
    (show (n : ℝ)^2 * klNats Qbar Q₀ ≤ (n : ℝ) * klNats R (iidDist Q₀ n) by
      rw [pow_two, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 hn'.le)
  field_simp [hn'.ne'] at h3
  nlinarith

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
