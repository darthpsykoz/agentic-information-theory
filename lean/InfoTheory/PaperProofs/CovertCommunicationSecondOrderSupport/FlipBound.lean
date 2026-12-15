import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WordScores

/-! Control the total change in test power when activating one innocent
coordinate. This finite estimate needs no symmetry or monotonicity of the test. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z] {n : ℕ}

private theorem wordMass_coord (W : DMC Bool Z) (S : Finset (Fin n)) (i : Fin n) (f : Z → ℝ) :
    (∑ z, wordMass W S z * f (z i)) = ∑ a, W.trans (decide (i ∈ S)) a * f a := by
  let F (j : Fin n) (a : Z) := W.trans (decide (j ∈ S)) a * if j = i then f a else 1
  have he (z : Fin n → Z) : wordMass W S z * f (z i) = ∏ j, F j (z j) := by
    simp only [F, prod_mul_distrib, Fintype.prod_ite_eq']
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum F, prod_eq_single_of_mem i (mem_univ i)]
  · simp [F]
  · intro j _ hji
    simp [F, hji, W.sum_one]

private noncomputable def flipScore (W : DMC Bool Z) (S : Finset (Fin n)) (z : Fin n → Z) :=
  ∑ i ∈ Sᶜ, (W.trans true (z i) / W.trans false (z i) - 1)

private theorem sum_flip_eq (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (S : Finset (Fin n)) (T : (Fin n → Z) → ℝ) :
    (∑ i ∈ Sᶜ, ((∑ z, wordMass W (insert i S) z * T z) - (∑ z, wordMass W S z * T z))) =
      ∑ z, wordMass W S z * flipScore W S z * T z := by
  have he (i : Fin n) (hi : i ∉ S) (z : Fin n → Z) :
      wordMass W (insert i S) z = wordMass W S z * (W.trans true (z i) / W.trans false (z i)) := by
    let r (j : Fin n) := W.trans true (z j) / W.trans false (z j)
    change (∏ j, W.trans (decide (j ∈ insert i S)) (z j)) =
      (∏ j, W.trans (decide (j ∈ S)) (z j)) * r i
    rw [← Fintype.prod_ite_eq' i r, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst j
      simp [hi, r]
      field_simp [(h₀ (z i)).ne']
    · simp [hji]
  simp only [← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [flipScore, mul_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [he i (mem_compl.mp hi), mul_sub, mul_one, sub_mul]

/-- Apply the change of measure to the score itself. Only the flipped
coordinate changes its expected score, and its increment is exactly χ². -/
private theorem flipScore_sq (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (S : Finset (Fin n)) :
    (∑ z, wordMass W S z * (flipScore W S z)^2) =
      (Sᶜ.card : ℝ) * chiSqDivergence (dmcRow W true) (dmcRow W false) := by
  let u (a : Z) := W.trans true a / W.trans false a - 1
  have hex (A : Finset (Fin n)) :
      (∑ z, wordMass W A z * flipScore W S z) =
        ∑ j ∈ Sᶜ, ∑ a, W.trans (decide (j ∈ A)) a * u a := by
    simp only [flipScore, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => wordMass_coord W A j u
  simp only [sq, ← mul_assoc]
  rw [← sum_flip_eq W h₀, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun i hi => ?_
  rw [hex, hex, ← sum_sub_distrib, sum_eq_single_of_mem i hi]
  · rw [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    have ha : 0 < (dmcRow W false).pmf a := h₀ a
    rw [ite_eq_right (not_le.mpr ha)]
    simp only [mem_insert_self, decide_true, decide_eq_false (mem_compl.mp hi), dmcRow, u]
    field_simp [(h₀ a).ne']
  · intro j _ hji
    simp [hji]

/-- Total increase in rejection probability over all possible single flips.
The test can be randomized. The estimate also covers a fully active word. -/
theorem sum_flip_le_sqrt (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (S : Finset (Fin n)) (T : (Fin n → Z) → ℝ) (ht₀ : ∀ z, 0 ≤ T z) (ht₁ : ∀ z, T z ≤ 1) :
    (∑ i ∈ Sᶜ, ((∑ z, wordMass W (insert i S) z * T z) - (∑ z, wordMass W S z * T z))) ≤
      √((Sᶜ.card : ℝ) * chiSqDivergence (dmcRow W true) (dmcRow W false)) := by
  have hw (z : Fin n → Z) : 0 ≤ wordMass W S z := (W.power n).nonneg _ _
  have hone : ∑ z, wordMass W S z = 1 := (W.power n).sum_one _
  have h := Real.sum_sqrt_mul_sqrt_le univ hw
    (g := fun z => wordMass W S z * (flipScore W S z)^2)
    (fun z => mul_nonneg (hw z) (sq_nonneg _))
  simp only [Real.sqrt_mul (hw _), ← mul_assoc, Real.mul_self_sqrt (hw _),
    Real.sqrt_sq_eq_abs, hone, Real.sqrt_one, one_mul, flipScore_sq W h₀ S] at h
  rw [sum_flip_eq W h₀]
  refine le_trans (sum_le_sum fun z _ => ?_) h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (ht₀ z)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (ht₁ z))) (hw z)

run_cmd do
  let result := ``sum_flip_le_sqrt
  let axioms ← Lean.collectAxioms result
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
