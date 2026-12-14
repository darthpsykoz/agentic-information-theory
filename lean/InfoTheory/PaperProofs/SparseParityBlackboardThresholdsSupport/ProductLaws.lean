import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FourierEnergy

/-! Product observation laws for simultaneous messages and for batches. -/

open Finset Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

section Products

variable {α β : Type*} [Fintype α] [Fintype β]

private theorem finiteDivergence_product (P Q : α → ℝ) (P' Q' : β → ℝ)
    (hP : ∑ x, P x = 1) (hP' : ∑ y, P' y = 1)
    (hac : ∀ x, Q x = 0 → P x = 0) (hac' : ∀ y, Q' y = 0 → P' y = 0) :
    finiteDivergence (fun z : α × β => P z.1 * P' z.2) (fun z => Q z.1 * Q' z.2) =
      finiteDivergence P Q + finiteDivergence P' Q' := by
  classical
  unfold finiteDivergence
  rw [Fintype.sum_prod_type]
  have hpoint (x : α) (y : β) :
      P x * P' y * log (P x * P' y / (Q x * Q' y)) =
        P' y * (P x * log (P x / Q x)) + P x * (P' y * log (P' y / Q' y)) := by
    by_cases hx : P x = 0
    · simp [hx]
    by_cases hy : P' y = 0
    · simp [hy]
    have hqx : Q x ≠ 0 := fun h => hx (hac x h)
    have hqy : Q' y ≠ 0 := fun h => hy (hac' y h)
    rw [mul_div_mul_comm, log_mul (div_ne_zero hx hqx) (div_ne_zero hy hqy)]
    ring
  simp_rw [hpoint, sum_add_distrib, ← sum_mul, ← mul_sum, hP', one_mul]
  rw [← sum_mul, hP, one_mul]

/-- The KL divergence of independent finite messages is the sum of their
divergences, with the stated support inclusion. -/
theorem finiteDivergence_independent {β : Type*} [Fintype β] :
    ∀ (m : ℕ) (P Q : Fin m → β → ℝ), (∀ j, ∑ y, P j y = 1) →
      (∀ j y, Q j y = 0 → P j y = 0) →
      finiteDivergence (fun y : Fin m → β => ∏ j, P j (y j))
        (fun y => ∏ j, Q j (y j)) = ∑ j, finiteDivergence (P j) (Q j) := by
  classical
  intro m
  induction m with
  | zero => intro P Q hP hac; simp [finiteDivergence]
  | succ m ih =>
    intro P Q hP hac
    let Ps : β × (Fin m → β) → ℝ := fun y => P 0 y.1 * ∏ j, P j.succ (y.2 j)
    let Qs : β × (Fin m → β) → ℝ := fun y => Q 0 y.1 * ∏ j, Q j.succ (y.2 j)
    have hprod : ∑ y : Fin m → β, ∏ j, P j.succ (y j) = 1 := by
      rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
      simp [hP]
    have hprodac (y : Fin m → β) (hy : ∏ j, Q j.succ (y j) = 0) : ∏ j, P j.succ (y j) = 0 := by
      obtain ⟨j, hj, h0⟩ := Finset.prod_eq_zero_iff.mp hy
      exact Finset.prod_eq_zero hj (hac j.succ (y j) h0)
    have hadd := finiteDivergence_product (P 0) (Q 0) (fun y : Fin m → β => ∏ j, P j.succ (y j))
      (fun y => ∏ j, Q j.succ (y j)) (hP 0) hprod (hac 0) hprodac
    have hrelabel : finiteDivergence (fun y : Fin (m+1) → β => ∏ j, P j (y j))
        (fun y => ∏ j, Q j (y j)) = finiteDivergence Ps Qs := by
      unfold finiteDivergence
      rw [← (Fin.consEquiv (fun _ : Fin (m+1) => β)).sum_comp]
      simp [Ps, Qs, Fin.prod_univ_succ]
    rw [hrelabel]
    change finiteDivergence Ps Qs = _ at hadd
    rw [hadd, Fin.sum_univ_succ, ih]
    · exact fun j => hP j.succ
    · exact fun j => hac j.succ

end Products

/-- The exact average forward-KL upper bound for deterministic simultaneous
blackboards, conditional on a fixed public seed. The transcript law is the
product of the actual pushed-forward noisy-parity message laws. -/
theorem simultaneous_forward_sum_le {n k b m : ℕ} {η : ℝ}
    (hη : η ∈ Set.Ico (0 : ℝ) (1/2)) (M : Fin m → Example n → Fin (2^b)) :
    (∑ S ∈ secrets n k,
      finiteDivergence
        (fun y : Fin m → Fin (2^b) => ∏ j, messageMass (lpnMass S η) (M j) (y j))
        (fun y => ∏ j, messageMass (nullMass n) (M j) (y j))) ≤
      (1-2*η)^2 * (m : ℝ) * F n k b := by
  have hD (S : Finset (Fin n)) :
      finiteDivergence
        (fun y : Fin m → Fin (2^b) => ∏ j, messageMass (lpnMass S η) (M j) (y j))
        (fun y => ∏ j, messageMass (nullMass n) (M j) (y j)) =
      ∑ j, finiteDivergence (messageMass (lpnMass S η) (M j)) (messageMass (nullMass n) (M j)) := by
    apply finiteDivergence_independent
    · intro j
      rw [messageMass_total, lpnMass_total]
    · intro j y hy
      rw [lpnMessage_eq_density, hy, zero_mul]
  simp_rw [hD]
  rw [sum_comm]
  calc
    _ ≤ ∑ j : Fin m, (1-2*η)^2 * fourierEnergy k (M j) := by
      refine sum_le_sum fun j _ => ?_
      unfold fourierEnergy
      rw [mul_sum]
      exact sum_le_sum fun S _ => lpnMessage_forward_bound S hη (M j)
    _ ≤ ∑ _j : Fin m, (1-2*η)^2 * F n k b :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (fourierEnergy_le_F n k b (M j)) (sq_nonneg _)
    _ = _ := by simp; ring

/-- The paper’s batch density agrees pointwise with the
likelihood for the actual product of the generative masses. -/
def batchDensity {ι : Type*} [Fintype ι] {n : ℕ} (S : Finset (Fin n))
    (ρ : ℝ) (z : ι → Example n) : ℝ :=
  ∏ i, (1 + ρ * labeledWalsh S (z i))

theorem batchMass_eq_density {ι : Type*} [Fintype ι] {n : ℕ} (S : Finset (Fin n))
    (η : ℝ) (z : ι → Example n) :
    ∏ i, lpnMass S η (z i) = (∏ i, nullMass n (z i)) * batchDensity S (1-2*η) z := by
  simp_rw [lpnMass_eq_density, batchDensity, prod_mul_distrib]

/-- The exact nonempty-subset expansion of the batch likelihood ratio. -/
theorem batchDensity_expand {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (S : Finset (Fin n)) (ρ : ℝ) (z : ι → Example n) :
    batchDensity S ρ z = 1 +
      ∑ T ∈ ((univ : Finset ι).powerset.erase ∅), ρ^T.card * ∏ i ∈ T, labeledWalsh S (z i) := by
  have hempty : (∅ : Finset ι) ∈ (univ : Finset ι).powerset := by simp
  unfold batchDensity
  simp_rw [add_comm (1 : ℝ)]
  rw [Finset.prod_add]
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  have h := sum_erase_add (univ.powerset) (fun T : Finset ι =>
    ρ^T.card * ∏ i ∈ T, labeledWalsh S (z i)) hempty
  simpa [add_comm] using h.symm

/-- The lower endpoint used in the reverse-KL batch argument. -/
theorem batchDensity_ge {ι : Type*} [Fintype ι] {n : ℕ} (S : Finset (Fin n))
    {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) (1/2)) (z : ι → Example n) :
    (2*η)^Fintype.card ι ≤ batchDensity S (1-2*η) z := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  unfold batchDensity
  refine prod_le_prod₀ (fun _ _ => by linarith [hη.1]) fun i _ => ?_
  have hρ : 0 ≤ 1-2*η := by linarith [hη.2]
  have hh := mul_le_mul_of_nonneg_left (labeledWalsh_bounds S (z i)).1 hρ
  linarith

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
