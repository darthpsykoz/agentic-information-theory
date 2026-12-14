import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.Divergence

/-! The finite noisy-parity observation law and its exact message pushforwards. -/

open Finset Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-- A feature sign vector and a label sign, encoded by booleans. -/
abbrev Example (n : ℕ) := (Fin n → Bool) × Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

def walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, sign (x i)

def labeledWalsh {n : ℕ} (S : Finset (Fin n)) (z : Example n) : ℝ :=
  sign z.2 * walsh S z.1

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> norm_num [sign]

theorem walsh_sq {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : walsh S x ^ 2 = 1 := by
  rw [walsh, ← Finset.prod_pow]
  simp [sign_sq]

theorem labeledWalsh_sq {n : ℕ} (S : Finset (Fin n)) (z : Example n) :
    labeledWalsh S z ^ 2 = 1 := by
  rw [labeledWalsh, mul_pow, sign_sq, walsh_sq, mul_one]

theorem labeledWalsh_bounds {n : ℕ} (S : Finset (Fin n)) (z : Example n) :
    labeledWalsh S z ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [labeledWalsh_sq]; norm_num :
    labeledWalsh S z ^ 2 = (1 : ℝ)^2)
  rcases h with h | h <;> rw [h] <;> norm_num

def nullMass (n : ℕ) (_z : Example n) : ℝ := 1 / (2 : ℝ)^(n+1)

/-- The generative mass: X is uniform, and the label agrees with the parity
of X with probability 1-eta, or flips with probability eta. -/
def lpnMass {n : ℕ} (S : Finset (Fin n)) (η : ℝ) (z : Example n) : ℝ :=
  (1 / (2 : ℝ)^n) * (if sign z.2 = walsh S z.1 then 1-η else η)

theorem nullMass_nonneg (n : ℕ) (z : Example n) : 0 ≤ nullMass n z := by
  unfold nullMass
  positivity

theorem nullMass_total (n : ℕ) : ∑ z, nullMass n z = 1 := by
  simp only [nullMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show Fintype.card (Example n) = 2^(n+1) by simp [Example, pow_succ]]
  push_cast
  field_simp

theorem lpnMass_nonneg {n : ℕ} (S : Finset (Fin n)) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (z : Example n) : 0 ≤ lpnMass S η z := by
  unfold lpnMass
  apply mul_nonneg (by positivity)
  split
  · linarith [hη.2]
  · exact hη.1

/-- The single-example likelihood identity, in product form to preserve the zero-noise endpoint. -/
theorem lpnMass_eq_density {n : ℕ} (S : Finset (Fin n)) (η : ℝ) (z : Example n) :
    lpnMass S η z = nullMass n z * (1 + (1-2*η)*labeledWalsh S z) := by
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp
    ((walsh_sq S z.1).trans (sign_sq z.2).symm)
  rcases hs with h | h
  · rw [lpnMass, if_pos h.symm, labeledWalsh, h, ← pow_two, sign_sq, nullMass, pow_succ]
    field_simp
    <;> ring
  · have hne : sign z.2 ≠ walsh S z.1 := by
      rw [h]
      cases hb : z.2 <;> norm_num [hb, sign]
    have hneg : sign z.2 * walsh S z.1 = -1 := by rw [h, mul_neg, ← pow_two, sign_sq]
    rw [lpnMass, if_neg hne, labeledWalsh, hneg, nullMass, pow_succ]
    field_simp
    <;> ring

theorem labeledWalsh_centered {n : ℕ} (S : Finset (Fin n)) :
    ∑ z, nullMass n z * labeledWalsh S z = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [nullMass, labeledWalsh, Fintype.sum_bool, sign, Bool.false_eq_true, ↓reduceIte]
  simp

theorem lpnMass_total {n : ℕ} (S : Finset (Fin n)) (η : ℝ) :
    ∑ z, lpnMass S η z = 1 := by
  simp_rw [lpnMass_eq_density, mul_add, mul_one, show ∀ z : Example n,
    nullMass n z * ((1-2*η)*labeledWalsh S z) =
      (1-2*η)*(nullMass n z*labeledWalsh S z) by intro z; ring]
  rw [sum_add_distrib, ← mul_sum, nullMass_total, labeledWalsh_centered, mul_zero, add_zero]

section Messages

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- The law of a finite deterministic message. -/
def messageMass (q : α → ℝ) (M : α → β) (a : β) : ℝ :=
  ∑ x ∈ univ.filter (fun x => M x = a), q x

/-- A weighted sum on a message fiber. -/
def messageMoment (q f : α → ℝ) (M : α → β) (a : β) : ℝ :=
  messageMass (fun x => q x * f x) M a

/-- The conditional mean, with the harmless value zero on null fibers. -/
def messageMean (q f : α → ℝ) (M : α → β) (a : β) : ℝ :=
  messageMoment q f M a / messageMass q M a

theorem messageMass_total (q : α → ℝ) (M : α → β) :
    ∑ a, messageMass q M a = ∑ x, q x := by
  exact sum_fiberwise_of_maps_to (g := M) (fun _ _ => mem_univ _) q

theorem messageMass_nonneg {q : α → ℝ} (hq : ∀ x, 0 ≤ q x) (M : α → β) (a : β) :
    0 ≤ messageMass q M a :=
  sum_nonneg fun x _ => hq x

theorem messageMoment_bounds {q f : α → ℝ} (hq : ∀ x, 0 ≤ q x)
    (M : α → β) (a : β) {l u : ℝ} (h : ∀ x, f x ∈ Set.Icc l u) :
    l * messageMass q M a ≤ messageMoment q f M a ∧
      messageMoment q f M a ≤ u * messageMass q M a := by
  unfold messageMoment messageMass
  rw [mul_sum, mul_sum]
  exact ⟨sum_le_sum fun x _ => by nlinarith only [mul_le_mul_of_nonneg_left (h x).1 (hq x)],
    sum_le_sum fun x _ => by nlinarith only [mul_le_mul_of_nonneg_left (h x).2 (hq x)]⟩

theorem messageMean_bounds {q f : α → ℝ} (hq : ∀ x, 0 ≤ q x)
    (M : α → β) (a : β) {l u : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u)
    (h : ∀ x, f x ∈ Set.Icc l u) : messageMean q f M a ∈ Set.Icc l u := by
  obtain ⟨hlo, hhi⟩ := messageMoment_bounds hq M a h
  rcases (messageMass_nonneg hq M a).eq_or_lt with h0 | hpos
  · unfold messageMean
    rw [← h0, div_zero]
    exact ⟨hl, hu⟩
  · exact ⟨(le_div_iff₀ hpos).2 hlo, (div_le_iff₀ hpos).2 hhi⟩

theorem messageMass_mul_mean {q f : α → ℝ} (hq : ∀ x, 0 ≤ q x)
    (M : α → β) (a : β) {l u : ℝ} (h : ∀ x, f x ∈ Set.Icc l u) :
    messageMass q M a * messageMean q f M a = messageMoment q f M a := by
  by_cases h0 : messageMass q M a = 0
  · have hh := messageMoment_bounds hq M a h
    rw [h0, mul_zero, mul_zero] at hh
    rw [h0, zero_mul]
    exact le_antisymm hh.1 hh.2
  · unfold messageMean
    field_simp [h0]

theorem messageMean_total {q f : α → ℝ} (hq : ∀ x, 0 ≤ q x)
    (M : α → β) {l u : ℝ} (h : ∀ x, f x ∈ Set.Icc l u) :
    ∑ a, messageMass q M a * messageMean q f M a = ∑ x, q x * f x := by
  simp_rw [messageMass_mul_mean hq M _ h, messageMoment, messageMass_total]

/-- The pushed-forward likelihood ratio. The multiplicative identity also
specifies that zero null masses have zero signal mass. -/
theorem lpnMessage_eq_density {n : ℕ} (S : Finset (Fin n)) (η : ℝ)
    (M : Example n → β) (a : β) :
    messageMass (lpnMass S η) M a =
      messageMass (nullMass n) M a *
        (1 + (1-2*η)*messageMean (nullMass n) (labeledWalsh S) M a) := by
  rw [mul_add, mul_one, ← mul_assoc, mul_comm (messageMass _ _ _) (1-2*η), mul_assoc,
    messageMass_mul_mean (nullMass_nonneg n) M a (labeledWalsh_bounds S)]
  unfold messageMoment messageMass
  simp_rw [lpnMass_eq_density, mul_add, mul_one]
  rw [sum_add_distrib, mul_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro x hx
  ring

/-- Each conditional bias is bounded by one, including null fibers. -/
theorem lpnMessage_bias_bounds {n : ℕ} (S : Finset (Fin n)) (M : Example n → β) (a : β) :
    messageMean (nullMass n) (labeledWalsh S) M a ∈ Set.Icc (-1 : ℝ) 1 :=
  messageMean_bounds (nullMass_nonneg n) M a (by norm_num) (by norm_num) (labeledWalsh_bounds S)

theorem lpnMessage_bias_centered {n : ℕ} (S : Finset (Fin n)) (M : Example n → β) :
    ∑ a, messageMass (nullMass n) M a * messageMean (nullMass n) (labeledWalsh S) M a = 0 :=
  (messageMean_total (nullMass_nonneg n) M (labeledWalsh_bounds S)).trans (labeledWalsh_centered S)

/-- Finite KL on supported pairs. Its two uses below establish the
appropriate support inclusion via the message likelihood ratio. -/
def finiteDivergence (P Q : β → ℝ) : ℝ := ∑ a, P a * log (P a / Q a)

/-- Average quadratic conditional bias for one secret and one message. -/
def messageEnergy (q f : α → ℝ) (M : α → β) : ℝ :=
  ∑ a, messageMass q M a * messageMean q f M a ^ 2

/-- The exact one-message forward-KL bound, including eta=0. -/
theorem lpnMessage_forward_bound {n : ℕ} (S : Finset (Fin n)) {η : ℝ}
    (hη : η ∈ Set.Ico (0 : ℝ) (1/2)) (M : Example n → β) :
    finiteDivergence (messageMass (lpnMass S η) M) (messageMass (nullMass n) M) ≤
      (1-2*η)^2 * messageEnergy (nullMass n) (labeledWalsh S) M := by
  let q := messageMass (nullMass n) M
  let u := messageMean (nullMass n) (labeledWalsh S) M
  let ρ := 1-2*η
  have hρ : 0 ≤ ρ := by dsimp [ρ]; linarith [hη.2]
  have hρ₁ : ρ ≤ 1 := by dsimp [ρ]; linarith [hη.1]
  have hsub (a : β) :
      messageMass (lpnMass S η) M a * log (messageMass (lpnMass S η) M a / q a) =
        q a * ((1+ρ*u a)*log (1+ρ*u a)) := by
    rw [lpnMessage_eq_density]
    change q a * (1+ρ*u a) * log (q a * (1+ρ*u a) / q a) = _
    by_cases h0 : q a = 0
    · simp [h0]
    · have he : q a * (1+ρ*u a) / q a = 1+ρ*u a := by field_simp
      rw [he, mul_assoc]
  have hcenter : (∑ a, q a * (ρ*u a)) = 0 := by
    simp_rw [mul_left_comm (q _) ρ]
    rw [← mul_sum, lpnMessage_bias_centered, mul_zero]
  unfold finiteDivergence messageEnergy
  simp_rw [show ∀ a, messageMass (lpnMass S η) M a *
    log (messageMass (lpnMass S η) M a / messageMass (nullMass n) M a) =
    q a * ((1+ρ*u a)*log (1+ρ*u a)) from hsub]
  change (∑ a, q a * ((1+ρ*u a)*log (1+ρ*u a))) ≤ ρ^2 * ∑ a, q a * u a^2
  calc
    _ = ∑ a, q a * ((1+ρ*u a)*log (1+ρ*u a) - ρ*u a) := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, hcenter, sub_zero]
    _ ≤ ∑ a, q a * (ρ*u a)^2 := by
      apply sum_le_sum
      intro a ha
      apply mul_le_mul_of_nonneg_left _ (messageMass_nonneg (nullMass_nonneg n) M a)
      apply forwardQuadratic
      have h := mul_le_mul_of_nonneg_left (lpnMessage_bias_bounds S M a).1 hρ
      linarith
    _ = _ := by simp_rw [mul_pow, mul_left_comm (q _) (ρ^2), ← mul_sum]

/-- The exact one-message reverse-KL bound with the logarithmic noise penalty. -/
theorem lpnMessage_reverse_bound {n : ℕ} (S : Finset (Fin n)) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) (1/2)) (M : Example n → β) :
    finiteDivergence (messageMass (nullMass n) M) (messageMass (lpnMass S η) M) ≤
      reversePenalty (1-2*η) * messageEnergy (nullMass n) (labeledWalsh S) M := by
  let q := messageMass (nullMass n) M
  let u := messageMean (nullMass n) (labeledWalsh S) M
  let ρ := 1-2*η
  have hρ : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ρ]; linarith [hη.2],
    by dsimp [ρ]; linarith [hη.1]⟩
  have hsub (a : β) :
      q a * log (q a / messageMass (lpnMass S η) M a) = q a * (-log (1+ρ*u a)) := by
    rw [lpnMessage_eq_density]
    change q a * log (q a / (q a * (1+ρ*u a))) = _
    by_cases h0 : q a = 0
    · simp [h0]
    · have hp : 0 < 1+ρ*u a := by
        have h := mul_le_mul_of_nonneg_left (lpnMessage_bias_bounds S M a).1 hρ.1.le
        linarith [hρ.2]
      have he : q a / (q a * (1+ρ*u a)) = (1+ρ*u a)⁻¹ := by field_simp
      rw [he, log_inv]
  have hcenter : (∑ a, q a * (ρ*u a)) = 0 := by
    simp_rw [mul_left_comm (q _) ρ]
    rw [← mul_sum, lpnMessage_bias_centered, mul_zero]
  unfold finiteDivergence messageEnergy
  simp_rw [show ∀ a, messageMass (nullMass n) M a *
    log (messageMass (nullMass n) M a / messageMass (lpnMass S η) M a) =
      q a * (-log (1+ρ*u a)) from hsub]
  change (∑ a, q a * (-log (1+ρ*u a))) ≤ reversePenalty ρ * ∑ a, q a * u a^2
  calc
    _ = ∑ a, q a * (-log (1+ρ*u a)+ρ*u a) := by
      simp_rw [mul_add]
      rw [sum_add_distrib, hcenter, add_zero]
    _ ≤ ∑ a, q a * (reversePenalty ρ*u a^2) := by
      apply sum_le_sum
      intro a ha
      exact mul_le_mul_of_nonneg_left (reverseQuadratic_correlation hρ (lpnMessage_bias_bounds S M a).1)
        (messageMass_nonneg (nullMass_nonneg n) M a)
    _ = _ := by simp_rw [mul_left_comm (q _) (reversePenalty ρ), ← mul_sum]

end Messages

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
