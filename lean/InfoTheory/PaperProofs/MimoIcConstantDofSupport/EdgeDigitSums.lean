import InfoTheory.PaperProofs.MimoIcConstantDofSupport.InterferenceDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.RestrictedProjection

/-! Signed digit sums and the active-coordinate count for edge interference. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module Finset
open scoped Classical
variable {r l p Q : ℕ} (e : Fin r → ℝ) (b : Basis (Fin p) ℚ (gainSpan e l))

/-- A finite family of signed gain-digit terms has an alphabet representation. -/
theorem signedGainDigitSums_of_finite {J : Type*} [Fintype J]
    (σ : J → Fin 3) (g : J → Fin r) (c : J → Fin p → Fin Q) :
    (∑ j, (((σ j).val : ℝ)-1) * e (g j) * basisDigit b (c j)) ∈
      signedGainDigitSums e b (Fintype.card J) Q := by
  let E : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let t (k : Fin (Fintype.card J)) := (σ (E.symm k),g (E.symm k),c (E.symm k))
  apply Finset.mem_image.mpr
  refine ⟨t,Finset.mem_univ _,?_⟩
  simpa [t] using (E.symm.sum_comp (fun j => (((σ j).val : ℝ)-1) * e (g j) * basisDigit b (c j)))

/-- Both quadratures of a complex sum use two signed products per summand. -/
theorem complex_sum_signed_digits {ι : Type*} [Fintype ι] {u : ℕ}
    (B S : ι → Fin u → ℂ)
    (hBr : ∀ i k, (B i k).re ∈ Set.range e)
    (hBi : ∀ i k, (B i k).im ∈ Set.range e)
    (hSr : ∀ i k, (S i k).re ∈ gainDigits b Q)
    (hSi : ∀ i k, (S i k).im ∈ gainDigits b Q) :
    let n₀ := Fintype.card ι * u * 2
    (∑ i, ∑ k, B i k * S i k).re ∈ signedGainDigitSums e b n₀ Q ∧
    (∑ i, ∑ k, B i k * S i k).im ∈ signedGainDigitSums e b n₀ Q := by
  choose gr hgr using hBr
  choose gi hgi using hBi
  have hSr' (i : ι) (k : Fin u) : ∃ c : Fin p → Fin Q, basisDigit b c = (S i k).re := by
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp (hSr i k)
    exact ⟨c,hc⟩
  have hSi' (i : ι) (k : Fin u) : ∃ c : Fin p → Fin Q, basisDigit b c = (S i k).im := by
    obtain ⟨c,_,hc⟩ := Finset.mem_image.mp (hSi i k)
    exact ⟨c,hc⟩
  choose cr hcr using hSr'
  choose ci hci using hSi'
  let J := ι × Fin u × Fin 2
  let gr' (z : J) : Fin r := if z.2.2 = 0 then gr z.1 z.2.1 else gi z.1 z.2.1
  let cr' (z : J) : Fin p → Fin Q := if z.2.2 = 0 then cr z.1 z.2.1 else ci z.1 z.2.1
  let sr (z : J) : Fin 3 := if z.2.2 = 0 then 2 else 0
  let gi' (z : J) : Fin r := if z.2.2 = 0 then gr z.1 z.2.1 else gi z.1 z.2.1
  let ci' (z : J) : Fin p → Fin Q := if z.2.2 = 0 then ci z.1 z.2.1 else cr z.1 z.2.1
  have hreal := signedGainDigitSums_of_finite e b sr gr' cr'
  have himag := signedGainDigitSums_of_finite e b (fun _ : J => (2 : Fin 3)) gi' ci'
  have hc : Fintype.card J = Fintype.card ι * u * 2 := by simp [J, Nat.mul_assoc]
  rw [hc] at hreal himag
  constructor
  · convert hreal using 1
    simp [J, Complex.mul_re, Fintype.sum_prod_type, Fin.sum_univ_two,
      sr,gr',cr', hgr,hgi,hcr,hci, Finset.sum_sub_distrib]
    norm_num
    simp [← sub_eq_add_neg, Finset.sum_sub_distrib]
  · convert himag using 1
    simp [J, Complex.mul_im, Fintype.sum_prod_type, Fin.sum_univ_two,
      gi',ci', hgr,hgi,hcr,hci, add_comm, Finset.sum_add_distrib]
    norm_num

/-- The finite family of vectors obtained by padding the first n entries with zero. -/
def paddedDigitVectors {n m : ℕ} (h : n ≤ m) (A : Finset ℝ) : Finset (Fin m → ℝ) :=
  (Finset.univ : Finset (Fin n → ↥A)).image fun z i =>
    if hi : i.val < n then (z ⟨i.val,hi⟩ : ℝ) else 0

/-- Padding creates no additional choices, including when n is zero. -/
theorem paddedDigitVectors_card {n m : ℕ} (h : n ≤ m) (A : Finset ℝ) :
    (paddedDigitVectors h A).card ≤ A.card^n := by
  exact Finset.card_image_le.trans (by simp)

/-- A padded vector with active coordinates in A belongs to the enumerated family. -/
theorem mem_paddedDigitVectors {n m : ℕ} (h : n ≤ m) (A : Finset ℝ) (x : Fin m → ℝ)
    (ha : ∀ i : Fin n, x (Fin.castLE h i) ∈ A)
    (hz : ∀ i : Fin m, n ≤ i.val → x i = 0) : x ∈ paddedDigitVectors h A := by
  let z : Fin n → ↥A := fun i => ⟨x (Fin.castLE h i),ha i⟩
  refine Finset.mem_image.mpr ⟨z,Finset.mem_univ _,?_⟩
  funext i
  by_cases hi : i.val < n
  · simp only [hi, dite_true, z]
    congr 1
  · simp [hi,hz i (by omega)]

/-- For v active complex rows, both quadratures give only 2v independent
alphabet entries, even if the output has m complex rows. -/
theorem padded_complex_digit_vectors {v m : ℕ} (h : v ≤ m) (A : Finset ℝ)
    (x : Fin (m*2) → ℝ)
    (ha : ∀ i : Fin (v*2), x (Fin.castLE (Nat.mul_le_mul_right 2 h) i) ∈ A)
    (hz : ∀ i : Fin (m*2), v*2 ≤ i.val → x i = 0) :
    ∃ D : Finset (Fin (m*2) → ℝ), x ∈ D ∧ D.card ≤ A.card^(2*v) := by
  refine ⟨paddedDigitVectors (Nat.mul_le_mul_right 2 h) A,
    mem_paddedDigitVectors _ A x ha hz,?_⟩
  simpa [Nat.mul_comm] using paddedDigitVectors_card (Nat.mul_le_mul_right 2 h) A

/-- Realified complex row sums, padded with zeros outside the active rows. -/
def edgePaddedDigitVector {ι : Type*} [Fintype ι] {u v m : ℕ}
    (B : Fin v → ι → Fin u → ℂ) (S : ι → Fin u → ℂ) : Fin (m*2) → ℝ :=
  fun i => if hi : i.val < v*2 then
    projectionRealVector (fun j => ∑ k, ∑ t, B j k t * S k t) ⟨i.val,hi⟩ else 0

/-- A single common alphabet contains every padded projected digit vector. -/
theorem edgePaddedDigitVector_mem {ι : Type*} [Fintype ι] {u v m : ℕ} (h : v ≤ m)
    (B : Fin v → ι → Fin u → ℂ) (S : ι → Fin u → ℂ)
    (hBr : ∀ j i k, (B j i k).re ∈ Set.range e)
    (hBi : ∀ j i k, (B j i k).im ∈ Set.range e)
    (hSr : ∀ i k, (S i k).re ∈ gainDigits b Q)
    (hSi : ∀ i k, (S i k).im ∈ gainDigits b Q) :
    edgePaddedDigitVector B S ∈ paddedDigitVectors (Nat.mul_le_mul_right 2 h)
      (signedGainDigitSums e b (Fintype.card ι * u * 2) Q) := by
  apply mem_paddedDigitVectors
  · intro i
    have hi : (Fin.castLE (Nat.mul_le_mul_right 2 h) i).val < v*2 := i.isLt
    simp only [edgePaddedDigitVector, hi, dite_true]
    let t := (finProdFinEquiv (m := v) (n := 2)).symm i
    have ht := complex_sum_signed_digits e b (B t.1) S (hBr t.1) (hBi t.1) hSr hSi
    change (if t.2 = 0 then _ else _) ∈ _
    split_ifs
    · exact ht.1
    · exact ht.2
  · intro i hi
    simp [edgePaddedDigitVector, show ¬ i.val < v*2 by omega]

open Lean in
run_cmd do
  for decl in #[``signedGainDigitSums_of_finite, ``complex_sum_signed_digits, ``paddedDigitVectors_card, ``mem_paddedDigitVectors, ``padded_complex_digit_vectors, ``edgePaddedDigitVector_mem] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
