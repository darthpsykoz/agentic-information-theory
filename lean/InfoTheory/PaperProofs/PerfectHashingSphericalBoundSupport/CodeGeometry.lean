import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.LocalKernels
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.Puncturing
import InfoTheory.Solutions.PerfectHashingFourCapacity

/-! The code's empirical marginals, fixed-pair Hansel bound, and diagonal selection. -/

open scoped BigOperators
open InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

private theorem sum_symbol_count_mul {n : ℕ} (C : Finset (Fin n → Fin 4)) (i : Fin n)
    (g : Fin 4 → ℝ) :
    (∑ a : Fin 4, ((C.filter fun x => x i = a).card : ℝ) * g a) = ∑ x ∈ C, g (x i) := by
  have he (a : Fin 4) :
      ((C.filter fun x => x i = a).card : ℝ) * g a = ∑ x ∈ C.filter (fun x => x i = a), g a := by
    simp [nsmul_eq_mul]
  simp_rw [he, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [eq_comm]

theorem symbolFrequency_sum {n : ℕ} {C : Finset (Fin n → Fin 4)} (hC : C.Nonempty)
    (i : Fin n) : ∑ a, symbolFrequency C i a = 1 := by
  unfold symbolFrequency
  rw [← Finset.sum_div]
  have he := sum_symbol_count_mul C i (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at he
  rw [he, div_self (ne_of_gt (by exact_mod_cast hC.card_pos))]

theorem admissible_of_balanced {n : ℕ} {C : Finset (Fin n → Fin 4)} (hC : C.Nonempty)
    (hb : Balanced C) (i : Fin n) : AdmissibleMarginal (symbolFrequency C i) :=
  ⟨symbolFrequency_sum hC i, hb i⟩

private theorem pair_complement_frequency {n : ℕ} {C : Finset (Fin n → Fin 4)} (hC : C.Nonempty)
    (i : Fin n) {a b : Fin 4} (hab : a ≠ b) :
    ((C.filter fun x => x i ≠ a ∧ x i ≠ b).card : ℝ) / C.card =
      1 - symbolFrequency C i a - symbolFrequency C i b := by
  let D := C.filter (fun x => x i ≠ a)
  have h₁ : ((C.filter fun x => x i = a).card : ℝ) + D.card = C.card := by
    exact_mod_cast C.card_filter_add_card_filter_not (fun x => x i = a)
  have h₂ : ((D.filter fun x => x i = b).card : ℝ) + (D.filter fun x => x i ≠ b).card = D.card := by
    exact_mod_cast D.card_filter_add_card_filter_not (fun x => x i = b)
  have hd : D.filter (fun x => x i = b) = C.filter (fun x => x i = b) := by
    ext x
    have hh : x i = b → x i ≠ a := fun hx => hx ▸ hab.symm
    simp only [D, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hh h.2⟩, h.2⟩⟩
  rw [hd, Finset.filter_filter] at h₂
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  unfold symbolFrequency
  field_simp [hcard.ne']
  linarith only [h₁, h₂]

/-- The exact fixed-pair weighted Hansel inequality of Lemma 3 for four
symbols. In this case the pair weight is one minus the two symbol frequencies. -/
theorem weighted_hansel_four {n : ℕ} {C : Finset (Fin n → Fin 4)}
    (hC : IsFourHashCode n C) (hM : 4 ≤ C.card) {x y : Fin n → Fin 4}
    (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    (1 - 2/(C.card : ℝ)) * log2 ((C.card : ℝ)-2) ≤
      ∑ i, if x i ≠ y i then 1-symbolFrequency C i (x i)-symbolFrequency C i (y i) else 0 := by
  have h := InfoTheory.Solutions.PerfectHashingFourCapacity.hansel_fourHash
    hC (by omega) hx hy hxy
  have he (i : Fin n) :
      (if x i ≠ y i then ((C.filter (fun z => z i ≠ x i ∧ z i ≠ y i)).card : ℝ) / C.card else 0) =
        if x i ≠ y i then 1-symbolFrequency C i (x i)-symbolFrequency C i (y i) else 0 := by
    split_ifs with hi
    · exact pair_complement_frequency ⟨x,hx⟩ i hi
    · rfl
  have hcard : (C.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_ne_zero.mpr (show C.Nonempty from ⟨x,hx⟩))
  simp_rw [he] at h
  have he' : ((C.card : ℝ)-2) / (C.card : ℝ) = 1 - 2/(C.card : ℝ) := by
    field_simp [hcard]
  rwa [← he']

/-- The sum of the coordinate kernels, using marginals of the original code. -/
noncomputable def totalKernel {n : ℕ} (C : Finset (Fin n → Fin 4))
    (x y : Fin n → Fin 4) : ℝ :=
  ∑ i, kernel (symbolFrequency C i) (x i) (y i)

theorem totalKernel_hansel {n : ℕ} {C : Finset (Fin n → Fin 4)}
    (hC : IsFourHashCode n C) (hb : Balanced C) (hM : 4 ≤ C.card)
    {x y : Fin n → Fin 4} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    16 * ((1 - 2/(C.card : ℝ)) * log2 ((C.card : ℝ)-2)) ≤
      totalKernel C x x + totalKernel C y y - 2 * totalKernel C x y := by
  have hn : C.Nonempty := ⟨x,hx⟩
  have hsum : totalKernel C x x + totalKernel C y y - 2 * totalKernel C x y =
      16 * ∑ i, if x i ≠ y i then 1-symbolFrequency C i (x i)-symbolFrequency C i (y i) else 0 := by
    unfold totalKernel
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = y i
    · rw [hi]
      simp
      ring
    · rw [ite_eq_left hi, kernel_distance (admissible_of_balanced hn hb i) hi]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left (weighted_hansel_four hC hM hx hy hxy) (by norm_num)

theorem totalKernel_mean_diagonal {n : ℕ} {C : Finset (Fin n → Fin 4)}
    (hC : C.Nonempty) (hb : Balanced C) :
    (∑ x ∈ C, totalKernel C x x)/(C.card : ℝ) =
      3 * (n : ℝ) - 8 * ∑ i, marginalVariance (symbolFrequency C i) := by
  unfold totalKernel
  rw [Finset.sum_comm, Finset.sum_div]
  have hd (i : Fin n) :
      (∑ x ∈ C, kernel (symbolFrequency C i) (x i) (x i))/(C.card : ℝ) =
        3 - 8 * marginalVariance (symbolFrequency C i) := by
    rw [← sum_symbol_count_mul C i (fun a => kernel (symbolFrequency C i) a a),
      Finset.sum_div, ← kernel_mean_diagonal (admissible_of_balanced hC hb i)]
    apply Finset.sum_congr rfl
    intro a _
    unfold symbolFrequency
    rw [mul_div_right_comm]
  simp_rw [hd, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [nsmul_eq_mul, mul_comm]

/-- The code subset from Step 3 of the four-symbol bound, selected by the
diagonal of the sum of the original coordinate kernels. -/
noncomputable def diagonalSelection {n : ℕ} (C : Finset (Fin n → Fin 4)) :
    Finset (Fin n → Fin 4) := by
  classical
  exact C.filter (fun x => totalKernel C x x ≤
    3*(n : ℝ)-8*(∑ i, marginalVariance (symbolFrequency C i))+Real.sqrt n)

theorem diagonalSelection_card {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → Fin 4)}
    (hC : C.Nonempty) (hb : Balanced C) :
    (C.card : ℝ)/(3*Real.sqrt n+1) ≤ (diagonalSelection C).card := by
  classical
  let M : ℝ := C.card
  let D : ℝ := 3*n-8*(∑ i, marginalVariance (symbolFrequency C i))
  let t := Real.sqrt (n : ℝ)
  let Good := diagonalSelection C
  let Bad := C.filter (fun x => ¬ totalKernel C x x ≤ D+t)
  have hsum : (Good.card : ℝ) + Bad.card = M := by
    change ((C.filter (fun x => totalKernel C x x ≤ D+t)).card : ℝ) +
      ((C.filter (fun x => ¬ totalKernel C x x ≤ D+t)).card : ℝ) = (C.card : ℝ)
    exact_mod_cast C.card_filter_add_card_filter_not (fun x => totalKernel C x x ≤ D+t)
  have hM : 0 < M := by
    change (0 : ℝ) < C.card
    exact_mod_cast hC.card_pos
  have hnon (x : Fin n → Fin 4) : 0 ≤ totalKernel C x x :=
    Finset.sum_nonneg fun i _ => (kernel_posSemidef (admissible_of_balanced hC hb i)).diag_nonneg
  have hmean : (∑ x ∈ C, totalKernel C x x) = M*D := by
    have h := (div_eq_iff hM.ne').mp (totalKernel_mean_diagonal hC hb)
    exact h.trans (mul_comm _ _)
  have hbad : (Bad.card : ℝ) * (D+t) ≤ M*D := by
    rw [← hmean]
    calc
      _ = ∑ _x ∈ Bad, (D+t) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Bad, totalKernel C x x :=
        Finset.sum_le_sum fun x hx => (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => (Finset.mem_filter.mp hx).1)
        (fun x _ _ => hnon x)
  have hvar (i : Fin n) : 0 ≤ marginalVariance (symbolFrequency C i) := by
    unfold marginalVariance InfoTheory.Solutions.PerfectHashingFourCapacitySupport.variance
    exact Finset.sum_nonneg fun a _ => sq_nonneg _
  have hD : D ≤ 3*n := by
    dsimp [D]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hvar i)]
  have he : t^2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have ht : 0 < t := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hprod : M*t ≤ (Good.card : ℝ)*(D+t) := by
    rw [← hsum] at hbad ⊢
    linarith only [hbad]
  have hex : D+t ≤ 3*(n : ℝ)+t := by linarith
  have hprod' := hprod.trans (mul_le_mul_of_nonneg_left hex (Nat.cast_nonneg Good.card))
  change M/(3*t+1) ≤ (Good.card : ℝ)
  apply (div_le_iff₀ (by positivity)).2
  have hh : M*t ≤ ((Good.card : ℝ)*(3*t+1))*t := by
    rw [show (Good.card : ℝ) * (3*t+1) * t = (Good.card : ℝ) * (3*t^2+t) by ring, he]
    exact hprod'
  exact (mul_le_mul_iff_of_pos_right ht).mp hh

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
