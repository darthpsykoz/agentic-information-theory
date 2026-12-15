import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.DensityContinuity

/-! Subset expansions for a uniform permutation of a list of channel rows
and the product of its averaged marginal. -/

open InfoTheory InfoTheory.Bridge Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z] {n : ℕ}

private noncomputable def pairing (Q : ProbDist Z) (f g : (Fin n → Z) → ℝ) : ℝ :=
  ∑ z, (iidDist Q n).pmf z * (f z * g z)

private theorem pairing_swap (Q : ProbDist Z) (f g : (Fin n → Z) → ℝ) :
    pairing Q f g = pairing Q g f :=
  sum_congr rfl fun z _ => by rw [mul_comm (f z)]

private theorem tensor_pair (Q : ProbDist Z) {T U : Finset (Fin n)} (hne : T ≠ U)
    (a b : Fin n → Z → ℝ)
    (ha : ∀ i, ∑ z, Q.pmf z * a i z = 0) (hb : ∀ i, ∑ z, Q.pmf z * b i z = 0) :
    pairing Q (fun z => ∏ i ∈ T, a i (z i)) (fun z => ∏ i ∈ U, b i (z i)) = 0 := by
  let H := fun i y => Q.pmf y * ((if i ∈ T then a i y else 1) * (if i ∈ U then b i y else 1))
  calc
    _ = ∑ z : Fin n → Z, ∏ i, H i (z i) := by
      refine sum_congr rfl fun z _ => ?_
      unfold H
      rw [prod_mul_distrib, prod_mul_distrib, prod_ite_mem_eq, prod_ite_mem_eq]
      rfl
    _ = 0 := by
      rw [← Fintype.prod_sum H]
      have h : ∃ i, ¬ (i ∈ T ↔ i ∈ U) := by
        by_contra! he
        exact hne (Finset.ext he)
      obtain ⟨i,hi⟩ := h
      apply prod_eq_zero (mem_univ i)
      by_cases ht : i ∈ T
      · have hu : i ∉ U := by tauto
        simpa [H,ht,hu] using ha i
      · have hu : i ∈ U := by tauto
        simpa [H,ht,hu] using hb i

/-- A linear combination of centered product terms on T, represented by
the universal property of linear combinations against test functions. -/
private def OnSubset (Q : ProbDist Z) (T : Finset (Fin n)) (f : (Fin n → Z) → ℝ) : Prop :=
  ∀ g : (Fin n → Z) → ℝ, (∀ a : Fin n → Z → ℝ, (∀ i, ∑ z, Q.pmf z * a i z = 0) →
    pairing Q (fun z => ∏ i ∈ T, a i (z i)) g = 0) → pairing Q f g = 0

private theorem onSubset_sub {Q : ProbDist Z} {T : Finset (Fin n)} {f g : (Fin n → Z) → ℝ}
    (hf : OnSubset Q T f) (hg : OnSubset Q T g) : OnSubset Q T (fun z => f z - g z) := by
  intro h hh
  have h1 := hf h hh
  have h2 := hg h hh
  unfold pairing at *
  simp_rw [sub_mul, mul_sub, sum_sub_distrib, h1, h2, sub_zero]

private theorem onSubset_average {Q : ProbDist Z} {T : Finset (Fin n)}
    {ι : Type*} [Fintype ι] {f : ι → (Fin n → Z) → ℝ}
    (hf : ∀ i, OnSubset Q T (f i)) :
    OnSubset Q T (fun z => (∑ i, f i z) / (Fintype.card ι : ℝ)) := by
  intro h hh
  unfold pairing
  simp_rw [div_mul_eq_mul_div, ← mul_div_assoc, sum_mul, mul_sum]
  rw [← sum_div, sum_comm]
  simp [show ∀ i, (∑ z, (iidDist Q n).pmf z * (f i z * h z)) = 0 from fun i => hf i h hh]

private theorem norm_expansion (Q : ProbDist Z) (f : Finset (Fin n) → (Fin n → Z) → ℝ)
    (hf : ∀ T, OnSubset Q T (f T)) (b : Finset (Fin n) → ℝ)
    (hb : ∀ T z, |f T z| ≤ b T) :
    (nullNorm (iidDist Q n) (fun z => ∑ T, f T z))^2 ≤ ∑ T, (b T)^2 := by
  have hzero {T U} (h : T ≠ U) : pairing Q (f T) (f U) = 0 := by
    apply hf T
    intro a ha
    rw [pairing_swap]
    exact hf U _ (fun c hc => tensor_pair Q h.symm c a hc ha)
  unfold nullNorm
  rw [Real.sq_sqrt (sum_nonneg fun z _ => mul_nonneg (ProbDist.nonneg _ _) (sq_nonneg _))]
  calc
    _ = ∑ T, ∑ U, pairing Q (f T) (f U) := by
      unfold pairing
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro T _
      rw [sum_eq_single T]
      · calc
          _ ≤ ∑ z, (iidDist Q n).pmf z * b T ^ 2 := by
            apply sum_le_sum
            intro z _
            apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
            rw [← sq, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb T z) 2
          _ = _ := by rw [← sum_mul, ProbDist.sum_one, one_mul]
      · exact fun U _ h => hzero h.symm
      · simp


/-- A composition is a list of n rows with one entry per symbol occurrence.
A uniform permutation produces its shell law. -/
noncomputable def permutedRows (R : Fin n → ProbDist Z) : ProbDist (Fin n → Z) where
  pmf z := (∑ σ : Equiv.Perm (Fin n), ∏ i, (R (σ i)).pmf (z i)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  nonneg z := div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => ProbDist.nonneg _ _)
    (Nat.cast_nonneg _)
  sum_one := by
    have h (σ : Equiv.Perm (Fin n)) :
        (∑ z : Fin n → Z, ∏ i, (R (σ i)).pmf (z i)) = 1 := by
      rw [← Fintype.prod_sum (fun i y => (R (σ i)).pmf y)]
      exact prod_eq_one fun _ _ => ProbDist.sum_one _
    rw [← sum_div, sum_comm]
    simp_rw [h]
    simp [Fintype.card_ne_zero]

noncomputable def averageRow (R : Fin n → ProbDist Z) (hn : 0 < n) : ProbDist Z where
  pmf y := (∑ i, (R i).pmf y) / (n:ℝ)
  nonneg y := div_nonneg (sum_nonneg fun _ _ => ProbDist.nonneg _ _) (Nat.cast_nonneg _)
  sum_one := by
    rw [← sum_div, sum_comm]
    simp [ProbDist.sum_one, hn.ne']

noncomputable def rowTilt (Q : ProbDist Z) (R : Fin n → ProbDist Z) (i : Fin n) (y : Z) :=
  (R i).pmf y / Q.pmf y - 1


noncomputable def shellPart (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (T : Finset (Fin n)) (z : Fin n → Z) :=
  (∑ σ : Equiv.Perm (Fin n), ∏ i ∈ T, rowTilt Q R (σ i) (z i)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

noncomputable def productPart (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (T : Finset (Fin n)) (z : Fin n → Z) :=
  ∏ i ∈ T, ((∑ j, rowTilt Q R j (z i)) / (n:ℝ))

private theorem row_center (Q : ProbDist Z) (R : Fin n → ProbDist Z) (hQ : ∀ z, 0 < Q.pmf z)
    (i : Fin n) : ∑ y, Q.pmf y * rowTilt Q R i y = 0 := by
  unfold rowTilt
  simp_rw [mul_sub, mul_div_cancel₀ _ (hQ _).ne', mul_one, sum_sub_distrib,
    ProbDist.sum_one, sub_self]

theorem shell_density_expansion (Q : ProbDist Z) (R : Fin n → ProbDist Z) (z : Fin n → Z) :
    (permutedRows R).pmf z / (iidDist Q n).pmf z = ∑ T, shellPart Q R T z := by
  have he (σ : Equiv.Perm (Fin n)) :
      (∏ i, (R (σ i)).pmf (z i)) / (∏ i, Q.pmf (z i)) =
      ∑ T : Finset (Fin n), ∏ i ∈ T, rowTilt Q R (σ i) (z i) := by
    rw [← prod_div_distrib]
    simpa [rowTilt] using (prod_one_add (s := univ) (f := fun i => rowTilt Q R (σ i) (z i)))
  simp only [permutedRows, iidDist, shellPart]
  rw [div_right_comm, sum_div]
  simp_rw [he]
  rw [sum_comm, sum_div]

theorem product_density_expansion (Q : ProbDist Z) (R : Fin n → ProbDist Z) (hn : 0 < n)
    (z : Fin n → Z) :
    (iidDist (averageRow R hn) n).pmf z / (iidDist Q n).pmf z = ∑ T, productPart Q R T z := by
  have he (y : Z) : (averageRow R hn).pmf y / Q.pmf y =
      1 + (∑ j, rowTilt Q R j y) / (n:ℝ) := by
    simp only [averageRow, rowTilt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← sum_div]
    rw [div_right_comm, sub_div, div_self (by positivity : (n:ℝ) ≠ 0)]
    ring
  simp only [iidDist, ← prod_div_distrib, he, prod_one_add, powerset_univ, productPart]


theorem shell_orthogonal_bounds (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (hn : 0 < n) (b d : Finset (Fin n) → ℝ)
    (hf : ∀ T z, |shellPart Q R T z| ≤ b T)
    (hg : ∀ T z, |productPart Q R T z| ≤ b T)
    (hd : ∀ T z, |shellPart Q R T z - productPart Q R T z| ≤ d T) :
    let N := iidDist Q n
    let f := fun z => (permutedRows R).pmf z / N.pmf z
    let g := fun z => (iidDist (averageRow R hn) n).pmf z / N.pmf z
    (nullNorm N f)^2 ≤ ∑ T, b T ^ 2 ∧
    (nullNorm N g)^2 ≤ ∑ T, b T ^ 2 ∧
    (nullNorm N (fun z => f z - g z))^2 ≤ ∑ T, d T ^ 2 := by
  have hs (T) : OnSubset Q T (shellPart Q R T) := by
    apply onSubset_average (f := fun (σ : Equiv.Perm (Fin n)) z =>
      ∏ i ∈ T, rowTilt Q R (σ i) (z i))
    exact fun σ g h => h (fun i => rowTilt Q R (σ i)) fun i => row_center Q R hQ (σ i)
  have hp (T) : OnSubset Q T (productPart Q R T) := by
    intro g h
    apply h (fun _ y => (∑ j, rowTilt Q R j y) / (n:ℝ))
    intro i
    simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]
    simp [row_center Q R hQ]
  dsimp only
  simp_rw [shell_density_expansion, product_density_expansion, ← sum_sub_distrib]
  exact ⟨norm_expansion Q _ hs b hf, norm_expansion Q _ hp b hg,
    norm_expansion Q (fun T z => shellPart Q R T z - productPart Q R T z)
      (fun T => onSubset_sub (hs T) (hp T)) d hd⟩


run_cmd do
  for result in #[``shell_density_expansion, ``product_density_expansion, ``shell_orthogonal_bounds] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
