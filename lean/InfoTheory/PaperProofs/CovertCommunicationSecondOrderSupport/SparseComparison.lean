import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.InjectionMean
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.InjectionGap
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SeriesTail
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.SubsetExpansion
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.TestingBounds

/-! Sparse constant-composition approximation for arbitrary finite channel rows. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {Z : Type*} [Fintype Z] {n : ℕ} {C D : ℝ}

private theorem subset_bounds (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (hn : 0 < n)
    (A : Finset (Fin n)) (ha : ∀ i ∉ A, R i = Q)
    (hD : 0 ≤ D) (hu : ∀ i y, |rowTilt Q R i y| ≤ D)
    (T : Finset (Fin n)) (z : Fin n → Z) :
    let b := ((A.card:ℝ)/n * D)^T.card
    |shellPart Q R T z| ≤ b ∧ |productPart Q R T z| ≤ b ∧
    |shellPart Q R T z - productPart Q R T z| ≤
      if 2 ≤ T.card then 2*b*(T.card:ℝ)^2/A.card else 0 := by
  intro b
  let f := fun (i : T) j => rowTilt Q R j (z i)
  let H := fun u : (↥T → ↥A) => ∏ i : T, f i (u i)
  have hf (i : T) (j) (hj : j ∉ A) : f i j = 0 := by
    simp [f,rowTilt,ha j hj,(hQ (z i)).ne']
  have hH (u) : |H u| ≤ D^T.card := by
    unfold H
    rw [Finset.abs_prod]
    exact (prod_le_prod₀ (s := univ) (g := fun _ : T => D) (fun i _ => abs_nonneg (f i (u i))) (fun i _ => hu (u i) (z i))).trans_eq
      (by simp)
  have hT : Fintype.card ↥T = T.card := Fintype.card_coe _
  have hA : Fintype.card ↥A = A.card := Fintype.card_coe _
  have ha' : A.card ≤ n := by simpa using card_le_univ A
  have ht : T.card ≤ n := by simpa using card_le_univ T
  have hs : shellPart Q R T z = (∑ u : ↥T ↪ ↥A, H u) / (n.descFactorial T.card : ℝ) := by
    refine Eq.trans ?_ (perm_tensor_mean T A f hf)
    unfold shellPart f
    congr 1
    exact sum_congr rfl fun σ _ => (prod_coe_sort T (fun i => rowTilt Q R (σ i) (z i))).symm
  have hp : productPart Q R T z = (∑ u, H u) / (n:ℝ)^T.card := by
    refine Eq.trans ?_ (iid_tensor_mean T A f hf)
    exact (prod_coe_sort T (fun i => (∑ j, rowTilt Q R j (z i)) / (n:ℝ))).symm
  have h1 : |shellPart Q R T z| ≤ b := hs.symm ▸
    injection_average_bound hT hA hn ha' ht hD H hH
  have h2 : |productPart Q R T z| ≤ b := by
    rw [hp, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^T.card)]
    have h := (abs_sum_le_sum_abs H univ).trans (sum_le_sum fun i _ => hH i)
    refine (div_le_div_of_nonneg_right h (pow_nonneg (Nat.cast_nonneg n) _)).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fun, hA, hT, nsmul_eq_mul, Nat.cast_pow]
    unfold b
    rw [mul_pow, div_pow]
    ring
  refine ⟨h1,h2,?_⟩
  rcases Nat.eq_zero_or_pos A.card with hw|hw
  · by_cases ht0 : T.card = 0
    · have hte := card_eq_zero.mp ht0
      subst T
      simp [shellPart, productPart, Fintype.card_ne_zero]
    · have hb : b = 0 := by simp [b,hw,zero_pow ht0]
      rw [hb] at h1 h2
      rw [abs_nonpos_iff.mp h1, abs_nonpos_iff.mp h2, hb]
      simp
  rw [hs,hp]
  exact injection_gap hT hA hn hw ha' ht hD H hH


/-- Lemma 1(1) for an arbitrary multiset of output rows. The tilt bound D
is fixed over the finite channel alphabet, independently of the composition. -/
theorem sparse_comparison (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (hn : 0 < n) (A : Finset (Fin n))
    (ha : ∀ i ∉ A, R i = Q) (hc : (A.card:ℝ) ≤ C * √n)
    (hD : 0 ≤ D) (hu : ∀ i y, |rowTilt Q R i y| ≤ D) :
    let N := iidDist Q n
    let F := permutedRows R
    let G := iidDist (averageRow R hn) n
    let f := fun z => F.pmf z / N.pmf z
    let g := fun z => G.pmf z / N.pmf z
    let d := nullNorm N (fun z => f z - g z)
    d ≤ √(64*D^4*exp (16*(C*D)^2)) * ((A.card:ℝ)/n) ∧
      nullNorm N f + nullNorm N g ≤ 2 * √(exp ((C*D)^2)) ∧
      finiteTV F.pmf G.pmf ≤ d/2 := by
  intro N F G f g d
  let b := fun T : Finset (Fin n) => ((A.card:ℝ)/n * D)^T.card
  let e := fun T : Finset (Fin n) =>
    if 2 ≤ T.card then 2 * b T * (T.card:ℝ)^2 / A.card else 0
  have h := subset_bounds Q R hQ hn A ha hD hu
  obtain ⟨hf,hg,hd⟩ := shell_orthogonal_bounds Q R hQ hn b e (fun T z => (h T z).1)
    (fun T z => (h T z).2.1) (fun T z => (h T z).2.2)
  have hN : ∀ z, 0 < N.pmf z := fun z => Finset.prod_pos (s := univ) fun i _ => hQ (z i)
  refine ⟨?_, ?_, finiteTV_le_half_l2_density F G N hN⟩
  · apply (sq_le_sq₀ (show 0 ≤ d from sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine hd.trans ?_
    rcases Nat.eq_zero_or_pos A.card with hw|hw
    · simp [e,hw]
    · simpa only [e,b,ite_pow,zero_pow (by decide : 2 ≠ 0)] using multishell_sum hn hw hD hc
  · rw [two_mul]
    have hb := multishell_norm_sum hn hc D
    exact add_le_add (Real.le_sqrt_of_sq_le (hf.trans hb)) (Real.le_sqrt_of_sq_le (hg.trans hb))


private theorem convert_rate {d K : ℝ} (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hn : 0 < n) (h : d ≤ K / √n) :
    d ≤ K / (n:ℝ)^(3/8:ℝ) ∧
      d^(3/4:ℝ) ≤ K^(3/4:ℝ) / (n:ℝ)^(3/8:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow] at h
  constructor
  · exact h.trans (div_le_div_of_nonneg_left hK (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)))
  · refine (Real.rpow_le_rpow hd h (by norm_num : (0:ℝ) ≤ 3/4)).trans_eq ?_
    rw [Real.div_rpow hK (by positivity), ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num

/-- Lemma 1(2) with an explicit uniform constant. -/
theorem sparse_kl_comparison (Q : ProbDist Z) (R : Fin n → ProbDist Z)
    (hQ : ∀ z, 0 < Q.pmf z) (hn : 0 < n) (A : Finset (Fin n))
    (ha : ∀ i ∉ A, R i = Q) (hC : 0 < C) (hc : (A.card:ℝ) ≤ C * √n)
    (hD : 0 ≤ D) (hu : ∀ i y, |rowTilt Q R i y| ≤ D) :
    let N := iidDist Q n
    let F := permutedRows R
    let G := iidDist (averageRow R hn) n
    let K := √(64*D^4*exp (16*(C*D)^2)) * C
    |klNats F N - klNats G N| ≤
      (4 / exp 1 * K^(3/4:ℝ) + K * √(exp ((C*D)^2))) / (n:ℝ)^(3/8:ℝ) := by
  intro N F G K
  let f := fun z => F.pmf z / N.pmf z
  let g := fun z => G.pmf z / N.pmf z
  let d := nullNorm N (fun z => f z - g z)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨h₁,h₂,_⟩ := sparse_comparison Q R hQ hn A ha hc hD hu
  have h : d ≤ K/√n := by
    refine h₁.trans ?_
    unfold K
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg n)
    rwa [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)] at he
  obtain ⟨hl,hr⟩ := convert_rate hd hK hn h
  have hN : ∀ z, 0 < N.pmf z := fun z => Finset.prod_pos (s := univ) fun i _ => hQ (z i)
  refine (kl_l2_continuity F G N hN).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4/exp 1))
    (div_le_div_of_nonneg_right (mul_le_mul hl h₂
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
  ring


/-- Uniformity in the composition, including zero weight. The list R has
one row per occurrence and is permuted uniformly, so repeated symbols
enter with their full multiplicities. -/
theorem sparse_constant_composition {I : Type*} [Fintype I]
    (Q : ProbDist Z) (P : I → ProbDist Z) (hQ : ∀ z, 0 < Q.pmf z) (hC : 0 < C) :
    ∃ L B K : ℝ, ∀ (n : ℕ) (hn : 0 < n) (R : Fin n → ProbDist Z) (A : Finset (Fin n)),
      (∀ i ∉ A, R i = Q) → (∀ i ∈ A, ∃ j, R i = P j) → (A.card:ℝ) ≤ C * √n →
      let N := iidDist Q n
      let F := permutedRows R
      let G := iidDist (averageRow R hn) n
      let f := fun z => F.pmf z / N.pmf z
      let g := fun z => G.pmf z / N.pmf z
      let d := nullNorm N (fun z => f z - g z)
      d ≤ L * ((A.card:ℝ)/n) ∧ nullNorm N f + nullNorm N g ≤ B ∧
        finiteTV F.pmf G.pmf ≤ d/2 ∧
        |klNats F N - klNats G N| ≤ K / (n:ℝ)^(3/8:ℝ) := by
  let D := ∑ j, ∑ y, |(P j).pmf y / Q.pmf y - 1|
  have hD : 0 ≤ D := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  let L := √(64*D^4*exp (16*(C*D)^2))
  refine ⟨L, 2 * √(exp ((C*D)^2)), 4 / exp 1 * (L*C)^(3/4:ℝ) +
      L*C * √(exp ((C*D)^2)), ?_⟩
  intro n hn R A ha hp hc N F G f g d
  have hu (i y) : |rowTilt Q R i y| ≤ D := by
    by_cases h : i ∈ A
    · obtain ⟨j,hj⟩ := hp i h
      unfold rowTilt
      rw [hj]
      exact (single_le_sum (f := fun y => |(P j).pmf y / Q.pmf y - 1|)
        (fun _ _ => abs_nonneg _) (mem_univ y)).trans (single_le_sum
          (f := fun j => ∑ y, |(P j).pmf y / Q.pmf y - 1|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j))
    · simpa [rowTilt, ha i h, (hQ y).ne'] using hD
  obtain ⟨h₁,h₂,h₃⟩ := sparse_comparison Q R hQ hn A ha hc hD hu
  exact ⟨h₁,h₂,h₃,sparse_kl_comparison Q R hQ hn A ha hC hc hD hu⟩


run_cmd do
  for result in #[``sparse_comparison, ``sparse_kl_comparison, ``sparse_constant_composition] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
