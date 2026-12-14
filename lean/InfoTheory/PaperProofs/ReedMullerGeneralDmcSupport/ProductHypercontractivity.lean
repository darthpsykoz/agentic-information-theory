import InfoTheory.Core
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Basic

/-! Elementary fourth-moment bounds on finite product laws. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Finset
open scoped BigOperators

variable {Z : Type*} [Fintype Z]

/-- The manuscript's one-site constant from the lower bound on atom mass. -/
noncomputable def productHypercontractiveConstant (lower : ℝ) : ℝ :=
  max 4 (Real.sqrt (3 / lower))

private theorem hyperC_ge_four (lower : ℝ) : 4 ≤ productHypercontractiveConstant lower :=
  le_max_left _ _

private theorem hyperC_sq_ge (lower : ℝ) (hlower : 0 < lower) :
    3 / lower ≤ productHypercontractiveConstant lower ^ 2 := by
  rw [← Real.sq_sqrt (show 0 ≤ 3 / lower by positivity)]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _

/-- The exact one-site fourth-moment estimate used in the tensorization.
The finite type is the support, so every atom has mass at least `lower`. -/
theorem one_site_fourth_moment (ν : ProbDist Z) {lower : ℝ} (hlower : 0 < lower)
    (hw : ∀ z, lower ≤ ν.pmf z) (a : ℝ) (f : Z → ℝ)
    (hf : ∑ z, ν.pmf z * f z = 0) :
    (∑ z, ν.pmf z * (a + f z)^4) ≤
      (a^2 + productHypercontractiveConstant lower * ∑ z, ν.pmf z * f z^2)^2 := by
  classical
  let v := ∑ z, ν.pmf z * f z^2
  let w := ∑ z, ν.pmf z * f z^4
  let C := productHypercontractiveConstant lower
  have hv : 0 ≤ v := sum_nonneg fun z _ => mul_nonneg (ν.nonneg z) (sq_nonneg _)
  have hz (z : Z) : lower * f z^2 ≤ v :=
    (mul_le_mul_of_nonneg_right (hw z) (sq_nonneg _)).trans
      (single_le_sum (f := fun z => ν.pmf z * f z^2)
        (fun i _ => mul_nonneg (ν.nonneg i) (sq_nonneg _)) (mem_univ z))
  have hw4 : lower * w ≤ v^2 := by
    calc
      _ = ∑ z, (ν.pmf z * f z^2) * (lower * f z^2) := by
        unfold w
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ z, (ν.pmf z * f z^2) * v := by
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (mul_nonneg (ν.nonneg _) (sq_nonneg _))
      _ = _ := by rw [← sum_mul]; ring
  have hmoment :
      (∑ z, ν.pmf z * (a + f z)^4) =
        a^4 + 6 * a^2 * v + 4 * a * (∑ z, ν.pmf z * f z^3) + w := by
    calc
      _ = ∑ z, (a^4 * ν.pmf z + (4 * a^3) * (ν.pmf z * f z) +
            (6 * a^2) * (ν.pmf z * f z^2) + (4 * a) * (ν.pmf z * f z^3) +
            ν.pmf z * f z^4) := by
        apply sum_congr rfl
        intro z _
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]
        simp only [← mul_sum, ν.sum_one, hf, mul_one, mul_zero, add_zero, v, w]
  have hthird : (4 * a) * (∑ z, ν.pmf z * f z^3) ≤ 2 * a^2 * v + 2 * w := by
    unfold v w
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have h : 4 * a * f z^3 ≤ 2 * a^2 * f z^2 + 2 * f z^4 := by
      nlinarith only [sq_nonneg (a * f z - f z^2)]
    have h' := mul_le_mul_of_nonneg_right h (ν.nonneg z)
    convert h' using 1 <;> ring
  change (∑ z, ν.pmf z * (a + f z)^4) ≤ (a^2 + C * v)^2
  rw [hmoment]
  have h4 : 4 ≤ C := hyperC_ge_four lower
  have hC2 : 3 / lower ≤ C^2 := hyperC_sq_ge lower hlower
  have h₂ := mul_le_mul_of_nonneg_right (show 8 ≤ 2 * C by linarith only [h4])
    (mul_nonneg (sq_nonneg a) hv)
  have h₄ : 3 * w ≤ C^2 * v^2 := by
    have hp : w ≤ v^2 / lower := (le_div_iff₀ hlower).mpr (by simpa only [mul_comm] using hw4)
    calc
      _ ≤ 3 * (v^2 / lower) := mul_le_mul_of_nonneg_left hp (by norm_num)
      _ = (3 / lower) * v^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)
  nlinarith only [hthird, h₂, h₄]

section ProductMoments

variable {I J : Type*} [Fintype I]

private noncomputable def weightedVector (w : I → ℝ) : (I → ℝ) →ₗ[ℝ] EuclideanSpace ℝ I where
  toFun f := WithLp.toLp 2 (fun i => Real.sqrt (w i) * f i)
  map_add' f g := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [mul_add]
  map_smul' a f := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [mul_left_comm, smul_eq_mul]

private noncomputable def weightedNorm (w : I → ℝ) (f : I → ℝ) : ℝ :=
  Real.sqrt (∑ i, w i * (f i)^2)

private theorem weightedNorm_eq_norm (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f : I → ℝ) :
    weightedNorm w f = ‖weightedVector w f‖ := by
  unfold weightedNorm
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply sum_congr rfl
  intro i _
  change w i * (f i)^2 = ‖Real.sqrt (w i) * f i‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hw i)]

private theorem weightedNorm_add (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (f g : I → ℝ) :
    weightedNorm w (f + g) ≤ weightedNorm w f + weightedNorm w g := by
  simp only [weightedNorm_eq_norm w hw, map_add]
  exact norm_add_le _ _

private theorem weightedNorm_mul (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 ≤ a) (f : I → ℝ) :
    weightedNorm w (fun i => a * f i) = a * weightedNorm w f := by
  change weightedNorm w (a • f) = _
  rw [weightedNorm_eq_norm w hw, weightedNorm_eq_norm w hw, map_smul, norm_smul, Real.norm_of_nonneg ha]

private theorem weightedNorm_sum (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (s : Finset J) (F : J → I → ℝ) :
    weightedNorm w (∑ j ∈ s, F j) ≤ ∑ j ∈ s, weightedNorm w (F j) := by
  simp only [weightedNorm_eq_norm w hw, map_sum]
  exact norm_sum_le _ _

/-- The actual atom probabilities of independent samples from the one-site
law. -/
noncomputable def productWeight (ν : ProbDist Z) {n : ℕ} (x : Fin n → Z) : ℝ :=
  ∏ j, ν.pmf (x j)

/-- Expectation with respect to the actual finite product law. -/
noncomputable def productExpectation (ν : ProbDist Z) {n : ℕ} (f : (Fin n → Z) → ℝ) : ℝ :=
  ∑ x, productWeight ν x * f x

private theorem productWeight_nonneg (ν : ProbDist Z) {n : ℕ} (x : Fin n → Z) :
    0 ≤ productWeight ν x :=
  prod_nonneg fun _ _ => ν.nonneg _

private theorem productWeight_total (ν : ProbDist Z) (n : ℕ) :
    ∑ x : Fin n → Z, productWeight ν x = 1 := by
  unfold productWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) z => ν.pmf z)]
  simp only [ν.sum_one, prod_const_one]

private def consEquiv (n : ℕ) : Z × (Fin n → Z) ≃ (Fin (n + 1) → Z) :=
  ⟨fun q => Fin.cons q.1 q.2, fun x => (x 0, fun i => x i.succ),
    fun q => by
      obtain ⟨z, x⟩ := q
      apply Prod.ext
      · simp
      · funext i
        simp,
    fun x => funext fun i => Fin.cases (by simp) (fun i => by simp) i⟩

private theorem productExpectation_cons (ν : ProbDist Z) {n : ℕ} (f : (Fin (n + 1) → Z) → ℝ) :
    productExpectation ν f = productExpectation ν
      (fun x : Fin n → Z => ∑ z, ν.pmf z * f (Fin.cons z x)) := by
  unfold productExpectation
  rw [← (consEquiv n).sum_comp (fun x => productWeight ν x * f x), Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [consEquiv, Equiv.coe_fn_mk]
  unfold productWeight
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

end ProductMoments

section SiteDegree

/-- An observable uses a set of sites if agreeing there forces equal values. -/
def UsesSites {n : ℕ} (S : Finset (Fin n)) (f : (Fin n → Z) → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

/-- The finite sums of observables using at most the indicated number of sites. -/
def HasSiteDegree {n : ℕ} (d : ℕ) (f : (Fin n → Z) → ℝ) : Prop :=
  ∃ (terms : ℕ) (S : Fin terms → Finset (Fin n)) (g : Fin terms → (Fin n → Z) → ℝ),
    (∀ j, (S j).card ≤ d ∧ UsesSites (S j) (g j)) ∧ ∀ x, f x = ∑ j, g j x

private def tailSites {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  univ.filter fun i => i.succ ∈ S

private theorem tailSites_map_subset {n : ℕ} (S : Finset (Fin (n + 1))) :
    (tailSites S).map (Fin.succEmb n) ⊆ S := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
  exact (mem_filter.mp hj).2

private theorem tailSites_card_le {n : ℕ} (S : Finset (Fin (n + 1))) :
    (tailSites S).card ≤ S.card := by
  simpa only [card_map] using card_le_card (tailSites_map_subset S)

private theorem tailSites_card_add_one_le {n : ℕ} {S : Finset (Fin (n + 1))} (h : 0 ∈ S) :
    (tailSites S).card + 1 ≤ S.card := by
  have hz : (0 : Fin (n + 1)) ∉ (tailSites S).map (Fin.succEmb n) := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i hi
  have hS : insert 0 ((tailSites S).map (Fin.succEmb n)) ⊆ S :=
    insert_subset_iff.mpr ⟨h, tailSites_map_subset S⟩
  simpa only [card_insert_of_notMem hz, card_map] using card_le_card hS

private theorem UsesSites.cons {n : ℕ} {S : Finset (Fin (n + 1))}
    {f : (Fin (n + 1) → Z) → ℝ} (h : UsesSites S f) (z : Z) :
    UsesSites (tailSites S) (fun x : Fin n → Z => f (Fin.cons z x)) := by
  intro x y hxy
  apply h
  intro i hi
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
      simp only [Fin.cons_succ]
      exact hxy i (mem_filter.mpr ⟨mem_univ i, hi⟩)

private noncomputable def meanSlice (ν : ProbDist Z) {n : ℕ} (f : (Fin (n + 1) → Z) → ℝ)
    (x : Fin n → Z) : ℝ :=
  ∑ z, ν.pmf z * f (Fin.cons z x)

private theorem meanSlice_usesSites (ν : ProbDist Z) {n : ℕ} {S : Finset (Fin (n + 1))}
    {f : (Fin (n + 1) → Z) → ℝ} (h : UsesSites S f) :
    UsesSites (tailSites S) (meanSlice ν f) := by
  intro x y hxy
  unfold meanSlice
  exact sum_congr rfl fun z _ => congrArg (ν.pmf z * ·) (h.cons z x y hxy)

private theorem meanSlice_sum (ν : ProbDist Z) {n : ℕ} {I : Type*} [Fintype I]
    (g : I → (Fin (n + 1) → Z) → ℝ) (x : Fin n → Z) :
    meanSlice ν (fun y => ∑ i, g i y) x = ∑ i, meanSlice ν (g i) x := by
  unfold meanSlice
  simp_rw [mul_sum]
  rw [sum_comm]

private theorem meanSlice_hasSiteDegree (ν : ProbDist Z) {n d : ℕ}
    {f : (Fin (n + 1) → Z) → ℝ} (h : HasSiteDegree d f) :
    HasSiteDegree d (meanSlice ν f) := by
  obtain ⟨terms, S, g, hs, hf⟩ := h
  refine ⟨terms, fun j => tailSites (S j), fun j => meanSlice ν (g j),
    fun j => ⟨(tailSites_card_le (S j)).trans (hs j).1, meanSlice_usesSites ν (hs j).2⟩, ?_⟩
  intro x
  have he : f = fun y => ∑ j, g j y := funext hf
  rw [he, meanSlice_sum]

private theorem cons_eq_of_head_unused {n : ℕ} {S : Finset (Fin (n + 1))}
    {f : (Fin (n + 1) → Z) → ℝ} (h : UsesSites S f) (h₀ : 0 ∉ S) (x : Fin n → Z) (z w : Z) :
    f (Fin.cons z x) = f (Fin.cons w x) := by
  apply h
  intro i hi
  cases i using Fin.cases with
  | zero => exact (h₀ hi).elim
  | succ i => simp

private theorem cons_sub_mean_hasSiteDegree (ν : ProbDist Z) {n d : ℕ}
    {f : (Fin (n + 1) → Z) → ℝ} (h : HasSiteDegree (d + 1) f) (z : Z) :
    HasSiteDegree d (fun x : Fin n → Z => f (Fin.cons z x) - meanSlice ν f x) := by
  obtain ⟨terms, S, g, hs, hf⟩ := h
  refine ⟨terms, fun i => if 0 ∈ S i then tailSites (S i) else ∅,
    fun i x => g i (Fin.cons z x) - meanSlice ν (g i) x, ?_, ?_⟩
  · intro i
    dsimp only []
    by_cases h₀ : 0 ∈ S i
    · rw [ite_eq_left h₀]
      constructor
      · have h' := tailSites_card_add_one_le h₀
        have hsi := (hs i).1
        omega
      · intro x y hxy
        exact congrArg₂ Sub.sub (((hs i).2.cons z) x y hxy) ((meanSlice_usesSites ν (hs i).2) x y hxy)
    · rw [ite_eq_right h₀]
      refine ⟨by simp, fun x y _ => ?_⟩
      have hCancel (u : Fin n → Z) : meanSlice ν (g i) u = g i (Fin.cons z u) := by
        unfold meanSlice
        have hc : ∀ w, g i (Fin.cons w u) = g i (Fin.cons z u) := fun w =>
          cons_eq_of_head_unused (hs i).2 h₀ u w z
        simp only [hc, ← sum_mul, ν.sum_one, one_mul]
      change (g i (Fin.cons z x) - meanSlice ν (g i) x) =
        g i (Fin.cons z y) - meanSlice ν (g i) y
      rw [hCancel x, hCancel y, sub_self, sub_self]
  · intro x
    have he : f = fun y => ∑ j, g j y := funext hf
    rw [he]
    change (∑ j, g j (Fin.cons z x)) - meanSlice ν (fun y => ∑ j, g j y) x =
      ∑ j, (g j (Fin.cons z x) - meanSlice ν (g j) x)
    rw [meanSlice_sum, sum_sub_distrib]

private theorem constant_of_siteDegree_zero {n : ℕ} {f : (Fin n → Z) → ℝ}
    (h : HasSiteDegree 0 f) (x y : Fin n → Z) : f x = f y := by
  obtain ⟨terms, S, g, hs, hf⟩ := h
  rw [hf x, hf y]
  refine sum_congr rfl fun i _ => (hs i).2 x y ?_
  have hEmpty : S i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hs i).1)
  intro j hj
  rw [hEmpty] at hj
  exact (notMem_empty _ hj).elim

end SiteDegree

private theorem productExpectation_const (ν : ProbDist Z) {n : ℕ} (c : ℝ) :
    productExpectation ν (fun _ : Fin n → Z => c) = c := by
  unfold productExpectation
  rw [← sum_mul, productWeight_total, one_mul]

private theorem norm_of_square (ν : ProbDist Z) {n : ℕ} (f : (Fin n → Z) → ℝ) :
    weightedNorm (productWeight ν) (fun x => f x ^ 2) =
      Real.sqrt (productExpectation ν (fun x => f x ^ 4)) := by
  unfold weightedNorm productExpectation
  congr 1
  exact sum_congr rfl fun _ _ => by ring

private theorem fourth_moment_of_constant (ν : ProbDist Z) {n d : ℕ}
    {f : (Fin n → Z) → ℝ} (c : ℝ) (h : ∀ x, f x = c) {C : ℝ} (hC : 1 ≤ C) :
    Real.sqrt (productExpectation ν (fun x => f x ^ 4)) ≤
      C ^ d * productExpectation ν (fun x => f x ^ 2) := by
  simp only [h, productExpectation_const, show c^4 = (c^2)^2 by ring,
    Real.sqrt_sq (sq_nonneg c)]
  have hp : 1 ≤ C^d := one_le_pow₀ hC
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (sq_nonneg c)

private theorem meanSlice_centered (ν : ProbDist Z) {n : ℕ}
    (f : (Fin (n + 1) → Z) → ℝ) (x : Fin n → Z) :
    ∑ z, ν.pmf z * (f (Fin.cons z x) - meanSlice ν f x) = 0 := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ν.sum_one, one_mul]
  exact sub_self _

private theorem meanSlice_variance (ν : ProbDist Z) {n : ℕ}
    (f : (Fin (n + 1) → Z) → ℝ) (x : Fin n → Z) :
    (∑ z, ν.pmf z * (f (Fin.cons z x))^2) =
      meanSlice ν f x ^ 2 +
        ∑ z, ν.pmf z * (f (Fin.cons z x) - meanSlice ν f x)^2 := by
  let a := meanSlice ν f x
  change _ = a^2 + ∑ z, ν.pmf z * (f (Fin.cons z x) - a)^2
  have h : (∑ z, ν.pmf z * (f (Fin.cons z x) - a)^2) =
      ∑ z, ((ν.pmf z * (f (Fin.cons z x))^2) - (2 * a) * (ν.pmf z * f (Fin.cons z x)) +
        ν.pmf z * a^2) := by
    exact sum_congr rfl fun _ _ => by ring
  rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ν.sum_one, one_mul]
  change _ = a^2 + (_ - (2 * a) * a + a^2)
  ring

private theorem productExpectation_variance_split (ν : ProbDist Z) {n : ℕ}
    (f : (Fin (n + 1) → Z) → ℝ) :
    productExpectation ν (fun x => f x^2) =
      productExpectation ν (fun x => meanSlice ν f x ^ 2) +
        ∑ z, ν.pmf z * productExpectation ν (fun x => (f (Fin.cons z x) - meanSlice ν f x)^2) := by
  rw [productExpectation_cons]
  simp_rw [meanSlice_variance ν f]
  unfold productExpectation
  simp_rw [mul_add, mul_sum]
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  ring

/-- Lemma 3, in moment form. The finite type is the support of the one-site
law, and `lower` can be its minimum positive atom mass. -/
theorem elementary_product_hypercontractivity (ν : ProbDist Z) {lower : ℝ}
    (hlower : 0 < lower) (hw : ∀ z, lower ≤ ν.pmf z) {n d : ℕ}
    (f : (Fin n → Z) → ℝ) (hf : HasSiteDegree d f) :
    Real.sqrt (productExpectation ν (fun x => f x ^ 4)) ≤
      productHypercontractiveConstant lower ^ d * productExpectation ν (fun x => f x ^ 2) := by
  classical
  let C := productHypercontractiveConstant lower
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 4).trans (hyperC_ge_four lower)
  induction n generalizing d with
  | zero =>
      let x₀ : Fin 0 → Z := Fin.elim0
      apply fourth_moment_of_constant ν (f x₀) _ hC
      intro x
      congr 1
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      cases d with
      | zero =>
          have hNon : Nonempty Z := by
            by_contra! h
            let _ : IsEmpty Z := h
            have hsum := ν.sum_one
            simp at hsum
          let x₀ : Fin (n + 1) → Z := fun _ => Classical.choice hNon
          exact fourth_moment_of_constant ν (f x₀) (fun x => constant_of_siteDegree_zero hf x x₀) hC
      | succ d =>
          let A := meanSlice ν f
          let D (z : Z) (x : Fin n → Z) := f (Fin.cons z x) - A x
          let V (x : Fin n → Z) := ∑ z, ν.pmf z * D z x ^ 2
          let w := productWeight (n := n) ν
          have hw₀ : ∀ x, 0 ≤ w x := productWeight_nonneg ν
          have hA := ih A (meanSlice_hasSiteDegree ν hf)
          have hD (z : Z) := ih (D z) (cons_sub_mean_hasSiteDegree ν hf z)
          have hSite (x : Fin n → Z) :
              (∑ z, ν.pmf z * f (Fin.cons z x)^4) ≤ (A x^2 + C * V x)^2 := by
            have hLocal := one_site_fourth_moment ν hlower hw (A x) (fun z => D z x)
              (meanSlice_centered ν f x)
            have he (z : Z) : A x + D z x = f (Fin.cons z x) := by dsimp [D]; ring
            simpa only [he] using hLocal
          have hF : Real.sqrt (productExpectation ν (fun x => f x^4)) ≤
              weightedNorm w (fun x => A x^2 + C * V x) := by
            rw [productExpectation_cons]
            unfold weightedNorm productExpectation
            exact Real.sqrt_le_sqrt (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hSite x) (hw₀ x)))
          have hV : weightedNorm w V ≤ ∑ z, ν.pmf z * Real.sqrt (productExpectation ν (fun x => D z x^4)) := by
            let F (z : Z) (x : Fin n → Z) := ν.pmf z * D z x^2
            have hVF : V = ∑ z, F z := by
              funext x
              rw [Finset.sum_apply]
            calc
              _ = weightedNorm w (∑ z, F z) := congrArg (weightedNorm w) hVF
              _ ≤ ∑ z, weightedNorm w (F z) := weightedNorm_sum w hw₀ univ F
              _ = _ := by
                apply sum_congr rfl
                intro z _
                exact (weightedNorm_mul w hw₀ (ν.pmf z) (ν.nonneg z) (fun x => D z x^2)).trans
                  (congrArg (ν.pmf z * ·) (norm_of_square ν (D z)))
          change _ ≤ C ^ (d + 1) * _
          calc
            _ ≤ weightedNorm w (fun x => A x^2 + C * V x) := hF
            _ ≤ Real.sqrt (productExpectation ν (fun x => A x^4)) + C * weightedNorm w V := by
              have ht := weightedNorm_add w hw₀ (fun x => A x^2) (fun x => C * V x)
              rw [norm_of_square, weightedNorm_mul w hw₀ C (by linarith only [hC]) V] at ht
              exact ht
            _ ≤ C^(d + 1) * productExpectation ν (fun x => A x^2) +
                C * ∑ z, ν.pmf z * (C^d * productExpectation ν (fun x => D z x^2)) := by
              have hs : (∑ z, ν.pmf z * Real.sqrt (productExpectation ν (fun x => D z x^4))) ≤
                  ∑ z, ν.pmf z * (C^d * productExpectation ν (fun x => D z x^2)) :=
                sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hD z) (ν.nonneg z)
              exact add_le_add hA (mul_le_mul_of_nonneg_left (hV.trans hs) (by linarith only [hC]))
            _ = _ := by
              rw [productExpectation_variance_split ν f]
              change _ = C ^ (d + 1) *
                (productExpectation ν (fun x => A x^2) + ∑ z, ν.pmf z * productExpectation ν (fun x => D z x^2))
              simp_rw [mul_left_comm (ν.pmf _), ← mul_sum]
              ring

/-- The positive support of the original one-site distribution. -/
abbrev PositiveAtoms (ν : ProbDist Z) := {x : Z // 0 < ν.pmf x}

noncomputable instance (ν : ProbDist Z) : Fintype (PositiveAtoms ν) := Fintype.ofFinite _

private theorem positiveAtoms_nonempty (ν : ProbDist Z) : Nonempty (PositiveAtoms ν) := by
  classical
  by_contra! h
  have hz : ∀ x, ν.pmf x = 0 := by
    intro x
    refine le_antisymm ?_ (ν.nonneg x)
    by_contra! hx
    exact (not_nonempty_iff.mpr h) ⟨⟨x, hx⟩⟩
  have hsum := ν.sum_one
  simp [hz] at hsum

/-- Restriction to positive atoms leaves the probabilities unchanged. -/
noncomputable def positiveAtomLaw (ν : ProbDist Z) : ProbDist (PositiveAtoms ν) where
  pmf z := ν.pmf z.val
  nonneg z := z.property.le
  sum_one := by
    classical
    calc
      _ = ∑ z ∈ univ.filter (fun z : Z => 0 < ν.pmf z), ν.pmf z :=
        (Finset.sum_subtype _ (fun z => by simp) _).symm
      _ = ∑ z : Z, ν.pmf z := by
        rw [sum_filter]
        apply sum_congr rfl
        intro z _
        split
        · rfl
        · exact (le_antisymm (not_lt.mp (by assumption : ¬ 0 < ν.pmf z)) (ν.nonneg z)).symm
      _ = 1 := ν.sum_one

private noncomputable def positiveAtomWeights (ν : ProbDist Z) : Finset ℝ := by
  classical
  exact univ.image (fun z : PositiveAtoms ν => ν.pmf z.val)

private theorem positiveAtomWeights_nonempty (ν : ProbDist Z) : (positiveAtomWeights ν).Nonempty := by
  classical
  obtain ⟨z⟩ := positiveAtoms_nonempty ν
  exact ⟨ν.pmf z.val, mem_image_of_mem _ (mem_univ z)⟩

/-- The minimum positive mass of a one-site atom. -/
noncomputable def minimumPositiveAtom (ν : ProbDist Z) : ℝ := by
  classical
  exact (positiveAtomWeights ν).min' (positiveAtomWeights_nonempty ν)

theorem minimumPositiveAtom_pos (ν : ProbDist Z) : 0 < minimumPositiveAtom ν := by
  classical
  have h := Finset.min'_mem (positiveAtomWeights ν) (positiveAtomWeights_nonempty ν)
  obtain ⟨z, _, hz⟩ := mem_image.mp h
  change 0 < (positiveAtomWeights ν).min' (positiveAtomWeights_nonempty ν)
  rw [← hz]
  exact z.property

theorem minimumPositiveAtom_le (ν : ProbDist Z) (z : PositiveAtoms ν) :
    minimumPositiveAtom ν ≤ (positiveAtomLaw ν).pmf z := by
  classical
  exact Finset.min'_le (positiveAtomWeights ν) _ (mem_image_of_mem _ (mem_univ z))

/-- Lemma 3 with its exact minimum-positive-mass constant and original
product law on the positive support, including one-site laws with null atoms. -/
theorem elementary_product_hypercontractivity_on_support (ν : ProbDist Z) {n d : ℕ}
    (f : (Fin n → PositiveAtoms ν) → ℝ) (hf : HasSiteDegree d f) :
    Real.sqrt (productExpectation (positiveAtomLaw ν) (fun x => f x ^ 4)) ≤
      productHypercontractiveConstant (minimumPositiveAtom ν) ^ d *
        productExpectation (positiveAtomLaw ν) (fun x => f x ^ 2) :=
  elementary_product_hypercontractivity (positiveAtomLaw ν) (minimumPositiveAtom_pos ν)
    (minimumPositiveAtom_le ν) f hf

run_cmd do
  for result in #[``one_site_fourth_moment, ``elementary_product_hypercontractivity,
      ``minimumPositiveAtom_pos, ``elementary_product_hypercontractivity_on_support] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
