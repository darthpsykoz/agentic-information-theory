import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityLabelLaw
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityDepth

/-! Actual dyadic block indexing and the label-entropy refinement. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The zero-based index of a child in the next dyadic partition. -/
def regularityChildIndex {d r : ℕ} (i : Fin (2^d)) (j : Fin (2^r)) : Fin (2^(d+r)) :=
  Fin.cast (pow_add (2 : ℕ) d r).symm (finProdFinEquiv (i,j))

/-- The actual left endpoint of a depth block in the padded word of length `2^T`. -/
def regularityBlockStart (T d : ℕ) (i : Fin (2^d)) : ℤ := ((i.val * 2^(T-d) : ℕ) : ℤ)

/-- The width of a parent equals the number of children times their width. -/
theorem regularityWidth_split {T d r : ℕ} (h : d+r≤T) :
    (2^(T-d) : ℕ) = 2^r * 2^(T-(d+r)) := by
  rw [← pow_add]
  congr 1
  omega

/-- The global indexing and the local half-open child ranges coincide. -/
theorem regularityBlockStart_child {T d r : ℕ} (h : d+r≤T)
    (i : Fin (2^d)) (j : Fin (2^r)) :
    regularityBlockStart T (d+r) (regularityChildIndex i j) =
      regularityBlockStart T d i + ((j.val*2^(T-(d+r)) : ℕ) : ℤ) := by
  rw [regularityBlockStart,regularityBlockStart,regularityWidth_split h]
  change (((j.val+(2^r : ℕ)*i.val)*2^(T-(d+r)) : ℕ) : ℤ) = _
  push_cast
  ring

/-- The actual conditional label law given membership in a dyadic block. -/
noncomputable def regularityDyadicLabelLaw {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L : ℕ} (hL : ∀ j, (cfg j).last ≤ L)
    (T d : ℕ) (i : Fin (2^d)) : ProbDist (J → Fin (L+2)) :=
  regularityIntervalLabelLaw g cfg hL (len:=2^(T-d)) (by positivity) (regularityBlockStart T d i)

/-- Parent and child laws for the actual same global translated label vector. -/
theorem regularityDyadicLabelLaw_refine {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L T d r : ℕ} (hL : ∀ j, (cfg j).last ≤ L)
    (h : d+r≤T) (i : Fin (2^d)) :
    regularityDyadicLabelLaw g cfg hL T d i =
      dyadicLawMean (m:=2^r) (by positivity) (fun j =>
        regularityDyadicLabelLaw g cfg hL T (d+r) (regularityChildIndex i j)) := by
  unfold regularityDyadicLabelLaw
  simp only [regularityBlockStart_child h]
  have hwidth := regularityWidth_split h
  have hh := regularityIntervalLabelLaw_refine g cfg hL
    (m:=2^r) (n:=2^(T-(d+r))) (by positivity) (by positivity) (regularityBlockStart T d i)
  simpa only [← hwidth] using hh

/-- Reindex the sum over the finer partition by parent and child. -/
theorem regularity_sum_children {d r : ℕ} (f : Fin (2^(d+r)) → ℝ) :
    (∑ i : Fin (2^d), ∑ j : Fin (2^r), f (regularityChildIndex i j)) = ∑ k, f k := by
  let e : Fin (2^d) × Fin (2^r) ≃ Fin (2^(d+r)) :=
    finProdFinEquiv.trans (finCongr (pow_add (2 : ℕ) d r).symm)
  calc
    _ = ∑ p : Fin (2^d) × Fin (2^r), f (e p) := (Fintype.sum_prod_type (fun p => f (e p))).symm
    _ = _ := Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Conditional entropy given the parent block, under the uniform padded
position and the actual independent translated pairing label samples. -/
noncomputable def regularityConditionalLabelEntropy {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L : ℕ} (hL : ∀ j, (cfg j).last ≤ L)
    (T d : ℕ) : ℝ :=
  (∑ i : Fin (2^d), shannonEntropy (regularityDyadicLabelLaw g cfg hL T d i))/(2 : ℝ)^d

/-- The drop in this actual conditional entropy is the average over parent
blocks of the exact child-to-parent KL mean. -/
theorem regularityConditionalLabelEntropy_drop {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L T d r : ℕ} (hL : ∀ j, (cfg j).last ≤ L)
    (h : d+r≤T) :
    regularityConditionalLabelEntropy g cfg hL T d - regularityConditionalLabelEntropy g cfg hL T (d+r) =
      (∑ i : Fin (2^d), (∑ j : Fin (2^r),
        klDivergence (regularityDyadicLabelLaw g cfg hL T (d+r) (regularityChildIndex i j))
          (regularityDyadicLabelLaw g cfg hL T d i))/(2 : ℝ)^r)/(2 : ℝ)^d := by
  let H := fun d (i : Fin (2^d)) => shannonEntropy (regularityDyadicLabelLaw g cfg hL T d i)
  have hh : (∑ k : Fin (2^(d+r)), H (d+r) k)/(2 : ℝ)^(d+r) =
      (∑ i : Fin (2^d), (∑ j : Fin (2^r), H (d+r) (regularityChildIndex i j))/(2 : ℝ)^r)/(2 : ℝ)^d := by
    rw [← regularity_sum_children (H (d+r)),← Finset.sum_div,div_div,pow_add,mul_comm ((2 : ℝ)^r)]
  change (∑ i, H d i)/(2 : ℝ)^d - (∑ k, H (d+r) k)/(2 : ℝ)^(d+r) = _
  rw [hh,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [H]
  rw [regularityDyadicLabelLaw_refine g cfg hL h i]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using dyadic_entropy_drop_eq (m:=2^r) (by positivity)
    (fun j => regularityDyadicLabelLaw g cfg hL T (d+r) (regularityChildIndex i j))

/-- Exact zero count of a parent in terms of its complete, disjoint children. -/
theorem regularityGapCount_refine (g : ℤ → ℕ) (left : ℤ) (m n : ℕ) :
    gapCount g left (m*n) = ∑ i : Fin m, gapCount g (left+((i.val*n : ℕ) : ℤ)) n := by
  simp only [gapCount,← Fin.sum_univ_eq_sum_range]
  let f (p : Fin m × Fin n) := g (left+((p.1.val*n : ℕ) : ℤ)+(p.2.val : ℤ))
  calc
    _ = ∑ p : Fin m × Fin n, f p := by
      symm
      apply Fintype.sum_equiv (finProdFinEquiv : Fin m × Fin n ≃ Fin (m*n))
      intro x
      change g (left+((x.1.val*n : ℕ) : ℤ)+(x.2.val : ℤ)) = g (left+((x.2.val+n*x.1.val : ℕ) : ℤ))
      congr 1
      push_cast
      ring
    _ = _ := Fintype.sum_prod_type f

/-- The actual unit-gap density of a padded block. -/
noncomputable def regularityDyadicDensity (g : ℤ → ℕ) (T d : ℕ) (i : Fin (2^d)) : ℝ :=
  (gapCount g (regularityBlockStart T d i) (2^(T-d)) : ℝ)/((2^(T-d) : ℕ) : ℝ)

theorem regularityDyadicDensity_nonneg (g : ℤ → ℕ) (T d : ℕ) (i : Fin (2^d)) :
    0 ≤ regularityDyadicDensity g T d i := by unfold regularityDyadicDensity; positivity

/-- The actual parent density is the mean of the actual child densities. -/
theorem regularityDyadicDensity_refine (g : ℤ → ℕ) {T d r : ℕ} (h : d+r≤T) (i : Fin (2^d)) :
    regularityDyadicDensity g T d i =
      meanDensity (fun j : Fin (2^r) => regularityDyadicDensity g T (d+r) (regularityChildIndex i j)) := by
  unfold regularityDyadicDensity meanDensity
  simp only [regularityBlockStart_child h]
  rw [regularityWidth_split h,regularityGapCount_refine,Nat.cast_sum,Nat.cast_mul,← Finset.sum_div,div_div]
  ring

/-- The paper's density potential averaged over all actual depth blocks. -/
noncomputable def regularityDyadicDensityPotential (g : ℤ → ℕ) (T d : ℕ) : ℝ :=
  meanDensity (fun i : Fin (2^d) => Real.sqrt (regularityDyadicDensity g T d i))

/-- The global square-root potential drops by the mean local density charges. -/
theorem regularityDyadicDensityPotential_drop (g : ℤ → ℕ) {T d r : ℕ} (h : d+r≤T) :
    regularityDyadicDensityPotential g T d - regularityDyadicDensityPotential g T (d+r) =
      (∑ i : Fin (2^d), densityPotentialDrop (fun j : Fin (2^r) =>
        regularityDyadicDensity g T (d+r) (regularityChildIndex i j)))/((2^d : ℕ) : ℝ) := by
  let f (d : ℕ) (i : Fin (2^d)) := Real.sqrt (regularityDyadicDensity g T d i)
  have hR : (∑ k, f (d+r) k)/((2^(d+r) : ℕ) : ℝ) =
      (∑ i : Fin (2^d), (∑ j : Fin (2^r), f (d+r) (regularityChildIndex i j))/((2^r : ℕ) : ℝ))/((2^d : ℕ) : ℝ) := by
    rw [← regularity_sum_children (f (d+r)),← Finset.sum_div,div_div,pow_add,Nat.cast_mul,mul_comm (((2 : ℕ)^r : ℕ) : ℝ)]
  change (∑ i, f d i)/((2^d : ℕ) : ℝ)-(∑ k, f (d+r) k)/((2^(d+r) : ℕ) : ℝ) = _
  rw [hR,← sub_div,← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    dsimp only [f]
    rw [regularityDyadicDensity_refine g h i]
    rfl

/-- The actual label entropy is nonincreasing between any admissible dyadic
levels, with no threshold on the difference in depths. -/
theorem regularityConditionalLabelEntropy_antitone {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L T a b : ℕ}
    (hL : ∀ j, (cfg j).last ≤ L) (hab : a≤b) (hb : b≤T) :
    regularityConditionalLabelEntropy g cfg hL T b ≤ regularityConditionalLabelEntropy g cfg hL T a := by
  let r := b-a
  have he : a+r=b := by dsimp only [r]; omega
  have h := regularityConditionalLabelEntropy_drop g cfg hL (d:=a) (r:=r) (he.symm ▸ hb)
  have hnon : 0 ≤ (∑ i : Fin (2^a), (∑ j : Fin (2^r),
        klDivergence (regularityDyadicLabelLaw g cfg hL T (a+r) (regularityChildIndex i j))
          (regularityDyadicLabelLaw g cfg hL T a i))/(2 : ℝ)^r)/(2 : ℝ)^a := by
    apply div_nonneg _ (by positivity)
    refine Finset.sum_nonneg fun i _ => div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity)
    apply klDivergence_nonneg
    rw [regularityDyadicLabelLaw_refine g cfg hL (he.symm ▸ hb) i]
    exact dyadicLawMean_absCont _ _ _
  rw [← h,he] at hnon
  exact sub_nonneg.mp hnon

/-- The actual square-root density potential is nonincreasing over any
admissible dyadic refinement. -/
theorem regularityDyadicDensityPotential_antitone (g : ℤ → ℕ) {T a b : ℕ} (hab : a≤b) (hb : b≤T) :
    regularityDyadicDensityPotential g T b ≤ regularityDyadicDensityPotential g T a := by
  let r := b-a
  have he : a+r=b := by dsimp only [r]; omega
  have h := regularityDyadicDensityPotential_drop g (d:=a) (r:=r) (he.symm ▸ hb)
  have hnon : 0 ≤ (∑ i : Fin (2^a), densityPotentialDrop (fun j : Fin (2^r) =>
      regularityDyadicDensity g T (a+r) (regularityChildIndex i j)))/((2^a : ℕ) : ℝ) := by
    refine div_nonneg (Finset.sum_nonneg fun i _ => ?_) (by positivity)
    exact densityPotentialDrop_nonneg (by positivity) _ fun j => regularityDyadicDensity_nonneg g T (a+r) _
  rw [← h,he] at hnon
  exact sub_nonneg.mp hnon

/-- When the padded array has at most one zero per unit on average, the
square-root density potential starts at most one. -/
theorem regularityDyadicDensityPotential_le_one (g : ℤ → ℕ) {T d : ℕ}
    (h : gapCount g 0 (2^T) ≤ 2^T) (hd : d ≤ T) : regularityDyadicDensityPotential g T d ≤ 1 := by
  have hp := regularityDyadicDensityPotential_antitone g (Nat.zero_le d) hd
  have hD : regularityDyadicDensityPotential g T 0 ≤ 1 := by
    change (∑ i : Fin 1, Real.sqrt (regularityDyadicDensity g T 0 i))/(1 : ℝ) ≤ 1
    simp only [Fin.sum_univ_one,div_one,regularityDyadicDensity,regularityBlockStart,Fin.val_zero,
      zero_mul,Nat.cast_zero,Nat.sub_zero]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by norm_num,?_⟩
    rw [one_pow]
    apply (div_le_one (show (0 : ℝ) < ((2^T : ℕ) : ℝ) by positivity)).mpr
    exact_mod_cast h
  exact hp.trans hD

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
