import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Orthogonal product moments for the short-block converse

The constant and the centered coordinates at each site form an orthogonal family
under the output reference law. A multi-index of optional coordinates specifies
both the active sites and one coordinate at each active site. This representation
covers hybrid products of channels with distinct output alphabets.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.DmInterferenceChannelCapacitySupport

variable {ι S A : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [Fintype A]
variable {Y : ι → Type*}

/-- Add the constant component to the one-site coordinates. -/
def withConstant {D : Type*} (h : A → D → ℝ) : Option A → D → ℝ
  | none, _ => 1
  | some a, z => h a z

/-- Tensor moment of a possibly signed input weight. The weight need not factor over sites. -/
def productMoment (p : S → ℝ) (s : ι → A → S → ℝ) (a : ι → Option A) : ℝ :=
  ∑ x, p x * ∏ i, withConstant (s i) (a i) x

/-- A finite mixture of local output density products. -/
def productDensity (p : S → ℝ) (s : ι → A → S → ℝ) (h : ∀ i, A → Y i → ℝ)
    (y : ∀ i, Y i) : ℝ :=
  ∑ x, p x * ∏ i, (1 + ∑ a, s i a x * h i a (y i))

theorem productDensity_eq_sum (p : S → ℝ) (s : ι → A → S → ℝ)
    (h : ∀ i, A → Y i → ℝ) (y : ∀ i, Y i) :
    productDensity p s h y =
      ∑ a : ι → Option A, productMoment p s a * ∏ i, withConstant (h i) (a i) (y i) := by
  have hsite (i : ι) (x : S) :
      (1 + ∑ a, s i a x * h i a (y i)) =
        ∑ a : Option A, withConstant (s i) a x * withConstant (h i) a (y i) := by
    simp [Fintype.sum_option, withConstant]
  unfold productDensity productMoment
  simp_rw [hsite, Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib, mul_assoc]

omit [Fintype A] in
/-- The constant has squared norm one and is orthogonal to all centered coordinates. -/
theorem withConstant_gram {D : Type*} [Fintype D] [DecidableEq A]
    (v : D → ℝ) (h : A → D → ℝ) (σ : ℝ)
    (hv : ∑ z, v z = 1)
    (hm : ∀ a, ∑ z, v z * h a z = 0)
    (hc : ∀ a b, ∑ z, v z * (h a z * h b z) = if a = b then σ else 0)
    (a b : Option A) :
    (∑ z, v z * (withConstant h a z * withConstant h b z)) =
      if a = b then a.elim 1 (fun _ => σ) else 0 := by
  cases a <;> cases b <;> simp [withConstant, hv, hm, hc]

variable [∀ i, Fintype (Y i)]

omit [Fintype A] in
/-- A diagonal Gram matrix at each site gives a diagonal Gram matrix on the product. -/
theorem product_gram [DecidableEq A]
    (v : ∀ i, Y i → ℝ) (h : ∀ i, Option A → Y i → ℝ) (d : ι → Option A → ℝ)
    (hg : ∀ i a b, ∑ z, v i z * (h i a z * h i b z) = if a = b then d i a else 0)
    (a b : ι → Option A) :
    (∑ y : ∀ i, Y i,
      (∏ i, v i (y i)) * ((∏ i, h i (a i) (y i)) * ∏ i, h i (b i) (y i))) =
      if a = b then ∏ i, d i (a i) else 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i z => v i z * (h i (a i) z * h i (b i) z))]
  simp_rw [hg]
  by_cases hab : a = b
  · subst b
    simp
  · rw [ite_eq_right hab]
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (fun he => hab (funext he))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Exact squared distance between two expansions in the same product coordinates. -/
theorem product_sum_dist_sq [DecidableEq A]
    (v : ∀ i, Y i → ℝ) (h : ∀ i, Option A → Y i → ℝ) (d : ι → Option A → ℝ)
    (hg : ∀ i a b, ∑ z, v i z * (h i a z * h i b z) = if a = b then d i a else 0)
    (c₁ c₂ : (ι → Option A) → ℝ) :
    (∑ y : ∀ i, Y i, (∏ i, v i (y i)) *
        ((∑ a, c₁ a * ∏ i, h i (a i) (y i)) -
         (∑ a, c₂ a * ∏ i, h i (a i) (y i))) ^ 2) =
      ∑ a, (c₁ a - c₂ a) ^ 2 * ∏ i, d i (a i) := by
  let c := fun a => c₁ a - c₂ a
  have hdiff (y : ∀ i, Y i) :
      (∑ a, c₁ a * ∏ i, h i (a i) (y i)) - (∑ a, c₂ a * ∏ i, h i (a i) (y i)) =
        ∑ a, c a * ∏ i, h i (a i) (y i) := by
    simp [c, sub_mul, Finset.sum_sub_distrib]
  let w := fun y : ∀ i, Y i => ∏ i, v i (y i)
  let H := fun (a : ι → Option A) (y : ∀ i, Y i) => ∏ i, h i (a i) (y i)
  simp_rw [hdiff]
  change (∑ y, w y * (∑ a, c a * H a y) ^ 2) = _
  calc
    _ = ∑ y, ∑ a, ∑ b, (c a * c b) * (w y * (H a y * H b y)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [pow_two, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a, c a ^ 2 * ∏ i, d i (a i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      calc
        _ = ∑ b : ι → Option A, (c a * c b) * (if a = b then ∏ i, d i (a i) else 0) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum, product_gram v h d hg a b]
        _ = _ := by
          rw [Finset.sum_eq_single a]
          · simp [pow_two]
          · intro b _ hb
            simp [Ne.symm hb]
          · simp

/-- The squared distance of two mixtures is determined by their input moment differences. -/
theorem productDensity_dist_sq [DecidableEq A]
    (v : ∀ i, Y i → ℝ) (h : ∀ i, A → Y i → ℝ) (σ : ι → ℝ)
    (hv : ∀ i, ∑ z, v i z = 1)
    (hm : ∀ i a, ∑ z, v i z * h i a z = 0)
    (hc : ∀ i a b, ∑ z, v i z * (h i a z * h i b z) = if a = b then σ i else 0)
    (s : ι → A → S → ℝ) (p₁ p₂ : S → ℝ) :
    (∑ y : ∀ i, Y i, (∏ i, v i (y i)) *
        (productDensity p₁ s h y - productDensity p₂ s h y) ^ 2) =
      ∑ a : ι → Option A, (productMoment p₁ s a - productMoment p₂ s a) ^ 2 *
        ∏ i, (a i).elim 1 (fun _ => σ i) := by
  simp_rw [productDensity_eq_sum]
  exact product_sum_dist_sq v (fun i => withConstant (h i))
    (fun i a => a.elim 1 (fun _ => σ i))
    (fun i => withConstant_gram (v i) (h i) (σ i) (hv i) (hm i) (hc i)) _ _

/-- Lower bound for the integrated square of a posterior mean of a scalar input feature.

Here the index type runs over the observed sites. For a feature on the omitted
site, its value multiplies the input weights in the numerator. The coefficient
sum gives the contraction-free expression before division by the marginal density.
-/
theorem posteriorEnergy_ge [DecidableEq A]
    (v : ∀ i, Y i → ℝ) (h : ∀ i, A → Y i → ℝ) (σ : ι → ℝ)
    (hv : ∀ i, ∑ z, v i z = 1)
    (hm : ∀ i a, ∑ z, v i z * h i a z = 0)
    (hc : ∀ i a b, ∑ z, v i z * (h i a z * h i b z) = if a = b then σ i else 0)
    (hv_nonneg : ∀ i z, 0 ≤ v i z)
    (p g : S → ℝ) (s : ι → A → S → ℝ) (C : ℝ)
    (hpos : ∀ y, 0 < productDensity p s h y)
    (hbound : ∀ y, productDensity p s h y ≤ C) :
    (∑ a : ι → Option A, productMoment (fun x => p x * g x) s a ^ 2 *
        ∏ i, (a i).elim 1 (fun _ => σ i)) / C ≤
      ∑ y : ∀ i, Y i, (∏ i, v i (y i)) *
        productDensity (fun x => p x * g x) s h y ^ 2 / productDensity p s h y := by
  have hzero_density (y : ∀ i, Y i) : productDensity (fun _ => 0 : S → ℝ) s h y = 0 := by
    simp [productDensity]
  have hzero_moment (a : ι → Option A) : productMoment (fun _ => 0 : S → ℝ) s a = 0 := by
    simp [productMoment]
  have hnorm := productDensity_dist_sq v h σ hv hm hc s (fun x => p x * g x) (fun _ => 0)
  simp only [hzero_density, hzero_moment, sub_zero] at hnorm
  simp only [← hnorm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  simpa only [div_eq_mul_inv] using div_le_div_of_nonneg_left
    (mul_nonneg (Finset.prod_nonneg fun i _ => hv_nonneg i (y i)) (sq_nonneg _))
    (hpos y) (hbound y)

run_cmd do
  for result in #[``withConstant,
      ``productMoment,
      ``productDensity,
      ``withConstant_gram,
      ``productDensity_eq_sum,
      ``product_gram,
      ``product_sum_dist_sq,
      ``productDensity_dist_sq,
      ``posteriorEnergy_ge] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.DmInterferenceChannelCapacitySupport
