import InfoTheory.Core.Entropy
import Mathlib.Tactic

/-! Finite likelihood-simplex splits, including zero-mass coordinates. -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset InfoTheory

variable {X Y U : Type*} [Fintype X] [Fintype Y] [Fintype U]

/-- The unnormalized table (u_s) in likelihood coordinates. -/
noncomputable def likelihoodTable (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (x : X) (y : Y) : ℝ := P.pmf (x,y) * a.pmf x * b.pmf y

/-- The reference mass of a message when the first terminal uses kernel (K). -/
noncomputable def splitWeight (a : ProbDist X) (K : X → ProbDist U) (m : U) : ℝ :=
  ∑ x, a.pmf x * (K x).pmf m

theorem splitWeight_nonneg (a : ProbDist X) (K : X → ProbDist U) (m : U) :
    0 ≤ splitWeight a K m :=
  sum_nonneg fun x _ => mul_nonneg (a.nonneg x) ((K x).nonneg m)

theorem splitWeight_sum_one (a : ProbDist X) (K : X → ProbDist U) :
    ∑ m, splitWeight a K m = 1 := by
  simp only [splitWeight]
  rw [sum_comm]
  simp_rw [← mul_sum, ProbDist.sum_one, mul_one]
  exact a.sum_one

/-- Posterior of the speaking terminal at a positive-mass child. Zero-mass children
may use any simplex point, so this definition uses the parent law there. -/
noncomputable def splitPosterior (a : ProbDist X) (K : X → ProbDist U) (m : U) : ProbDist X :=
  if h : 0 < splitWeight a K m then
    { pmf := fun x => a.pmf x * (K x).pmf m / splitWeight a K m
      nonneg := fun x => div_nonneg (mul_nonneg (a.nonneg x) ((K x).nonneg m)) h.le
      sum_one := by
        rw [← sum_div]
        exact div_self h.ne' }
  else a

theorem splitPosterior_joint (a : ProbDist X) (K : X → ProbDist U) (m : U) (x : X) :
    splitWeight a K m * (splitPosterior a K m).pmf x = a.pmf x * (K x).pmf m := by
  by_cases h : 0 < splitWeight a K m
  · rw [splitPosterior, dite_eq_left h]
    dsimp
    field_simp [h.ne']
  · have hz : splitWeight a K m = 0 := le_antisymm (le_of_not_gt h) (splitWeight_nonneg a K m)
    rw [hz, zero_mul]
    have hb : a.pmf x * (K x).pmf m ≤ splitWeight a K m :=
      single_le_sum (f := fun z => a.pmf z * (K z).pmf m)
        (fun z _ => mul_nonneg (a.nonneg z) ((K z).nonneg m)) (mem_univ x)
    linarith [mul_nonneg (a.nonneg x) ((K x).nonneg m)]

/-- A normalized first-terminal message kernel splits exactly the first simplex factor. -/
theorem splitPosterior_barycenter (a : ProbDist X) (K : X → ProbDist U) (x : X) :
    ∑ m, splitWeight a K m * (splitPosterior a K m).pmf x = a.pmf x := by
  simp_rw [splitPosterior_joint, ← mul_sum, ProbDist.sum_one, mul_one]

/-- Every finite convex split is implemented by a stochastic message kernel. At a zero
parent coordinate it uses the split weights themselves, as in the manuscript. -/
noncomputable def kernelOfSplit (a : ProbDist X) (v : ProbDist U) (child : U → ProbDist X)
    (h : ∀ x, ∑ m, v.pmf m * (child m).pmf x = a.pmf x) (x : X) : ProbDist U :=
  if hx : 0 < a.pmf x then
    { pmf := fun m => v.pmf m * (child m).pmf x / a.pmf x
      nonneg := fun m => div_nonneg (mul_nonneg (v.nonneg m) ((child m).nonneg x)) hx.le
      sum_one := by rw [← sum_div, h x, div_self hx.ne'] }
  else v

theorem kernelOfSplit_joint (a : ProbDist X) (v : ProbDist U) (child : U → ProbDist X)
    (h : ∀ x, ∑ m, v.pmf m * (child m).pmf x = a.pmf x) (x : X) (m : U) :
    a.pmf x * (kernelOfSplit a v child h x).pmf m = v.pmf m * (child m).pmf x := by
  by_cases hx : 0 < a.pmf x
  · rw [kernelOfSplit, dite_eq_left hx]
    dsimp
    field_simp [hx.ne']
  · have hz : a.pmf x = 0 := le_antisymm (le_of_not_gt hx) (a.nonneg x)
    rw [hz, zero_mul]
    have hl : v.pmf m * (child m).pmf x ≤ a.pmf x := by
      rw [← h x]
      exact single_le_sum (f := fun u => v.pmf u * (child u).pmf x)
        (fun u _ => mul_nonneg (v.nonneg u) ((child u).nonneg x)) (mem_univ m)
    linarith [mul_nonneg (v.nonneg m) ((child m).nonneg x)]

theorem kernelOfSplit_weight (a : ProbDist X) (v : ProbDist U) (child : U → ProbDist X)
    (h : ∀ x, ∑ m, v.pmf m * (child m).pmf x = a.pmf x) (m : U) :
    splitWeight a (kernelOfSplit a v child h) m = v.pmf m := by
  simp only [splitWeight, kernelOfSplit_joint]
  rw [← mul_sum, (child m).sum_one, mul_one]

/-- Exact likelihood table update, including when the true or reference mass is zero. -/
theorem likelihoodTable_split (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (K : X → ProbDist U) (m : U) (x : X) (y : Y) :
    splitWeight a K m * likelihoodTable P (splitPosterior a K m) b x y =
      likelihoodTable P a b x y * (K x).pmf m := by
  unfold likelihoodTable
  calc
    _ = P.pmf (x,y) * (splitWeight a K m * (splitPosterior a K m).pmf x) * b.pmf y := by ring
    _ = _ := by rw [splitPosterior_joint]; ring

/-- True joint table when running a kernel implementing the specified convex split. -/
theorem likelihoodTable_ofSplit (P : ProbDist (X × Y)) (a : ProbDist X) (b : ProbDist Y)
    (v : ProbDist U) (child : U → ProbDist X)
    (h : ∀ x, ∑ m, v.pmf m * (child m).pmf x = a.pmf x) (m : U) (x : X) (y : Y) :
    likelihoodTable P a b x y * (kernelOfSplit a v child h x).pmf m =
      v.pmf m * likelihoodTable P (child m) b x y := by
  unfold likelihoodTable
  calc
    _ = P.pmf (x,y) * (a.pmf x * (kernelOfSplit a v child h x).pmf m) * b.pmf y := by ring
    _ = _ := by rw [kernelOfSplit_joint]; ring

private theorem pmf_le_unit {Z : Type*} [Fintype Z] (p : ProbDist Z) (z : Z) : p.pmf z ≤ 1 := by
  rw [← p.sum_one]
  exact single_le_sum (fun t _ => p.nonneg t) (mem_univ z)

/-- The likelihood table has the L¹ modulus used before the entropy argument in Lemma 1. -/
theorem likelihoodTable_l1_modulus (P : ProbDist (X × Y)) (a a' : ProbDist X)
    (b b' : ProbDist Y) {v : ℝ} (hv : 0 ≤ v)
    (ha : ∀ x, |a.pmf x - a'.pmf x| ≤ v) (hb : ∀ y, |b.pmf y - b'.pmf y| ≤ v) :
    ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| ≤
      min 1 (2*v) := by
  have hsum (B : ℝ)
      (hpt : ∀ x y, |a.pmf x * b.pmf y - a'.pmf x * b'.pmf y| ≤ B) :
      ∑ z : X × Y, |likelihoodTable P a b z.1 z.2 - likelihoodTable P a' b' z.1 z.2| ≤ B := by
    calc
      _ ≤ ∑ z : X × Y, P.pmf z * B := by
        apply sum_le_sum
        intro z _
        obtain ⟨x,y⟩ := z
        unfold likelihoodTable
        rw [show P.pmf (x,y)*a.pmf x*b.pmf y - P.pmf (x,y)*a'.pmf x*b'.pmf y =
          P.pmf (x,y) * (a.pmf x*b.pmf y - a'.pmf x*b'.pmf y) by ring, abs_mul,
          abs_of_nonneg (P.nonneg (x,y))]
        exact mul_le_mul_of_nonneg_left (hpt x y) (P.nonneg _)
      _ = B := by rw [← sum_mul, P.sum_one, one_mul]
  apply le_min
  · apply hsum
    intro x y
    have hl : a.pmf x * b.pmf y ≤ 1 := by
      simpa using mul_le_mul (pmf_le_unit a x) (pmf_le_unit b y) (b.nonneg y) zero_le_one
    have hr : a'.pmf x * b'.pmf y ≤ 1 := by
      simpa using mul_le_mul (pmf_le_unit a' x) (pmf_le_unit b' y) (b'.nonneg y) zero_le_one
    exact abs_le.mpr ⟨by linarith [mul_nonneg (a.nonneg x) (b.nonneg y)],
      by linarith [mul_nonneg (a'.nonneg x) (b'.nonneg y)]⟩
  · apply hsum
    intro x y
    calc
      _ = |(a.pmf x-a'.pmf x)*b.pmf y + a'.pmf x*(b.pmf y-b'.pmf y)| := by congr 1; ring
      _ ≤ |a.pmf x-a'.pmf x| *b.pmf y + a'.pmf x*|b.pmf y-b'.pmf y| := by
        simpa only [abs_mul, abs_of_nonneg (b.nonneg y), abs_of_nonneg (a'.nonneg x)] using
          abs_add_le ((a.pmf x-a'.pmf x)*b.pmf y) (a'.pmf x*(b.pmf y-b'.pmf y))
      _ ≤ 2*v := by
        have hx := mul_le_mul (ha x) (pmf_le_unit b y) (b.nonneg y) hv
        have hy := mul_le_mul (pmf_le_unit a' x) (hb y) (abs_nonneg _) zero_le_one
        linarith

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
