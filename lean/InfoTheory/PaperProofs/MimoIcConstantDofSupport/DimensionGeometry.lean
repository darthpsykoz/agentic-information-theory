import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionCollision
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Real

/-! Euclidean mesh geometry for the exact-dimensionality estimate. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Set Finset MeasureTheory
open scoped ENNReal

/-- Euclidean open balls in the real coordinate model used by the
manuscript's lattice floor. -/
noncomputable def dimensionBall {n : ℕ} (x : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {y | realCoordinateDistance y x < r}

private theorem coordinateDistance_euclidean {n : ℕ} (x y : Fin n → ℝ) :
    realCoordinateDistance x y =
      dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.dist_eq]
  simp [realCoordinateDistance, Real.dist_eq, sq_abs]

private theorem coordinateDistance_triangle {n : ℕ} (x y z : Fin n → ℝ) :
    realCoordinateDistance x z ≤ realCoordinateDistance x y + realCoordinateDistance y z := by
  simp only [coordinateDistance_euclidean]
  exact dist_triangle _ _ _

private theorem coordinateDistance_comm {n : ℕ} (x y : Fin n → ℝ) :
    realCoordinateDistance x y = realCoordinateDistance y x := by
  simp only [coordinateDistance_euclidean,dist_comm]

theorem dimensionBall_measurable {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    MeasurableSet (dimensionBall x r) := by
  have hc : Continuous (fun y => realCoordinateDistance y x) := by
    unfold realCoordinateDistance
    fun_prop
  exact measurableSet_lt hc.measurable measurable_const

theorem dimensionBall_mass_measurable {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] (r : ℝ) : Measurable (fun x => μ (dimensionBall x r)) := by
  let A : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {z | realCoordinateDistance z.2 z.1 < r}
  have hf : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => realCoordinateDistance z.2 z.1) := by
    unfold realCoordinateDistance
    fun_prop
  have hA : MeasurableSet A := measurableSet_lt hf.measurable measurable_const
  exact measurable_measure_prodMk_left (ν := μ) hA

private theorem coordinate_abs_sub_le_distance {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    |x i-y i| ≤ realCoordinateDistance x y := by
  unfold realCoordinateDistance
  have hn : 0 ≤ ∑ j, (x j-y j)^2 := sum_nonneg (fun j _ => sq_nonneg _)
  have hi : (x i-y i)^2 ≤ ∑ j, (x j-y j)^2 :=
    single_le_sum (f := fun j => (x j-y j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  exact (Real.le_sqrt (abs_nonneg _) hn).2 (by rwa [sq_abs])

private def meshColor {n : ℕ} (z : Fin n → ℤ) : Fin n → Fin 3 :=
  fun i => ⟨(z i % 3).toNat, by
    have h₁ := Int.emod_nonneg (z i) (by norm_num : (3 : ℤ) ≠ 0)
    have h₂ := Int.emod_lt_of_pos (z i) (by norm_num : (0 : ℤ) < 3)
    omega⟩

private theorem three_le_abs_of_same_color {n : ℕ} {z w : Fin n → ℤ} (h : meshColor z = meshColor w)
    (i : Fin n) (hne : z i ≠ w i) :
    (3 : ℝ) ≤ |(z i : ℝ)-w i| := by
  have hm := congrArg Fin.val (congrFun h i)
  change (z i%3).toNat = (w i%3).toNat at hm
  have hz := Int.emod_nonneg (z i) (by norm_num : (3 : ℤ) ≠ 0)
  have hw := Int.emod_nonneg (w i) (by norm_num : (3 : ℤ) ≠ 0)
  have hmod : z i%3 = w i%3 := by omega
  have hd : z i-w i = 3*(z i/3-w i/3) := by omega
  have hdiff : z i/3-w i/3 ≠ 0 := by
    intro he
    apply hne
    omega
  have hlarge : (3 : ℤ) ≤ |z i-w i| := by
    rw [hd,abs_mul,abs_of_nonneg (show (0 : ℤ) ≤ 3 by norm_num)]
    have h := abs_pos.mpr hdiff
    omega
  exact_mod_cast hlarge

private theorem meshColor_separation {n : ℕ} {scale : ℝ} (hscale : 0 < scale)
    {x y : Fin n → ℝ} (hne : latticeFloor scale x ≠ latticeFloor scale y)
    (h : meshColor (latticeFloor scale x) = meshColor (latticeFloor scale y)) :
    2/scale ≤ realCoordinateDistance x y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hd := three_le_abs_of_same_color h i hi
  have hf := floor_difference_le (scale*x i) (scale*y i)
  change 3 ≤ |(⌊scale*x i⌋ : ℝ)-⌊scale*y i⌋| at hd
  have hxy : 2 ≤ scale*|x i-y i| := by
    rw [← mul_sub,abs_mul,abs_of_pos hscale] at hf
    linarith only [hd,hf]
  exact ((div_le_iff₀ hscale).mpr (by simpa only [mul_comm] using hxy)).trans
    (coordinate_abs_sub_le_distance x y i)

private theorem dimensionBall_disjoint {n : ℕ} {x y : Fin n → ℝ} {r : ℝ}
    (h : 2*r ≤ realCoordinateDistance x y) :
    Disjoint (dimensionBall x r) (dimensionBall y r) := by
  refine Set.disjoint_left.mpr ?_
  intro z hx hy
  change realCoordinateDistance z x < r at hx
  change realCoordinateDistance z y < r at hy
  have ht := coordinateDistance_triangle x z y
  rw [coordinateDistance_comm x z] at ht
  linarith only [h,hx,hy,ht]

/-- The manuscript's residue-class packing count for mesh cells meeting
a set on which each centered Euclidean ball has a uniform mass lower bound. -/
theorem dimension_mesh_count {n : ℕ} {scale mass : ℝ} (hscale : 0 < scale) (hmass : 0 < mass)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (cells : Finset (Fin n → ℤ)) (point : (Fin n → ℤ) → (Fin n → ℝ))
    (hpoint : ∀ z ∈ cells, latticeFloor scale (point z) = z)
    (hlower : ∀ z ∈ cells, mass ≤ (μ (dimensionBall (point z) (1/(2*scale)))).toReal) :
    (cells.card : ℝ) ≤ (3 : ℝ)^n/mass := by
  classical
  let colorCells := fun c => cells.filter (fun z => meshColor z = c)
  have hcard (c : Fin n → Fin 3) : ((colorCells c).card : ℝ) ≤ 1/mass := by
    have hdist (x) (hx : x ∈ colorCells c) (y) (hy : y ∈ colorCells c) (hxy : x ≠ y) :=
      meshColor_separation hscale
        (show latticeFloor scale (point x) ≠ latticeFloor scale (point y) by
          simpa only [hpoint x (mem_filter.mp hx).1,hpoint y (mem_filter.mp hy).1] using hxy)
        (show meshColor (latticeFloor scale (point x)) = meshColor (latticeFloor scale (point y)) by
          rw [hpoint x (mem_filter.mp hx).1,hpoint y (mem_filter.mp hy).1,
            (mem_filter.mp hx).2,(mem_filter.mp hy).2])
    let balls := fun z => dimensionBall (point z) (1/(2*scale))
    have hdisj : ((colorCells c : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)).PairwiseDisjoint balls := by
      intro x hx y hy hxy
      apply dimensionBall_disjoint
      have hEq : (2 : ℝ)*(1/(2*scale)) = 2/scale / 2 := by field_simp
      have hsep := hdist x hx y hy hxy
      rw [hEq]
      linarith only [hsep,show 0 ≤ (2 : ℝ)/scale by positivity]
    have hsum := sum_measureReal_le_measureReal_univ (μ := μ)
      (fun i _ => dimensionBall_measurable (point i) (1/(2*scale))) hdisj
    have hlow : ∑ z ∈ colorCells c, mass ≤ ∑ z ∈ colorCells c, μ.real (balls z) :=
      sum_le_sum (fun z hz => hlower z (mem_filter.mp hz).1)
    rw [sum_const,nsmul_eq_mul] at hlow
    apply (le_div_iff₀ hmass).mpr
    exact hlow.trans (hsum.trans_eq (by simp [measureReal_def]))
  have hcount : (cells.card : ℝ) = ∑ c : Fin n → Fin 3, ((colorCells c).card : ℝ) := by
    norm_cast
    simpa [colorCells] using (sum_card_fiberwise_eq_card_filter cells
      (univ : Finset (Fin n → Fin 3)) meshColor).symm
  calc
    _ = _ := hcount
    _ ≤ ∑ _c : Fin n → Fin 3, (1/mass : ℝ) := sum_le_sum (fun c _ => hcard c)
    _ = _ := by simp [nsmul_eq_mul,div_eq_mul_inv]

open Lean in
run_cmd do
  for decl in #[``dimensionBall_measurable, ``dimensionBall_mass_measurable, ``dimension_mesh_count] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
