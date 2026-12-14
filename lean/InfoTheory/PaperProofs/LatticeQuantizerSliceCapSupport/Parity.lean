import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The two-candidate comparison for doubled lattice cells. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The doubled additive subgroup, with the ambient Euclidean metric. -/
def doubledLattice (Λ : AddSubgroup E) : Set E := (fun v : E => (2 : ℝ) • v) '' (Λ : Set E)

/-- The two candidate lattice points in each parity class give the exact
pointwise upper bound used in Proposition 2. -/
theorem parity_two_candidate (Λ : AddSubgroup E) (x v : E) (hv : v ∈ Λ) :
    Metric.infDist (x + v) (doubledLattice Λ)^2 ≤ ‖x‖^2 + ‖v‖^2 - 2 * |⟪v, x⟫_ℝ| := by
  have h0 : (0 : E) ∈ doubledLattice Λ := ⟨0, Λ.zero_mem, by simp⟩
  have h2 : (2 : ℝ) • v ∈ doubledLattice Λ := ⟨v, hv, rfl⟩
  have hplus : Metric.infDist (x + v) (doubledLattice Λ) ≤ ‖x+v‖ := by
    simpa only [dist_zero_right] using Metric.infDist_le_dist_of_mem h0 (x := x+v)
  have hminus : Metric.infDist (x + v) (doubledLattice Λ) ≤ ‖x-v‖ := by
    have he : dist (x+v) ((2 : ℝ) • v) = ‖x-v‖ := by
      rw [dist_eq_norm, two_smul]
      congr 1
      abel
    rw [← he]
    exact Metric.infDist_le_dist_of_mem h2
  by_cases h : 0 ≤ ⟪v, x⟫_ℝ
  · calc
      _ ≤ ‖x-v‖^2 := pow_le_pow_left₀ Metric.infDist_nonneg hminus _
      _ = _ := by rw [norm_sub_sq_real, real_inner_comm, abs_of_nonneg h]; ring
  · calc
      _ ≤ ‖x+v‖^2 := pow_le_pow_left₀ Metric.infDist_nonneg hplus _
      _ = _ := by rw [norm_add_sq_real, real_inner_comm, abs_of_neg (lt_of_not_ge h)]; ring

/-- On the actual origin Voronoi cell of the lattice, the distance to the
doubled lattice equals the distance to its origin. -/
theorem parity_zero_infDist (Λ : AddSubgroup E) (x : E)
    (hx : ∀ v ∈ Λ, ‖x‖ ≤ dist x v) : Metric.infDist x (doubledLattice Λ) = ‖x‖ := by
  have h0 : (0 : E) ∈ doubledLattice Λ := ⟨0, Λ.zero_mem, by simp⟩
  apply le_antisymm (by simpa only [dist_zero_right] using Metric.infDist_le_dist_of_mem h0 (x := x))
  apply (Metric.le_infDist ⟨0, h0⟩).mpr
  rintro _ ⟨v, hv, rfl⟩
  exact hx _ (by simpa only [two_smul] using Λ.add_mem hv hv)

variable [MeasurableSpace E] [BorelSpace E]

/-- The complete Jensen step in the nonzero-coset comparison. It holds for
every integrable input law and hence for the paper's uniform Voronoi law. -/
theorem parity_two_candidate_expected (Λ : AddSubgroup E) (μ : Measure E) [IsProbabilityMeasure μ]
    (v : E) (hv : v ∈ Λ) (T : ℝ) (h₂ : Integrable (fun x => ‖x‖^2) μ)
    (h₁ : Integrable (fun x => |⟪v, x⟫_ℝ|) μ) :
    max (T - (∫ x, ‖x‖^2 ∂μ) - ‖v‖^2 + 2 * (∫ x, |⟪v,x⟫_ℝ| ∂μ)) 0 ≤
      ∫ x, max (T - Metric.infDist (x+v) (doubledLattice Λ)^2) 0 ∂μ := by
  let F : E → ℝ := fun x => max (T - Metric.infDist (x+v) (doubledLattice Λ)^2) 0
  let G : E → ℝ := fun x => (T - ‖v‖^2) - ‖x‖^2 + 2*|⟪v,x⟫_ℝ|
  have hF0 (x : E) : 0 ≤ F x := le_max_right _ _
  have hF : Integrable F μ := by
    have hdist := Metric.continuous_infDist_pt (doubledLattice Λ)
    have hcont : Continuous F := by unfold F; fun_prop
    refine (integrable_const (max T 0)).mono' hcont.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hF0 x)]
    exact max_le_max (sub_le_self _ (sq_nonneg _)) le_rfl
  have hG : Integrable G μ := ((integrable_const _).sub h₂).add (h₁.const_mul _)
  have hcomp := integral_mono hG hF (fun x => by
    have h := parity_two_candidate Λ x v hv
    change (T - ‖v‖^2) - ‖x‖^2 + 2*|⟪v,x⟫_ℝ| ≤
      max (T - Metric.infDist (x+v) (doubledLattice Λ)^2) 0
    exact le_max_of_le_left (by linarith))
  unfold G at hcomp
  have hc : Integrable (fun _ : E => T - ‖v‖^2) μ := integrable_const _
  have hadd := integral_add (hc.sub h₂) (h₁.const_mul (2 : ℝ))
  have hsub := integral_sub hc h₂
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hcomp
  apply max_le _ (integral_nonneg hF0)
  linarith

end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
