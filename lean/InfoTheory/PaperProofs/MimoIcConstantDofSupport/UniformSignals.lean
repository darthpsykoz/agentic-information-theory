import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LocalDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- Product Lebesgue measure restricted to the unit cube. -/
def uniformCube (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.restrict (Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1))

instance uniformCube_probability (n : ℕ) : IsProbabilityMeasure (uniformCube n) := by
  constructor
  unfold uniformCube
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, volume_pi_pi]
  simp

theorem uniformCube_compact_support (n : ℕ) : IsCompact (uniformCube n).support := by
  let C : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hc : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hs : (uniformCube n).support ⊆ C := by
    have hh := (Measure.support_restrict_subset (μ := (volume : Measure (Fin n → ℝ))) (s := C)).trans Set.inter_subset_left
    simpa only [hc.isClosed.closure_eq, uniformCube, C] using hh
  exact hc.of_isClosed_subset (uniformCube n).isClosed_support hs

/-- The unit-cube law almost surely lies in the interior of the cube. -/
theorem uniformCube_ae_interior (n : ℕ) :
    ∀ᵐ x ∂(uniformCube n), ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hAE : (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)) =ᵐ[volume]
      (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) := by
    rw [volume_pi]
    exact Measure.pi_Ioo_ae_eq_pi_Icc
  have heq : uniformCube n = volume.restrict (Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)) := by
    exact (Measure.restrict_congr_set hAE).symm
  rw [heq]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))] with x hx i
  exact hx i (Set.mem_univ i)

/-- Euclidean coordinate balls scale as the n-th power of their radius. -/
theorem dimensionBall_volume {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (dimensionBall x r) = ENNReal.ofReal (r ^ n) *
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have hs : dimensionBall x r = (WithLp.toLp 2) ⁻¹'
      Metric.ball (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) r := by
    ext y
    change realCoordinateDistance y x < r ↔ dist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 x) < r
    rw [EuclideanSpace.dist_eq]
    simp [realCoordinateDistance, Real.dist_eq, sq_abs]
  rw [hs, (PiLp.volume_preserving_toLp (Fin n)).measure_preimage measurableSet_ball.nullMeasurableSet,
    Measure.addHaar_ball_of_pos volume _ hr]
  simp

/-- At an interior point, sufficiently small coordinate balls are contained in the cube. -/
theorem uniformCube_interior_ball {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ ε > 0, ∀ r ∈ Set.Ioo 0 ε, uniformCube n (dimensionBall x r) = volume (dimensionBall x r) := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := ⋂ i, {v | v i ∈ Set.Ioo (0 : ℝ) 1}
  have hC : IsOpen C := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_Ioo.preimage (by fun_prop)
  have hxC : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) ∈ C := by
    simp only [C, Set.mem_iInter, Set.mem_setOf_eq]
    exact hx
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hC.mem_nhds hxC)
  refine ⟨ε,hε,?_⟩
  intro r hr
  have hsub : dimensionBall x r ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro y hy i _
    have hd : dist (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 x) < r := by
      rw [EuclideanSpace.dist_eq]
      simpa [realCoordinateDistance, Real.dist_eq, sq_abs, dimensionBall] using hy
    have hmem := hball (show (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (WithLp.toLp 2 x) ε from hd.trans hr.2)
    have := (Set.mem_iInter.mp hmem) i
    exact ⟨this.1.le,this.2.le⟩
  rw [uniformCube, Measure.restrict_apply (dimensionBall_measurable x r), Set.inter_eq_left.mpr hsub]

/-- Lebesgue measure on the unit cube is exact-dimensional in every finite dimension. -/
theorem uniformCube_exact (n : ℕ) : IsExactDimensional (uniformCube n) (n : ℝ) := by
  let c := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hc : 0 < c := ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))).ne
  have hlim : Tendsto (fun r : ℝ => (n : ℝ) + Real.log c / Real.log r)
      (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := Real.log c)).div_atBot Real.tendsto_log_nhdsGT_zero)
  unfold IsExactDimensional
  filter_upwards [uniformCube_ae_interior n] with x hx
  obtain ⟨ε,hε,hball⟩ := uniformCube_interior_ball x hx
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr he h1
  have hr0 : 0 < r := hr
  have hl : Real.log r ≠ 0 := (Real.log_neg hr0 h1).ne
  rw [hball r ⟨hr0,he⟩, dimensionBall_volume x hr0, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr0.le _), Real.log_mul (pow_pos hr0 _).ne' hc.ne',
    Real.log_pow]
  dsimp [c]
  field_simp

theorem exists_uniform_signal (n : ℕ) :
    ∃ μ : Measure (Fin n → ℝ), IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
      IsExactDimensional μ (n : ℝ) :=
  ⟨uniformCube n, inferInstance, uniformCube_compact_support n, uniformCube_exact n⟩

/-- A zero-coordinate law is compactly supported and exact-dimensional of dimension zero. -/
theorem exists_uniform_signal_zero :
    ∃ μ : Measure (Fin 0 → ℝ), IsProbabilityMeasure μ ∧ IsCompact μ.support ∧
      IsExactDimensional μ (0 : ℝ) := by
  let μ : Measure (Fin 0 → ℝ) := Measure.dirac 0
  haveI : IsProbabilityMeasure μ := inferInstance
  refine ⟨μ, inferInstance, ?_, ?_⟩
  · haveI : CompactSpace (Fin 0 → ℝ) := inferInstance
    exact isCompact_univ.of_isClosed_subset μ.isClosed_support (subset_univ _)
  · unfold IsExactDimensional
    filter_upwards with x
    have hz : ∀ᶠ r : ℝ in 𝓝[>] 0,
        Real.log ((μ (dimensionBall x r)).toReal) / Real.log r = 0 := by
      filter_upwards [show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin] with r hr
      have hball : dimensionBall x r = Set.univ := by
        ext y
        have hxy : x = y := Subsingleton.elim _ _
        simp [dimensionBall, realCoordinateDistance, hxy, hr]
      rw [hball, measure_univ, ENNReal.toReal_one, Real.log_one, zero_div]
    exact tendsto_const_nhds.congr' (hz.mono (fun _ h => h.symm))

open Lean in
run_cmd do
  for decl in #[``uniformCube_probability, ``uniformCube_compact_support, ``uniformCube_ae_interior, ``dimensionBall_volume, ``uniformCube_interior_ball, ``uniformCube_exact, ``exists_uniform_signal, ``exists_uniform_signal_zero] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
