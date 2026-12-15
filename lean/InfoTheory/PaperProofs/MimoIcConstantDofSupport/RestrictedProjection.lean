import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionBoxLaw
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectionTransfer
import Mathlib.Logic.Equiv.Fin.Basic

/-! The exact complex restricted-projection map in real coordinates. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open Filter Set MeasureTheory
open scoped ENNReal Topology

private def realPairIndex {n : ℕ} (i : Fin n) (k : Fin 2) : Fin (n*2) :=
  finProdFinEquiv (i,k)

def projectionComplexVector {n : ℕ} (x : Fin (n*2) → ℝ) (i : Fin n) : ℂ :=
  ⟨x (realPairIndex i 0),x (realPairIndex i 1)⟩

def projectionRealVector {n : ℕ} (x : Fin n → ℂ) (j : Fin (n*2)) : ℝ :=
  let p := (finProdFinEquiv (m := n) (n := 2)).symm j
  if p.2 = 0 then (x p.1).re else (x p.1).im

private theorem projectionComplexVector_continuous {n : ℕ} (i : Fin n) :
    Continuous (fun x : Fin (n*2) → ℝ => projectionComplexVector x i) := by
  change Continuous (fun x : Fin (n*2) → ℝ =>
    projectionComplexCell (x (realPairIndex i 0),x (realPairIndex i 1)))
  exact projectionComplexCell_continuous.comp
    ((continuous_apply (realPairIndex i 0)).prodMk (continuous_apply (realPairIndex i 1)))

private theorem projectionRealVector_continuous {n : ℕ} :
    Continuous (projectionRealVector (n := n)) := by
  apply continuous_pi
  intro j
  dsimp only [projectionRealVector]
  split_ifs
  · exact Complex.continuous_re.comp (continuous_apply _)
  · exact Complex.continuous_im.comp (continuous_apply _)

private theorem projectionRealVector_index {n : ℕ} (x : Fin n → ℂ) (i : Fin n) (j : Fin 2) :
    projectionRealVector x (finProdFinEquiv (i,j)) = if j = 0 then (x i).re else (x i).im := by
  simp only [projectionRealVector,Equiv.symm_apply_apply]

private theorem projectionComplexVector_real {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    projectionComplexVector (projectionRealVector x) i = x i := by
  apply Complex.ext <;> simp [projectionComplexVector,realPairIndex,projectionRealVector_index]

private theorem realCoordinateDistance_sq_complex {n : ℕ} (x y : Fin (n*2) → ℝ) :
    realCoordinateDistance x y ^ 2 = ∑ i, ‖projectionComplexVector x i - projectionComplexVector y i‖^2 := by
  rw [realCoordinateDistance,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
    ← (finProdFinEquiv (m := n) (n := 2)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]
  exact by simp only [projectionComplexVector,realPairIndex,Complex.sub_re,Complex.sub_im,pow_two]

private theorem complexCoordinate_norm_le_distance {n : ℕ} (x y : Fin (n*2) → ℝ) (i : Fin n) :
    ‖projectionComplexVector x i - projectionComplexVector y i‖ ≤ realCoordinateDistance x y := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  change _ ≤ realCoordinateDistance x y ^ 2
  rw [realCoordinateDistance_sq_complex]
  exact Finset.single_le_sum (f := fun j => ‖projectionComplexVector x j - projectionComplexVector y j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- The input is the real-coordinate vector for `(x,y)` and `D` lists each
matrix entry by its two real quadratures. -/
def mimoRestrictedProjection {n v m : ℕ} (D : Fin m → Fin n → ℝ × ℝ)
    (z : Fin ((n+v)*2) → ℝ) : Fin (m*2) → ℝ :=
  projectionRealVector (fun j =>
    (∑ i : Fin n, projectionComplexCell (D j i) * projectionComplexVector z (Fin.castAdd v i)) +
      if hj : j.val < v then projectionComplexVector z (Fin.natAdd n ⟨j.val,hj⟩) else 0)

theorem mimoRestrictedProjection_continuous {n v m : ℕ} :
    Continuous (fun p : (Fin m → Fin n → ℝ × ℝ) × (Fin ((n+v)*2) → ℝ) =>
      mimoRestrictedProjection (v := v) p.1 p.2) := by
  apply projectionRealVector_continuous.comp
  apply continuous_pi
  intro j
  apply Continuous.add
  · apply continuous_finsetSum
    intro i _
    exact (projectionComplexCell_continuous.comp ((continuous_apply i).comp
      ((continuous_apply j).comp continuous_fst))).mul
      ((projectionComplexVector_continuous _).comp continuous_snd)
  · split_ifs
    · exact (projectionComplexVector_continuous _).comp continuous_snd
    · exact continuous_const

theorem mimoRestrictedProjection_bounded_output {n v m : ℕ}
    (μ : Measure (Fin ((n+v)*2) → ℝ)) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    (D : Fin m → Fin n → ℝ × ℝ) : ∃ R : ℝ, 0 ≤ R ∧
      ∀ᵐ z ∂μ, ∀ i, |mimoRestrictedProjection (v := v) D z i| ≤ R := by
  have hinto : Continuous (fun z : Fin ((n+v)*2) → ℝ => (D,z)) := continuous_const.prodMk continuous_id
  have hcont : Continuous (mimoRestrictedProjection (v := v) D) := by
    change Continuous ((fun p : (Fin m → Fin n → ℝ × ℝ) × (Fin ((n+v)*2) → ℝ) =>
      mimoRestrictedProjection (v := v) p.1 p.2) ∘ (fun z : Fin ((n+v)*2) → ℝ => (D,z)))
    exact (mimoRestrictedProjection_continuous (n := n) (v := v) (m := m)).comp hinto
  have hcomp := hμ.image hcont
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  refine ⟨max 0 R,le_max_left _ _,?_⟩
  filter_upwards [μ.support_mem_ae] with z hz i
  exact (norm_le_pi_norm _ i).trans ((hR _ ⟨z,hz,rfl⟩).trans (le_max_right _ _))

private theorem mimoRestrictedProjection_difference {n v m : ℕ} (D : Fin m → Fin n → ℝ × ℝ)
    (x y : Fin ((n+v)*2) → ℝ) (j : Fin m) :
    projectionComplexVector (mimoRestrictedProjection (v := v) D x) j -
        projectionComplexVector (mimoRestrictedProjection (v := v) D y) j =
      (∑ i : Fin n, projectionComplexCell (D j i) *
        (projectionComplexVector x (Fin.castAdd v i) - projectionComplexVector y (Fin.castAdd v i))) +
      if h : j.val < v then projectionComplexVector x (Fin.natAdd n ⟨j.val,h⟩) -
        projectionComplexVector y (Fin.natAdd n ⟨j.val,h⟩) else 0 := by
  simp only [mimoRestrictedProjection,projectionComplexVector_real,mul_sub,Finset.sum_sub_distrib]
  split_ifs <;> ring

private theorem complexCoordinate_maximum {n : ℕ} {x y : Fin (n*2) → ℝ}
    (hs : 0 < realCoordinateDistance x y) :
    ∃ t : ℝ, 0 < t ∧ (∀ j, ‖projectionComplexVector x j - projectionComplexVector y j‖ ≤ t) ∧
      (∃ j, ‖projectionComplexVector x j - projectionComplexVector y j‖ = t) ∧
      realCoordinateDistance x y ≤ ((n : ℝ)+1)*t := by
  have hn : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    subst n
    simp [realCoordinateDistance] at hs
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let u := fun j => ‖projectionComplexVector x j - projectionComplexVector y j‖
  let S := (Finset.univ : Finset (Fin n)).image u
  have hS : S.Nonempty := Finset.univ_nonempty.image u
  let t := S.max' hS
  have ht (j : Fin n) : u j ≤ t := Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
  have ht₀ : 0 ≤ t := (norm_nonneg (projectionComplexVector x j - projectionComplexVector y j)).trans_eq hj
  have hdist : realCoordinateDistance x y ≤ ((n : ℝ)+1)*t := by
    apply (sq_le_sq₀ hs.le (by positivity)).mp
    rw [realCoordinateDistance_sq_complex]
    calc
      _ ≤ ∑ _j : Fin n, t^2 := Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (ht j) 2)
      _ = (n : ℝ)*t^2 := by simp [nsmul_eq_mul]
      _ ≤ (((n : ℝ)+1)*t)^2 := by
        have hN : (n : ℝ) ≤ ((n : ℝ)+1)^2 := by nlinarith only [sq_nonneg (n : ℝ),Nat.cast_nonneg (α := ℝ) n]
        nlinarith only [mul_le_mul_of_nonneg_right hN (sq_nonneg t)]
  have htpos : 0 < t := by
    by_contra! he
    have hzero := le_antisymm he ht₀
    rw [hzero,mul_zero] at hdist
    exact (not_le_of_gt hs) hdist
  exact ⟨t,htpos,ht,⟨j,hj⟩,hdist⟩

/-- On a bounded matrix box, the probability of the projected difference
being in a ball scales with its radius to the full output dimension. -/
theorem mimoRestrictedProjection_smallBall {n v m : ℕ} (hvm : v ≤ m)
    {R : ℝ} (hR : 0 < R) : ∃ B : ℝ, 0 < B ∧ ∀ x y : Fin ((n+v)*2) → ℝ,
    ∀ r > 0, 0 < realCoordinateDistance x y →
      projectionUniformMatrix n m R {D |
        realCoordinateDistance (mimoRestrictedProjection (v := v) D x)
          (mimoRestrictedProjection (v := v) D y) < r} ≤
      ENNReal.ofReal ((B*r/realCoordinateDistance x y)^((2*m : ℕ) : ℝ)) := by
  classical
  let A : ℝ := 4*(1+(n : ℝ)*R)
  let U : ℝ := (n+v : ℕ)+1
  let B := max (A*U/R) (2*U)
  have hA : 1 < A := by dsimp [A]; nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hR.le]
  have hU : 0 < U := by dsimp [U]; positivity
  have hB : 0 < B := (show 0 < 2*U by positivity).trans_le (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro x y r hr hs
  let s := realCoordinateDistance x y
  let X := fun i : Fin n => projectionComplexVector x (Fin.castAdd v i) - projectionComplexVector y (Fin.castAdd v i)
  let Y := fun j : Fin m => if h : j.val < v then projectionComplexVector x (Fin.natAdd n ⟨j.val,h⟩) -
    projectionComplexVector y (Fin.natAdd n ⟨j.val,h⟩) else 0
  obtain ⟨t,ht,htAll,⟨j,hj⟩,hts⟩ := complexCoordinate_maximum hs
  have hsU : s ≤ U*t := hts
  let L : Set (Fin m → Fin n → ℝ × ℝ) := {D |
    realCoordinateDistance (mimoRestrictedProjection (v := v) D x) (mimoRestrictedProjection (v := v) D y) < r}
  letI := projectionUniformMatrix_probability hR n m
  change projectionUniformMatrix n m R L ≤ _
  by_cases hX : ∃ i, t/A ≤ ‖X i‖
  · obtain ⟨i,hi⟩ := hX
    have hx₀ : 0 < ‖X i‖ := (div_pos ht (by linarith)).trans_le hi
    have hsub : L ⊆ {D | ∀ j, ‖(∑ i, projectionComplexCell (D j i) * X i) + Y j‖ ≤ r} := by
      intro D hD j
      change _ < r at hD
      rw [← mimoRestrictedProjection_difference (v := v) D x y j]
      exact (complexCoordinate_norm_le_distance _ _ _).trans hD.le
    have hratio : r/(R*‖X i‖) ≤ B*r/s := by
      apply (div_le_div_iff₀ (mul_pos hR hx₀) hs).mpr
      have htX := (div_le_iff₀ (by linarith : 0 < A)).mp hi
      have hB' := (div_le_iff₀ hR).mp (le_max_left (A*U/R) (2*U))
      have hS : s ≤ B*(R*‖X i‖) := calc
        s ≤ U*t := hsU
        _ ≤ U*(‖X i‖*A) := mul_le_mul_of_nonneg_left htX hU.le
        _ = (A*U)*‖X i‖ := by ring
        _ ≤ (B*R)*‖X i‖ := mul_le_mul_of_nonneg_right hB' hx₀.le
        _ = _ := by ring
      nlinarith only [mul_le_mul_of_nonneg_left hS hr.le]
    change _ ≤ ENNReal.ofReal ((B*r/s)^((2*m : ℕ) : ℝ))
    rw [Real.rpow_natCast]
    exact ((measure_mono hsub).trans (projectionUniformMatrix_allRows_smallBall_le hR hr.le X i
      (norm_pos_iff.mp hx₀) Y)).trans (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity) hratio _))
  · push_neg at hX
    have htA : t/A < t := (div_lt_iff₀ (by linarith : 0 < A)).mpr (by nlinarith only [mul_pos ht (sub_pos.mpr hA)])
    have hjv : ∃ k : Fin v, j = Fin.natAdd n k := by
      induction j using Fin.addCases with
      | left i => exact (((hX i).trans htA).ne hj).elim
      | right k => exact ⟨k,rfl⟩
    obtain ⟨k,hk⟩ := hjv
    let j₀ : Fin m := ⟨k.val,k.isLt.trans_le hvm⟩
    have hY : ‖Y j₀‖ = t := by
      change ‖(if h : k.val < v then projectionComplexVector x (Fin.natAdd n ⟨k.val,h⟩) -
        projectionComplexVector y (Fin.natAdd n ⟨k.val,h⟩) else 0)‖ = t
      rw [dif_pos k.isLt]
      simpa only [hk] using hj
    have hnear : ∀ᵐ D ∂projectionUniformMatrix n m R,
        t/2 ≤ realCoordinateDistance (mimoRestrictedProjection (v := v) D x)
          (mimoRestrictedProjection (v := v) D y) := by
      filter_upwards [projectionUniformMatrix_norm_ae (n := n) (m := m) hR] with D hD
      let W := ∑ i, projectionComplexCell (D j₀ i) * X i
      have hw : ‖W‖ ≤ t/2 := calc
        _ ≤ ∑ i : Fin n, ‖projectionComplexCell (D j₀ i) * X i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, (2*R)*(t/A) := Finset.sum_le_sum (fun i _ => by
          rw [norm_mul]
          exact mul_le_mul (hD j₀ i) (hX i).le (norm_nonneg _) (by positivity))
        _ = (n : ℝ)*((2*R)*(t/A)) := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          have ha : 0 < A := by linarith
          apply (le_div_iff₀ (show 0 < (2 : ℝ) by norm_num)).mpr
          have hEq : (t/A)*A = t := div_mul_cancel₀ _ ha.ne'
          have hp : 0 ≤ t/A := by positivity
          dsimp [A] at hEq hp ⊢
          nlinarith only [hEq,hp]
      have hsum : t/2 ≤ ‖W + Y j₀‖ := by
        have he : W + Y j₀ - W = Y j₀ := by ring
        have h := norm_sub_le (W+Y j₀) W
        rw [he,hY] at h
        linarith only [h,hw]
      exact hsum.trans (by
        rw [← mimoRestrictedProjection_difference (v := v) D x y j₀]
        exact complexCoordinate_norm_le_distance _ _ _)
    by_cases hRr : r ≤ t/2
    · have hnull : projectionUniformMatrix n m R L = 0 := by
        have hAE : ∀ᵐ D ∂projectionUniformMatrix n m R, D ∉ L := by
          filter_upwards [hnear] with D hD
          exact fun h => (not_lt_of_ge (hRr.trans hD)) h
        simpa only [not_not,Set.setOf_mem_eq] using ae_iff.mp hAE
      rw [hnull]
      exact zero_le
    · have hr' := lt_of_not_ge hRr
      have hratio : 1 ≤ B*r/s := by
        apply (le_div_iff₀ hs).mpr
        calc
          1*s = s := one_mul _
          _ ≤ U*t := hsU
          _ ≤ (2*U)*r := by nlinarith only [mul_le_mul_of_nonneg_left hr'.le hU.le]
          _ ≤ B*r := mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le
      change _ ≤ ENNReal.ofReal ((B*r/s)^((2*m : ℕ) : ℝ))
      rw [Real.rpow_natCast]
      exact prob_le_one.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hratio))

set_option maxHeartbeats 500000 in
private theorem mimoRestrictedProjection_averagedKernel {n v m : ℕ} (hvm : v ≤ m)
    {q R : ℝ} (hR : 0 < R) (hq : 0 < q) (hqm : q < 2*(m : ℝ)) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ x y : Fin ((n+v)*2) → ℝ,
      (∫⁻ D, inverseDistancePower q (mimoRestrictedProjection (v := v) D x)
        (mimoRestrictedProjection (v := v) D y) ∂projectionUniformMatrix n m R) ≤
      C * inverseDistancePower q x y := by
  obtain ⟨B,hB,hball⟩ := mimoRestrictedProjection_smallBall (n := n) hvm hR
  letI := projectionUniformMatrix_probability hR n m
  obtain ⟨C,hC₀,hC,hbound⟩ := inversePower_bound_of_smallBall (projectionUniformMatrix n m R) hq hqm hB
  refine ⟨C,hC,fun x y => ?_⟩
  let s := realCoordinateDistance x y
  let d := fun D : Fin m → Fin n → ℝ × ℝ => realCoordinateDistance
    (mimoRestrictedProjection (v := v) D x) (mimoRestrictedProjection (v := v) D y)
  change (∫⁻ D, ((ENNReal.ofReal (d D))^q)⁻¹ ∂projectionUniformMatrix n m R) ≤
    C * ((ENNReal.ofReal s)^q)⁻¹
  by_cases hs : 0 < s
  · have hg (z : Fin ((n+v)*2) → ℝ) : Continuous (fun D : Fin m → Fin n → ℝ × ℝ =>
        mimoRestrictedProjection (v := v) D z) := by
      have hinto : Continuous (fun D : Fin m → Fin n → ℝ × ℝ => (D,z)) := continuous_id.prodMk continuous_const
      change Continuous ((fun p : (Fin m → Fin n → ℝ × ℝ) × (Fin ((n+v)*2) → ℝ) =>
        mimoRestrictedProjection (v := v) p.1 p.2) ∘ (fun D : Fin m → Fin n → ℝ × ℝ => (D,z)))
      exact (mimoRestrictedProjection_continuous (n := n) (v := v) (m := m)).comp hinto
    have hdm : Measurable d := by
      have hd : Continuous (fun p : (Fin (m*2) → ℝ) × (Fin (m*2) → ℝ) => realCoordinateDistance p.1 p.2) := by
        unfold realCoordinateDistance
        fun_prop
      let F : (Fin m → Fin n → ℝ × ℝ) → (Fin (m*2) → ℝ) × (Fin (m*2) → ℝ) :=
        fun D => (mimoRestrictedProjection (v := v) D x,mimoRestrictedProjection (v := v) D y)
      have hpair : Continuous F := (hg x).prodMk (hg y)
      change Measurable ((fun p : (Fin (m*2) → ℝ) × (Fin (m*2) → ℝ) => realCoordinateDistance p.1 p.2) ∘ F)
      exact (hd.comp hpair).measurable
    apply hbound d s hdm (fun _ => Real.sqrt_nonneg _) hs
    intro r hr
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hball x y r hr hs
  · have hz : s = 0 := le_antisymm (le_of_not_gt hs) (Real.sqrt_nonneg _)
    change _ ≤ C * ((ENNReal.ofReal s)^q)⁻¹
    rw [hz,ENNReal.ofReal_zero,ENNReal.zero_rpow_of_pos hq,ENNReal.inv_zero,ENNReal.mul_top hC₀]
    exact le_top

/-- Lemma 6. Almost every complex matrix is measured using Lebesgue measure
on its real quadratures. The lower information dimension uses the actual
componentwise floor of the realified output. -/
theorem mimoRestrictedProjection_lowerInformationDimension {n v m : ℕ} (hvm : v ≤ m)
    (μ : Measure (Fin ((n+v)*2) → ℝ)) [IsProbabilityMeasure μ] (hμ : IsCompact μ.support)
    {γ : ℝ} (hγm : γ < 2*(m : ℝ)) (hγ₀ : 0 ≤ γ)
    (hγ : ∀ᵐ z ∂μ, γ ≤ lowerLocalDimension μ z) :
    ∀ᵐ D : Fin m → Fin n → ℝ × ℝ ∂volume,
      γ ≤ liminf (fun scale : ℝ => floorQuantizedEntropy scale
        (μ.map (mimoRestrictedProjection (v := v) D)) / Real.log scale) atTop := by
  have hm : 0 < m*2 := by
    by_contra! h
    have h0 : m = 0 := by omega
    subst m
    simp at hγm
    linarith
  let P := fun D : Fin m → Fin n → ℝ × ℝ => γ ≤ liminf (fun scale : ℝ => floorQuantizedEntropy scale
    (μ.map (mimoRestrictedProjection (v := v) D)) / Real.log scale) atTop
  have hk (k : ℕ) : ∀ᵐ D ∂(volume.restrict (projectionMatrixBox n m (k+1))), P D := by
    have hk₀ : (0 : ℝ) < k+1 := by positivity
    letI := projectionUniformMatrix_probability hk₀ n m
    have h := lowerLocalDimension_projection_of_kernel hm (projectionUniformMatrix n m (k+1)) μ
      (mimoRestrictedProjection (v := v)) mimoRestrictedProjection_continuous.measurable
      (mimoRestrictedProjection_bounded_output μ hμ) hγ
      (fun q hq hqγ => mimoRestrictedProjection_averagedKernel hvm hk₀ hq (hqγ.trans hγm))
    obtain ⟨c,hc,_,he⟩ := projectionUniformMatrix_eq_volume_restrict hk₀ n m
    change ∀ᵐ D ∂projectionUniformMatrix n m (k+1), P D at h
    rw [he] at h
    exact (Measure.ae_ennreal_smul_measure_iff hc).mp h
  have hAE : ∀ᵐ D : Fin m → Fin n → ℝ × ℝ ∂volume,
      ∀ k : ℕ, D ∈ projectionMatrixBox n m (k+1) → P D :=
    ae_all_iff.mpr fun k => (ae_restrict_iff' (projectionMatrixBox_measurable n m (k+1))).mp (hk k)
  filter_upwards [hAE] with D hD
  obtain ⟨k,hk⟩ := exists_nat_ge ‖D‖
  apply hD k
  simp only [projectionMatrixBox,mem_univ_pi,mem_prod,mem_Icc]
  intro j i
  have hle : ‖D j i‖ ≤ (k : ℝ) := ((norm_le_pi_norm (D j) i).trans (norm_le_pi_norm D j)).trans hk
  have h₁ : |(D j i).1| ≤ k := (norm_fst_le (D j i)).trans hle
  have h₂ : |(D j i).2| ≤ k := (norm_snd_le (D j i)).trans hle
  exact ⟨⟨by linarith only [(abs_le.mp h₁).1],by linarith only [(abs_le.mp h₁).2]⟩,
    ⟨by linarith only [(abs_le.mp h₂).1],by linarith only [(abs_le.mp h₂).2]⟩⟩

open Lean in
run_cmd do
  for decl in #[``mimoRestrictedProjection_continuous, ``mimoRestrictedProjection_bounded_output,
      ``mimoRestrictedProjection_smallBall, ``mimoRestrictedProjection_lowerInformationDimension] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
