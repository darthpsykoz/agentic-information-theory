import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltedLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The uniform tilted running-maximum lower bound in the deletion converse. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

theorem measureReal_finsetAtoms {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (A : Finset Ω) :
    μ.real (A : Set Ω) = ∑ ω ∈ A, μ.real {ω} := by
  have h : (A : Set Ω) = ⋃ x : A, ({x.val} : Set Ω) := by
    ext x
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hx => ⟨⟨x,hx⟩, rfl⟩, by rintro ⟨⟨_, hx⟩, rfl⟩; exact hx⟩
  have hdisj : Pairwise fun x y : A => Disjoint ({x.val} : Set Ω) {y.val} := by
    intro x y hxy
    simpa using (show x.val ≠ y.val from fun he => hxy (Subtype.ext he))
  calc
    _ = μ.real (⋃ x : A, ({x.val} : Set Ω)) := congrArg μ.real h
    _ = ∑ x : A, μ.real {x.val} :=
      measureReal_iUnion_fintype hdisj (fun _ => measurableSet_singleton _)
    _ = _ := Finset.sum_coe_sort A (fun x : Ω => μ.real {x})

/-- The exact finite lower bound before the final logarithmic asymptotic
estimate. The selected tilt has nonnegative row means, and either it is zero
or the terminal mean matches the lowered threshold. -/
theorem deletionTiltLaw_walkLowerBound {d : ℕ} (p : ℝ) (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (q : Fin d → Set.Icc (0 : ℝ) 1) {s t b V : ℝ} (hs : s ∈ Icc (0 : ℝ) (1/2)) (hb : 0 < b)
    (hmean : (∑ j, logMomentSlope p (q j) s) ≤ t - 2*b)
    (hmatch : s = 0 ∨ (∑ j, logMomentSlope p (q j) s) = t - 2*b)
    (hV : variance (fun z => ∑ j, deletionWalkStep p (z j)) (deletionTiltLaw p hp q s) ≤ V) :
    let X (j : Fin d) (z : Fin d → Fin 3) := deletionWalkStep p (z j)
    (1 - V/b^2) * Real.exp (s*(t-3*b) - ∑ j, logMoment p s (q j)) ≤
      (deletionTiltLaw p hp q 0).real {z | ∀ r ≤ d, walkPrefix X r z ≤ t} := by
  classical
  dsimp only
  let Q := deletionTiltLaw p hp q s
  let P := deletionTiltLaw p hp q 0
  let X (j : Fin d) (z : Fin d → Fin 3) := deletionWalkStep p (z j)
  let m (j : Fin d) := logMomentSlope p (q j) s
  let Y (j : Fin d) (z : Fin d → Fin 3) := X j z - m j
  let W (z : Fin d → Fin 3) := ∑ j, X j z
  let E := {z | ∀ r ≤ d, |walkPrefix Y r z| ≤ b}
  let A := {z | ∀ r ≤ d, walkPrefix X r z ≤ t}
  let c := Real.exp (s*(t-3*b) - ∑ j, logMoment p s (q j))
  have hm (j : Fin d) : ∫ z, X j z ∂Q = m j := deletionTiltLaw_mean p hp q s j
  have hn (j : Fin d) : 0 ≤ m j := hm j ▸ deletionTiltLaw_mean_nonneg p hp q hs.2 j
  have h0 (j : Fin d) : ∫ z, Y j z ∂Q = 0 := by
    change (∫ z, X j z - m j ∂Q) = 0
    rw [integral_sub Integrable.of_finite (integrable_const _), hm j]
    simp
  have hi : iIndepFun Y Q :=
    (deletionTiltLaw_independent p hp q s).comp
      (fun j x => x - m j) (fun _ => measurable_id.sub measurable_const)
  have hWV : (∫ z, (∑ j, Y j z)^2 ∂Q) = variance W Q := by
    have hW_mean : (∫ z, W z ∂Q) = ∑ j, m j := by
      simp [W, integral_finsetSum, Integrable.of_finite, hm]
    rw [variance_eq_integral (measurable_of_countable W).aemeasurable, hW_mean]
    simp only [Y, W, Finset.sum_sub_distrib]
  have hEQ : 1 - V/b^2 ≤ Q.real E := by
    have h := finiteWalk_maximal_bound Y hi h0 hb
    rw [hWV] at h
    apply h.trans'
    exact sub_le_sub_left (div_le_div_of_nonneg_right hV (sq_nonneg b)) 1
  have hXY (z : Fin d → Fin 3) (r : ℕ) :
      walkPrefix X r z = walkPrefix Y r z +
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < r), m j := by
    simp [walkPrefix, Y, Finset.sum_sub_distrib]
  have hEA : E ⊆ A := by
    intro z hz r hr
    have hb' : walkPrefix Y r z ≤ b := le_trans (le_abs_self _) (hz r hr)
    have hsub : (∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < r), m j) ≤ ∑ j, m j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hn j)
    rw [hXY]
    linarith
  have hW_low (z : Fin d → Fin 3) (hz : z ∈ E) : s*(t-3*b) ≤ s*W z := by
    rcases hmatch with h | h
    · simp [h]
    · apply mul_le_mul_of_nonneg_left _ hs.1
      have hbound : -b ≤ walkPrefix Y d z := (abs_le.mp (hz d le_rfl)).1
      have hXd : walkPrefix X d z = W z := by simp [walkPrefix, W]
      have hYd := hXY z d
      simp only [Fin.isLt, Finset.filter_true] at hYd
      change (∑ j, m j) = _ at h
      linarith only [hbound, hXd, hYd, h]
  have hweight : c * Q.real E ≤ P.real E := by
    let F := Finset.univ.filter (fun z : Fin d → Fin 3 => z ∈ E)
    have hF : (F : Set (Fin d → Fin 3)) = E := by ext z; simp [F]
    rw [← hF, measureReal_finsetAtoms, measureReal_finsetAtoms, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hzE : z ∈ E := (Finset.mem_filter.mp hz).2
    rw [show P.real {z} = Q.real {z} * Real.exp (s*W z-∑ j, logMoment p s (q j)) from
      deletionTiltLaw_untilt p hp q s z, mul_comm c]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    exact Real.exp_le_exp.mpr (sub_le_sub_right (hW_low z hzE) _)
  change (1-V/b^2)*c ≤ P.real A
  calc
    _ ≤ Q.real E * c := mul_le_mul_of_nonneg_right hEQ (Real.exp_nonneg _)
    _ ≤ P.real E := by rwa [mul_comm]
    _ ≤ _ := measureReal_mono hEA

/-- Uniform lower bound on the survival of the actual independent deletion
walk from the row-wise budget printed in Lemma 4. -/
theorem deletionTiltLaw_uniform_tail {p θ δ η : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (hθ : θ ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) (1/3))
    (hη : η ∈ Ioo (0 : ℝ) (min (1-θ) (δ*θ/2))) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (q : Fin d → Set.Icc (0 : ℝ) 1),
      (∑ j, deletionTiltMaximum θ p (q j)) ≤ (1-δ)*Real.log n →
      let X (j : Fin d) (z : Fin d → Fin 3) := deletionWalkStep p (z j)
      (n : ℝ)^(-θ+δ*θ/2) ≤
        (deletionTiltLaw p hp q 0).real {z | ∀ r ≤ d,
          walkPrefix X r z ≤ (1-θ-η)*Real.log n} := by
  let C := (logLikelihoodStep p)^2 / tiltGain p (1/2)
  let τ := 1-θ
  let D := δ*θ
  let u (n : ℕ) := (Real.log (n : ℝ))^(1/3 : ℝ)
  have hτ : 0 < τ := sub_pos.mpr hθ.2
  have hD : 0 < D := mul_pos hδ.1 hθ.1
  have hητ : η < τ := hη.2.trans_le (min_le_left _ _)
  have hηD : η < D/2 := hη.2.trans_le (min_le_right _ _)
  have hC : 0 ≤ C := div_nonneg (sq_nonneg _) (tiltGain_half_pos hp).le
  have hu : Tendsto u atTop atTop := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2 : ℕ), (tendsto_atTop.mp hu) 1,
    (tendsto_atTop.mp hu) (2*C), (tendsto_atTop.mp hu) (3/(τ-η)),
    (tendsto_atTop.mp hu) (12/D), (tendsto_atTop.mp hu) (8*Real.log 2/D)] with
      n hn hu1 huC huT huD huL
  intro d q hbudget
  let L := Real.log (n : ℝ)
  let U := u n
  let b := U^2
  let t := (τ-η)*L
  have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hL : 0 < L := Real.log_pos hnR
  have hU1 : 1 ≤ U := hu1
  have hU : 0 < U := zero_lt_one.trans_le hU1
  have hb : 0 < b := sq_pos_of_pos hU
  have hcub : U^3 = L := by
    change (L^(1/3 : ℝ))^3 = L
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  have ht2 : 0 < t-2*b := by
    have hh := (div_le_iff₀ (sub_pos.mpr hητ)).mp huT
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg U)
    unfold t b
    rw [← hcub]
    nlinarith [hh', sq_pos_of_pos hU]
  have hg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1/2)) :
      (∑ j, logMoment p s (q j)) ≤ (θ+s*τ)*((1-δ)*L) := by
    have hpos : 0 ≤ θ+s*τ := add_nonneg hθ.1.le (mul_nonneg hs.1 hτ.le)
    exact (deletionTiltBudget_bounds hθ.1 hθ.2 hp q hs).trans
      (mul_le_mul_of_nonneg_left hbudget hpos)
  have hgHalf : (∑ j, logMoment p (1/2) (q j)) ≤ L := by
    apply (hg _ (by norm_num)).trans
    have hv : (1-δ)*L ≤ L := by nlinarith [mul_nonneg hδ.1.le hL.le]
    have hvn : 0 ≤ (1-δ)*L := mul_nonneg (by linarith [hδ.2]) hL.le
    have hf : θ+(1/2 : ℝ)*τ ≤ 1 := by dsimp [τ]; linarith [hθ.2]
    exact (mul_le_mul_of_nonneg_right hf hvn).trans (by simpa using hv)
  obtain ⟨s, hs, hm, hmatch⟩ := deletionTiltLaw_exists_driftMatch p hp q ht2
  let G := ∑ j, logMoment p s (q j)
  have htail := deletionTiltLaw_walkLowerBound p hp q hs hb hm hmatch
    (deletionTiltLaw_variance_budget p hp q hs hgHalf)
  have hratio : C*L/b^2 = C/U := by
    rw [← hcub]
    unfold b
    field_simp
  have hratio' : C/U ≤ (1/2 : ℝ) := (div_le_iff₀ hU).mpr (by linarith only [huC])
  have hQ : (1/2 : ℝ) ≤ 1-C*L/b^2 := by rw [hratio]; linarith
  have hLeak : (3/2 : ℝ)*b ≤ D*L/8 := by
    have hdu := (div_le_iff₀ hD).mp huD
    have hdu' := mul_le_mul_of_nonneg_right hdu (sq_nonneg U)
    unfold b
    rw [← hcub]
    nlinarith only [hdu']
  have hBig : U ≤ L := by
    have hUsq : 1 ≤ U^2 := by nlinarith [sq_nonneg (U-1)]
    have hh := mul_le_mul_of_nonneg_left hUsq hU.le
    rw [← hcub]
    nlinarith only [hh]
  have hln2 : Real.log 2 ≤ D*L/8 := by
    have hh := (div_le_iff₀ hD).mp huL
    have hh' := mul_le_mul_of_nonneg_right hBig hD.le
    linarith only [hh, hh']
  have hthird : 3*s*b ≤ (3/2 : ℝ)*b := by
    apply mul_le_mul_of_nonneg_right _ hb.le
    linarith [hs.2]
  have hη' : s*η ≤ D/4 := by
    have hh := mul_le_mul_of_nonneg_left hηD.le hs.1
    have hh' := mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ D/2 by positivity)
    linarith only [hh, hh']
  have hηL := mul_le_mul_of_nonneg_right hη' hL.le
  have hδs : 0 ≤ δ*s*τ*L := mul_nonneg (mul_nonneg (mul_nonneg hδ.1.le hs.1) hτ.le) hL.le
  have hG := hg s hs
  have he : (-θ+D/2)*L+Real.log 2 ≤ s*(t-3*b)-G := by
    change G ≤ (θ+s*τ)*((1-δ)*L) at hG
    unfold t
    have hD' : D = δ*θ := rfl
    nlinarith only [hG, hηL, hδs, hthird, hLeak, hln2, congrArg (fun x : ℝ => x*L) hD']
  change (n : ℝ)^(-θ+D/2) ≤ _
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hnR)]
  calc
    _ = (1/2 : ℝ)*Real.exp ((-θ+D/2)*L+Real.log 2) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      change Real.exp (L*(-θ+D/2)) = _
      rw [mul_comm L]
      ring
    _ ≤ (1/2 : ℝ)*Real.exp (s*(t-3*b)-G) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num)
    _ ≤ (1-C*L/b^2)*Real.exp (s*(t-3*b)-G) :=
      mul_le_mul_of_nonneg_right hQ (Real.exp_nonneg _)
    _ ≤ _ := htail

open Lean in
run_cmd do
  for decl in #[``measureReal_finsetAtoms, ``deletionTiltLaw_walkLowerBound, ``deletionTiltLaw_uniform_tail] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
