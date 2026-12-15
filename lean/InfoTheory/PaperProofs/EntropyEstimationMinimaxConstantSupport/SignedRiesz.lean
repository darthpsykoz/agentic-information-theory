import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic

/-! Signed Riesz representation for bounded real functionals on continuous
functions vanishing at infinity, via positive representation on compact support. -/

open Filter MeasureTheory Set
open scoped CompactlySupported ENNReal NNReal Pointwise Topology ZeroAtInfty

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

section PositiveDecomposition

variable {X : Type*} [TopologicalSpace X]

private noncomputable def upperEnvelope (L : C_c(X, ℝ) →ₗ[ℝ] ℝ) (f : C_c(X, ℝ)) : ℝ :=
  sSup (L '' Icc 0 f)

private theorem image_nonempty_of_nonneg (L : C_c(X, ℝ) →ₗ[ℝ] ℝ) {f : C_c(X, ℝ)} (hf : 0 ≤ f) :
    (L '' Icc 0 f).Nonempty :=
  ⟨L 0, ⟨0, ⟨le_rfl,hf⟩, rfl⟩⟩

private theorem upperEnvelope_nonneg (L : C_c(X, ℝ) →ₗ[ℝ] ℝ) {f : C_c(X, ℝ)}
    (hf : 0 ≤ f) (hb : BddAbove (L '' Icc 0 f)) :
    0 ≤ upperEnvelope L f := by
  rw [← L.map_zero]
  exact le_csSup hb ⟨0, ⟨le_rfl,hf⟩, rfl⟩

private theorem value_le_upperEnvelope (L : C_c(X, ℝ) →ₗ[ℝ] ℝ) {f : C_c(X, ℝ)}
    (hf : 0 ≤ f) (hb : BddAbove (L '' Icc 0 f)) :
    L f ≤ upperEnvelope L f :=
  le_csSup hb ⟨f, ⟨hf,le_rfl⟩, rfl⟩

private theorem upperEnvelope_add (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ f, 0 ≤ f → BddAbove (L '' Icc 0 f))
    {f g : C_c(X, ℝ)} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    upperEnvelope L (f+g) = upperEnvelope L f + upperEnvelope L g := by
  have he : L '' Icc 0 (f+g) = (L '' Icc 0 f) + (L '' Icc 0 g) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      let a := f ⊓ w
      let b := w-a
      have ha : a ∈ Icc 0 f := ⟨le_inf hf hw.1, inf_le_left⟩
      have hb' : b ∈ Icc 0 g := by
        refine ⟨sub_nonneg.mpr inf_le_right, ?_⟩
        intro t
        have hgw := hw.2 t
        have hgt := hg t
        simp only [b, a, CompactlySupportedContinuousMap.sub_apply,
          CompactlySupportedContinuousMap.inf_apply]
        change w t ≤ f t + g t at hgw
        change 0 ≤ g t at hgt
        by_cases h : f t ≤ w t
        · rw [min_eq_left h]
          linarith
        · rw [min_eq_right (le_of_not_ge h)]
          linarith
      exact Set.mem_add.mpr ⟨L a, ⟨a,ha,rfl⟩, L b, ⟨b,hb',rfl⟩,
        (L.map_add a b).symm.trans (congrArg L (show a+b=w by dsimp [b]; abel))⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb', rfl⟩, rfl⟩
      exact ⟨a+b, ⟨add_nonneg ha.1 hb'.1, add_le_add ha.2 hb'.2⟩, L.map_add a b⟩
  rw [upperEnvelope, he, csSup_add (image_nonempty_of_nonneg L hf) (hb f hf)
    (image_nonempty_of_nonneg L hg) (hb g hg)]
  rfl

private theorem upperEnvelope_smul_pos (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ f, 0 ≤ f → BddAbove (L '' Icc 0 f))
    {f : C_c(X, ℝ)} (hf : 0 ≤ f) {c : ℝ} (hc : 0 < c) :
    upperEnvelope L (c • f) = c * upperEnvelope L f := by
  let e : ℝ ≃o ℝ := OrderIso.mulLeft₀ c hc
  have he : L '' Icc 0 (c • f) = e '' (L '' Icc 0 f) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      let u : C_c(X, ℝ) := c⁻¹ • w
      have hu : u ∈ Icc 0 f := by
        constructor
        · intro t
          change 0 ≤ c⁻¹*w t
          exact mul_nonneg (inv_nonneg.mpr hc.le) (hw.1 t)
        · intro t
          have h := hw.2 t
          change w t ≤ c*f t at h
          change c⁻¹*w t ≤ f t
          rw [mul_comm (c⁻¹), ← div_eq_mul_inv]
          exact (div_le_iff₀ hc).2 (by simpa [mul_comm] using h)
      refine ⟨L u, ⟨u,hu,rfl⟩, ?_⟩
      change c * L (c⁻¹ • w) = L w
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      refine ⟨c • w, ⟨?_, ?_⟩, ?_⟩
      · intro t
        exact mul_nonneg hc.le (hw.1 t)
      · intro t
        exact mul_le_mul_of_nonneg_left (hw.2 t) hc.le
      · exact L.map_smul c w
  rw [upperEnvelope, he, ← e.map_csSup' (image_nonempty_of_nonneg L hf) (hb f hf)]
  rfl

private theorem upperEnvelope_zero (L : C_c(X, ℝ) →ₗ[ℝ] ℝ) :
    upperEnvelope L 0 = 0 := by simp [upperEnvelope]

private noncomputable def positiveExtension (L : C_c(X, ℝ) →ₗ[ℝ] ℝ) (f : C_c(X, ℝ)) : ℝ :=
  upperEnvelope L (f ⊔ 0) - upperEnvelope L ((-f) ⊔ 0)

private theorem positiveExtension_of_nonneg (L : C_c(X, ℝ) →ₗ[ℝ] ℝ) {f : C_c(X, ℝ)}
    (hf : 0 ≤ f) : positiveExtension L f = upperEnvelope L f := by
  rw [positiveExtension, sup_eq_left.mpr hf, sup_eq_right.mpr (neg_nonpos.mpr hf), upperEnvelope_zero,
    sub_zero]

private theorem positiveExtension_neg (L : C_c(X, ℝ) →ₗ[ℝ] ℝ) (f : C_c(X, ℝ)) :
    positiveExtension L (-f) = -positiveExtension L f := by
  simp only [positiveExtension, neg_neg]
  ring

private theorem positiveExtension_add (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ f, 0 ≤ f → BddAbove (L '' Icc 0 f)) (f g : C_c(X, ℝ)) :
    positiveExtension L (f+g) = positiveExtension L f + positiveExtension L g := by
  have he : ((f+g) ⊔ 0) + ((-f) ⊔ 0) + ((-g) ⊔ 0) =
      ((-(f+g)) ⊔ 0) + (f ⊔ 0) + (g ⊔ 0) := by
    ext t
    simp only [CompactlySupportedContinuousMap.add_apply, CompactlySupportedContinuousMap.sup_apply,
      CompactlySupportedContinuousMap.neg_apply, CompactlySupportedContinuousMap.zero_apply]
    simp only [max_def]
    split_ifs <;> linarith
  have ht := congrArg (upperEnvelope L) he
  have hu (u : C_c(X, ℝ)) : 0 ≤ u ⊔ 0 := le_sup_right
  rw [upperEnvelope_add L hb (add_nonneg (hu (f+g)) (hu (-f))) (hu (-g)),
    upperEnvelope_add L hb (hu (f+g)) (hu (-f)),
    upperEnvelope_add L hb (add_nonneg (hu (-(f+g))) (hu f)) (hu g),
    upperEnvelope_add L hb (hu (-(f+g))) (hu f)] at ht
  unfold positiveExtension
  linarith

private theorem positiveExtension_smul_pos (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ f, 0 ≤ f → BddAbove (L '' Icc 0 f)) (f : C_c(X, ℝ)) {c : ℝ} (hc : 0 < c) :
    positiveExtension L (c • f) = c * positiveExtension L f := by
  have he (g : C_c(X, ℝ)) : (c • g) ⊔ 0 = c • (g ⊔ 0) := by
    ext t
    simp only [CompactlySupportedContinuousMap.sup_apply, CompactlySupportedContinuousMap.smul_apply,
      CompactlySupportedContinuousMap.zero_apply, smul_eq_mul]
    rw [mul_sup₀ hc.le, mul_zero]
  have hn : -(c • f) = c • (-f) := (smul_neg c f).symm
  have hu (u : C_c(X, ℝ)) : 0 ≤ u ⊔ 0 := le_sup_right
  rw [positiveExtension, he f, hn, he (-f),
    upperEnvelope_smul_pos L hb (hu f) hc, upperEnvelope_smul_pos L hb (hu (-f)) hc]
  unfold positiveExtension
  ring

private theorem positiveExtension_smul (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ f, 0 ≤ f → BddAbove (L '' Icc 0 f)) (f : C_c(X, ℝ)) (c : ℝ) :
    positiveExtension L (c • f) = c • positiveExtension L f := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have he : c • f = -((-c) • f) := by
      ext t
      simp [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul]
    rw [he, positiveExtension_neg,
      positiveExtension_smul_pos L hb f (neg_pos.mpr hc), smul_eq_mul]
    ring
  · simp [positiveExtension, upperEnvelope_zero]
  · exact positiveExtension_smul_pos L hb f hc

private noncomputable def positiveExtensionLinear (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ f, 0 ≤ f → BddAbove (L '' Icc 0 f)) : C_c(X, ℝ) →ₗ[ℝ] ℝ where
  toFun := positiveExtension L
  map_add' := positiveExtension_add L hb
  map_smul' := fun c f => positiveExtension_smul L hb f c

private noncomputable def positiveExtensionPos (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ f, 0 ≤ f → BddAbove (L '' Icc 0 f)) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := positiveExtensionLinear L hb
  monotone' := by
    intro f g hfg
    have h : 0 ≤ positiveExtensionLinear L hb (g-f) := by
      change 0 ≤ positiveExtension L (g-f)
      rw [positiveExtension_of_nonneg L (sub_nonneg.mpr hfg)]
      exact upperEnvelope_nonneg L (sub_nonneg.mpr hfg) (hb _ (sub_nonneg.mpr hfg))
    rwa [map_sub, sub_nonneg] at h

private noncomputable def positiveExtensionNeg (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hb : ∀ f, 0 ≤ f → BddAbove (L '' Icc 0 f)) : C_c(X, ℝ) →ₚ[ℝ] ℝ where
  toLinearMap := positiveExtensionLinear L hb - L
  monotone' := by
    intro f g hfg
    have h : 0 ≤ (positiveExtensionLinear L hb - L) (g-f) := by
      change 0 ≤ positiveExtension L (g-f) - L (g-f)
      rw [positiveExtension_of_nonneg L (sub_nonneg.mpr hfg), sub_nonneg]
      exact value_le_upperEnvelope L (sub_nonneg.mpr hfg) (hb _ (sub_nonneg.mpr hfg))
    rwa [map_sub, sub_nonneg] at h

end PositiveDecomposition

section RieszRepresentation

variable {X : Type*} [TopologicalSpace X]

private noncomputable def restrictCompact (L : C₀(X, ℝ) →L[ℝ] ℝ) : C_c(X, ℝ) →ₗ[ℝ] ℝ where
  toFun f := L (f : C₀(X, ℝ))
  map_add' f g := by
    have he : ((f+g : C_c(X, ℝ)) : C₀(X, ℝ)) = (f : C₀(X, ℝ)) + (g : C₀(X, ℝ)) := by
      ext x
      rfl
    exact (congrArg L he).trans (map_add L _ _)
  map_smul' r f := by
    have he : ((r • f : C_c(X, ℝ)) : C₀(X, ℝ)) = r • (f : C₀(X, ℝ)) := by
      ext x
      rfl
    exact (congrArg L he).trans (map_smul L _ _)

private theorem norm_compact_of_mem_Icc {f g : C_c(X, ℝ)} (hg : g ∈ Icc 0 f) :
    ‖(g : C₀(X, ℝ))‖ ≤ ‖(f : C₀(X, ℝ))‖ := by
  change ‖(g : C₀(X, ℝ)).toBCF‖ ≤ ‖(f : C₀(X, ℝ))‖
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).2
  intro x
  change ‖g x‖ ≤ ‖(f : C₀(X, ℝ))‖
  rw [Real.norm_of_nonneg (hg.1 x)]
  exact (hg.2 x).trans (BoundedContinuousFunction.apply_le_norm ((f : C₀(X, ℝ)).toBCF) x)

private theorem norm_compact_of_bounds {f : C_c(X, ℝ)} (hf : 0 ≤ f)
    (h₁ : ∀ x, f x ≤ 1) : ‖(f : C₀(X, ℝ))‖ ≤ 1 := by
  change ‖(f : C₀(X, ℝ)).toBCF‖ ≤ 1
  apply (BoundedContinuousFunction.norm_le zero_le_one).2
  intro x
  change ‖f x‖ ≤ 1
  rw [Real.norm_of_nonneg (hf x)]
  exact h₁ x

private theorem restrictCompact_upper_bound (L : C₀(X, ℝ) →L[ℝ] ℝ) {f g : C_c(X, ℝ)}
    (hg : g ∈ Icc 0 f) : restrictCompact L g ≤ ‖L‖ * ‖(f : C₀(X, ℝ))‖ :=
  (le_abs_self _).trans ((L.le_opNorm (g : C₀(X, ℝ))).trans
    (mul_le_mul_of_nonneg_left (norm_compact_of_mem_Icc hg) (norm_nonneg _)))

private theorem restrictCompact_bddAbove (L : C₀(X, ℝ) →L[ℝ] ℝ)
    (f : C_c(X, ℝ)) : BddAbove (restrictCompact L '' Icc 0 f) :=
  ⟨‖L‖ * ‖(f : C₀(X, ℝ))‖, by
    rintro _ ⟨g, hg, rfl⟩
    exact restrictCompact_upper_bound L hg⟩

private theorem envelope_compact_le (L : C₀(X, ℝ) →L[ℝ] ℝ) {f : C_c(X, ℝ)} (hf : 0 ≤ f) :
    upperEnvelope (restrictCompact L) f ≤ ‖L‖ * ‖(f : C₀(X, ℝ))‖ := by
  apply csSup_le (image_nonempty_of_nonneg _ hf)
  rintro _ ⟨g, hg, rfl⟩
  exact restrictCompact_upper_bound L hg

variable [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem rieszMeasure_finite_of_bounded (L : C_c(X, ℝ) →ₚ[ℝ] ℝ) (B : ℝ)
    (hB : ∀ f : C_c(X, ℝ), 0 ≤ f → (∀ x, f x ≤ 1) → L f ≤ B) :
    IsFiniteMeasure (RealRMK.rieszMeasure L) := by
  refine ⟨lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))⟩
  rw [isOpen_univ.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun _ => iSup_le fun hK => ?_
  obtain ⟨f, hfK, hfc, _, hfb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK
    isOpen_univ (subset_univ K)
  let g : C_c(X, ℝ) := ⟨f, hfc⟩
  exact (RealRMK.rieszMeasure_le_of_eq_one L (f := g) (fun x => (hfb x).1) hK hfK).trans
    (ENNReal.ofReal_le_ofReal (hB g (fun x => (hfb x).1) (fun x => (hfb x).2)))

private theorem riesz_representation_compact (L : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ f : C_c(X, ℝ), L (f : C₀(X, ℝ)) = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  let Lc := restrictCompact L
  let hb (f : C_c(X, ℝ)) (_ : 0 ≤ f) := restrictCompact_bddAbove L f
  let P := positiveExtensionPos Lc hb
  let N := positiveExtensionNeg Lc hb
  have hP (f : C_c(X, ℝ)) (hf : 0 ≤ f) (h₁ : ∀ x, f x ≤ 1) : P f ≤ ‖L‖ := by
    change positiveExtension Lc f ≤ ‖L‖
    rw [positiveExtension_of_nonneg Lc hf]
    exact (envelope_compact_le L hf).trans
      (mul_le_of_le_one_right L.opNorm_nonneg (norm_compact_of_bounds hf h₁))
  have hN (f : C_c(X, ℝ)) (hf : 0 ≤ f) (h₁ : ∀ x, f x ≤ 1) : N f ≤ 2*‖L‖ := by
    have hf' : |Lc f| ≤ ‖L‖ :=
      (L.le_opNorm (f : C₀(X, ℝ))).trans
        (mul_le_of_le_one_right L.opNorm_nonneg (norm_compact_of_bounds hf h₁))
    have h := (abs_le.mp hf').1
    have h' := hP f hf h₁
    change P f - Lc f ≤ _
    linarith
  refine ⟨RealRMK.rieszMeasure P, RealRMK.rieszMeasure N, rieszMeasure_finite_of_bounded P _ hP,
    rieszMeasure_finite_of_bounded N _ hN, fun f => ?_⟩
  rw [RealRMK.integral_rieszMeasure, RealRMK.integral_rieszMeasure]
  change Lc f = positiveExtension Lc f - (positiveExtension Lc f - Lc f)
  ring

/-- On a compact domain the positive Riesz components can be chosen with
combined mass bounded by the original operator norm. -/
theorem exists_riesz_pair_compact_mass [CompactSpace X]
    (L : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      μ univ + ν univ ≤ ENNReal.ofReal ‖L‖ ∧
      ∀ f : C₀(X, ℝ), L f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  let e : C_c(X, ℝ) := ⟨ContinuousMap.const X 1, HasCompactSupport.of_compactSpace _⟩
  let Lc := restrictCompact L
  let hb (f : C_c(X, ℝ)) (_ : 0 ≤ f) := restrictCompact_bddAbove L f
  let P := positiveExtensionPos Lc hb
  let N := positiveExtensionNeg Lc hb
  let μ := RealRMK.rieszMeasure P
  let ν := RealRMK.rieszMeasure N
  have he : (0 : C_c(X, ℝ)) ≤ e := fun _ => zero_le_one
  have he₁ (x : X) : e x = 1 := rfl
  have hμ : μ univ ≤ ENNReal.ofReal (P e) :=
    RealRMK.rieszMeasure_le_of_eq_one P (f := e) he isCompact_univ (fun x _ => he₁ x)
  have hν : ν univ ≤ ENNReal.ofReal (N e) :=
    RealRMK.rieszMeasure_le_of_eq_one N (f := e) he isCompact_univ (fun x _ => he₁ x)
  have hP0 : 0 ≤ P e := by simpa using P.monotone' he
  have hN0 : 0 ≤ N e := by simpa using N.monotone' he
  have hsum : P e+N e ≤ ‖L‖ := by
    have h : upperEnvelope Lc e ≤ (‖L‖+Lc e)/2 := by
      apply csSup_le (image_nonempty_of_nonneg Lc he)
      rintro _ ⟨g,hg,rfl⟩
      let f : C_c(X, ℝ) := (2 : ℝ) • g-e
      have hn : ‖(f : C₀(X, ℝ))‖ ≤ 1 := by
        change ‖(f : C₀(X, ℝ)).toBCF‖ ≤ 1
        apply (BoundedContinuousFunction.norm_le zero_le_one).2
        intro x
        change ‖2*g x-e x‖ ≤ 1
        rw [Real.norm_eq_abs]
        have hx₀ : 0 ≤ g x := hg.1 x
        have hx₁ : g x ≤ e x := hg.2 x
        rw [abs_le, he₁ x]
        exact ⟨by linarith, by linarith [he₁ x]⟩
      have h := (le_abs_self (L (f : C₀(X, ℝ)))).trans ((L.le_opNorm _).trans
        (mul_le_of_le_one_right L.opNorm_nonneg hn))
      have ha : L (f : C₀(X, ℝ)) = 2*Lc g-Lc e := by
        change Lc ((2 : ℝ) • g-e) = _
        simp [smul_eq_mul]
      linarith [h,ha]
    change positiveExtension Lc e + (positiveExtension Lc e - Lc e) ≤ _
    rw [positiveExtension_of_nonneg _ he]
    linarith
  refine ⟨μ,ν,⟨hμ.trans_lt ENNReal.ofReal_lt_top⟩,⟨hν.trans_lt ENNReal.ofReal_lt_top⟩,?_,?_⟩
  · exact (add_le_add hμ hν).trans
      ((ENNReal.ofReal_add hP0 hN0).ge.trans (ENNReal.ofReal_le_ofReal hsum))
  · intro f
    let g : C_c(X, ℝ) := ⟨f.toContinuousMap, HasCompactSupport.of_compactSpace _⟩
    have hg : (g : C₀(X, ℝ)) = f := by ext; rfl
    rw [← hg]
    rw [show (∫ x, (g : C₀(X, ℝ)) x ∂μ) = P g from RealRMK.integral_rieszMeasure P g,
      show (∫ x, (g : C₀(X, ℝ)) x ∂ν) = N g from RealRMK.integral_rieszMeasure N g]
    change Lc g = positiveExtension Lc g - (positiveExtension Lc g-Lc g)
    ring

omit [MeasurableSpace X] [BorelSpace X] in
private theorem compactInC0_dense [Nonempty X] :
    DenseRange (fun f : C_c(X, ℝ) => (f : C₀(X, ℝ))) := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.mp
    (tendsto_def.mp (zero_at_infty f) _ (Metric.closedBall_mem_nhds (0 : ℝ) hhalf))
  obtain ⟨χ, hχ, hχc, _, hχb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK
    isOpen_univ (subset_univ K)
  let g : C_c(X, ℝ) := ⟨χ * f.toContinuousMap, HasCompactSupport.mul_right hχc⟩
  refine ⟨(g : C₀(X, ℝ)), ⟨g, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  suffices hn : ‖(f - (g : C₀(X, ℝ))).toBCF‖ ≤ ε / 2 from hn.trans_lt (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le hhalf.le).2
  intro x
  have he : (f - (g : C₀(X, ℝ))).toBCF x = f x - χ x * f x := rfl
  rw [he]
  by_cases hx : x ∈ K
  · rw [show χ x = 1 from hχ hx, one_mul, sub_self, norm_zero]
    exact hhalf.le
  · have hf : ‖f x‖ ≤ ε / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hKc hx
    have hχ' : ‖1 - χ x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hχb x).2)]
      linarith [(hχb x).1]
    rw [← one_sub_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ').trans hf

private noncomputable def integrateC0 (μ : Measure X) [IsFiniteMeasure μ] :
    C₀(X, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x ∂μ
      map_add' := fun f g => integral_add (f.toBCF.integrable μ) (g.toBCF.integrable μ)
      map_smul' := fun c f => integral_smul c (fun x => f x) } (μ.real univ) (by
        intro f
        change ‖∫ x, f x ∂μ‖ ≤ μ.real univ * ‖f‖
        rw [mul_comm]
        exact norm_integral_le_of_norm_le_const
          (Eventually.of_forall fun x => f.toBCF.norm_coe_le_norm x))

private theorem riesz_representation_pair [Nonempty X] (L : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ μ ν : Measure X, IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
      ∀ f : C₀(X, ℝ), L f = (∫ x, f x ∂μ) - ∫ x, f x ∂ν := by
  obtain ⟨μ, ν, hμ, hν, h⟩ := riesz_representation_compact L
  refine ⟨μ, ν, hμ, hν, fun f => ?_⟩
  let F := integrateC0 μ - integrateC0 ν
  change L f = F f
  have hclosed : IsClosed {f | L f = F f} := isClosed_eq L.continuous F.continuous
  have hsub : range (fun g : C_c(X, ℝ) => (g : C₀(X, ℝ))) ⊆ {f | L f = F f} := by
    rintro _ ⟨g, rfl⟩
    exact h g
  exact closure_minimal hsub hclosed (compactInC0_dense f)

open VectorMeasure in
/-- The signed Riesz representation required by the entropy duality. The signed
integral is expressed through the actual Jordan positive and negative parts. -/
theorem exists_signedRiesz_zeroAtInfty [Nonempty X] (L : C₀(X, ℝ) →L[ℝ] ℝ) :
    ∃ σ : SignedMeasure X, ∀ f : C₀(X, ℝ),
      L f = (∫ x, f x ∂σ.toJordanDecomposition.posPart) -
        ∫ x, f x ∂σ.toJordanDecomposition.negPart := by
  obtain ⟨μ, ν, hμ, hν, h⟩ := riesz_representation_pair L
  let σ : SignedMeasure X := μ.toSignedMeasure - ν.toSignedMeasure
  refine ⟨σ, fun f => ?_⟩
  let J := σ.toJordanDecomposition
  have hfi (m : Measure X) [IsFiniteMeasure m] : m.toSignedMeasure.Integrable f := by
    change Integrable (fun x => f x) m.toSignedMeasure.variation
    rw [Measure.variation_toSignedMeasure]
    exact f.toBCF.integrable m
  have hsub (m n : Measure X) [IsFiniteMeasure m] [IsFiniteMeasure n] :
      (∫ x, f x ∂m) - (∫ x, f x ∂n) = ∫ᵛ x, f x ∂<•(m.toSignedMeasure - n.toSignedMeasure) := by
    rw [VectorMeasure.integral_sub_vectorMeasure (hfi m) (hfi n),
      VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure]
  calc
    L f = (∫ x, f x ∂μ) - (∫ x, f x ∂ν) := h f
    _ = ∫ᵛ x, f x ∂<•σ := hsub μ ν
    _ = ∫ᵛ x, f x ∂<•(J.posPart.toSignedMeasure - J.negPart.toSignedMeasure) :=
      congrArg (fun σ' : SignedMeasure X => ∫ᵛ x, f x ∂<•σ')
        (SignedMeasure.toSignedMeasure_toJordanDecomposition σ).symm
    _ = _ := (hsub J.posPart J.negPart).symm

end RieszRepresentation

run_cmd do
  let axioms ← Lean.collectAxioms ``exists_riesz_pair_compact_mass
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_riesz_pair_compact_mass depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
