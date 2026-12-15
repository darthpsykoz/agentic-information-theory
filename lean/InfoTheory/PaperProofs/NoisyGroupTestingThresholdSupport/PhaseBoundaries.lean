import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.PhaseContinuity
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.PhaseEndpoints

/-! The unique critical sparsities and their order. -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- The unique deletion-optimal pool size at interior parameters. -/
noncomputable def deletionOptimizer {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (θ : Ioo (0 : ℝ) 1) : Icc (Real.log 2) 1 :=
  let hex := (rowDeletion_interior_maximizer θ.2 hp).exists
  ⟨hex.choose,hex.choose_spec.1.1.le,hex.choose_spec.1.2.le⟩

theorem deletionOptimizer_spec {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (θ : Ioo (0 : ℝ) 1) :
    (deletionOptimizer hp θ : ℝ) ∈ Ioo (Real.log 2) 1 ∧
    IsMaxOn (rowDeletion θ p) (Icc (Real.log 2) 1) (deletionOptimizer hp θ) ∧
    deriv (rowDeletion θ p) (deletionOptimizer hp θ) = 0 :=
  (rowDeletion_interior_maximizer θ.2 hp).exists.choose_spec

theorem deletionOptimizer_strictAnti {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    StrictAnti (deletionOptimizer hp) := by
  intro a b hab
  exact rowDeletion_maximizers_strictAnti a.2 b.2 hab hp (deletionOptimizer hp a).2
    (deletionOptimizer hp b).2 (deletionOptimizer_spec hp a).2.2 (deletionOptimizer_spec hp b).2.2

/-- Deletion surplus over the information constraint at a pool size. -/
noncomputable def phaseMargin (p θ x : ℝ) : ℝ :=
  rowDeletion θ p x - rowInformation p x/(1-θ)

private theorem phaseMargin_continuous {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (x : Ioo (0 : ℝ) 1 → Icc (Real.log 2) 1) (hx : Continuous x) :
    Continuous (fun t : Ioo (0 : ℝ) 1 => phaseMargin p t (x t)) := by
  let A := (Ioo (0 : ℝ) 1 ×ˢ Icc (Real.log 2) 1 : Set (ℝ × ℝ))
  let a := fun t : Ioo (0 : ℝ) 1 => (⟨⟨(t : ℝ),x t⟩,t.2,(x t).2⟩ : A)
  have hcoe := continuous_subtype_val.comp hx
  have ha : Continuous a := (continuous_subtype_val.prodMk hcoe).subtype_mk _
  have hc := (continuousOn_iff_continuous_domRestrict.mp (rowDeletion_joint_continuous hp)).comp ha
  have hI : Continuous (fun t : Ioo (0 : ℝ) 1 => rowInformation p (x t)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hct : ContinuousAt (fun t : Ioo (0 : ℝ) 1 => (x t : ℝ)) t := hcoe.continuousAt
    have hIt : ContinuousAt (rowInformation p) (x t : ℝ) :=
      (rowInformation_contDiffAt hp (hl.le.trans (x t).2.1)).continuousAt
    exact ContinuousAt.comp' (f := fun s : Ioo (0 : ℝ) 1 => (x s : ℝ)) hIt hct
  exact hc.sub (hI.div (continuous_const.sub continuous_subtype_val)
    (fun t => (sub_pos.mpr t.2.2).ne'))

private theorem atLeft_strictAnti {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    StrictAnti (fun θ : Ioo (0 : ℝ) 1 => phaseMargin p θ (Real.log 2)) := by
  intro a b hab
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF := rowDeletion_strictAnti_sparsity hp hl a.2 b.2 hab
  have hI : 0 < rowInformation p (Real.log 2) := rowInformation_positive hp le_rfl
  have h : (a : ℝ) < b := hab
  have hd := div_lt_div_of_pos_left hI (sub_pos.mpr b.2.2) (sub_lt_sub_left h 1)
  exact sub_lt_sub hF hd

private theorem atOptimum_strictAnti {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    StrictAnti (fun θ : Ioo (0 : ℝ) 1 => phaseMargin p θ (deletionOptimizer hp θ)) := by
  intro a b hab
  let x := deletionOptimizer hp a
  let y := deletionOptimizer hp b
  have hyx : (y : ℝ) < x := deletionOptimizer_strictAnti hp hab
  have hy := (Real.log_pos (by norm_num)).trans_le y.2.1
  have hF := (rowDeletion_strictAnti_sparsity hp hy a.2 b.2 hab).trans_le
    ((deletionOptimizer_spec hp a).2.1 y.2)
  have hI := rowInformation_strictAnti hp (mem_Ici.mpr y.2.1) (mem_Ici.mpr x.2.1) hyx
  have hxI := rowInformation_positive hp x.2.1
  have h : (a : ℝ) < b := hab
  have hd := (div_lt_div_of_pos_left hxI (sub_pos.mpr b.2.2) (sub_lt_sub_left h 1)).trans_le
    (div_le_div_of_nonneg_right hI.le (sub_nonneg.mpr b.2.2.le))
  exact sub_lt_sub hF hd

theorem phaseMargin_left_strict_lt_optimum {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (θ : Ioo (0 : ℝ) 1) :
    phaseMargin p θ (Real.log 2) < phaseMargin p θ (deletionOptimizer hp θ) := by
  let x := deletionOptimizer hp θ
  have hs := deletionOptimizer_spec hp θ
  have hx : (x : ℝ) ∈ Ioo (Real.log 2) 1 := hs.1
  have hmono := (rowDeletion_strictMono_strictAnti θ.2 hp x.2 hs.2.2).1
  have hF := hmono ⟨le_rfl,hx.1.le⟩ ⟨hx.1.le,le_rfl⟩ hx.1
  have hi := rowInformation_strictAnti hp (mem_Ici.mpr (le_refl (Real.log 2))) (mem_Ici.mpr hx.1.le) hx.1
  exact sub_lt_sub hF (div_lt_div_of_pos_right hi (sub_pos.mpr θ.2.2))

/-- The unique left-boundary and deletion-boundary roots are strictly
ordered inside the sparsity interval. -/
theorem phaseCriticalExponents {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    ∃ θ₀ θ₁ : Ioo (0 : ℝ) 1, θ₀ < θ₁ ∧
      (∀ t : Ioo (0 : ℝ) 1, phaseMargin p t (Real.log 2) = 0 ↔ t = θ₀) ∧
      (∀ t : Ioo (0 : ℝ) 1, phaseMargin p t (deletionOptimizer hp t) = 0 ↔ t = θ₁) := by
  let T := Ioo (0 : ℝ) 1
  letI : PreconnectedSpace T := Subtype.preconnectedSpace isPreconnected_Ioo
  let l := (⟨Real.log 2,le_rfl,(Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans
      (by norm_num)⟩ : Icc (Real.log 2) 1)
  let f := fun θ : T => phaseMargin p θ (Real.log 2)
  let g := fun θ : T => phaseMargin p θ (deletionOptimizer hp θ)
  have hf : Continuous f := phaseMargin_continuous hp (fun _ => l) continuous_const
  have hm : Continuous (deletionOptimizer hp) :=
    rowDeletion_argmax_continuous hp _ (fun t => (deletionOptimizer_spec hp t).2.1)
  have hg : Continuous g := phaseMargin_continuous hp _ hm
  obtain ⟨a,ha,ha'⟩ := rowDeletion_initial_sparsity_sign hp
  obtain ⟨b,hb,hb'⟩ := rowDeletion_terminal_sparsity_sign hp
  let a' : T := ⟨a,ha⟩
  let b' : T := ⟨b,hb⟩
  have hfa : 0 < f a' := sub_pos.mpr ha'
  have hfb : f b' < 0 := sub_neg.mpr (hb' _ l.2)
  have hga : 0 < g a' := hfa.trans (phaseMargin_left_strict_lt_optimum hp a')
  have hgb : g b' < 0 := sub_neg.mpr (hb' _ (deletionOptimizer hp b').2)
  obtain ⟨θ₀,hθ₀⟩ := intermediate_value_univ₂ hf continuous_const hfb.le hfa.le
  obtain ⟨θ₁,hθ₁⟩ := intermediate_value_univ₂ hg continuous_const hgb.le hga.le
  have h₀ : ∀ t, f t = 0 ↔ t = θ₀ := fun t => ⟨fun h =>
    (atLeft_strictAnti hp).injective (h.trans hθ₀.symm),fun h => h ▸ hθ₀⟩
  have h₁ : ∀ t, g t = 0 ↔ t = θ₁ := fun t => ⟨fun h =>
    (atOptimum_strictAnti hp).injective (h.trans hθ₁.symm),fun h => h ▸ hθ₁⟩
  have ht : θ₀ < θ₁ := by
    by_contra! h
    have hle := (atOptimum_strictAnti hp).antitone h
    have hgt := phaseMargin_left_strict_lt_optimum hp θ₀
    change f θ₀ < g θ₀ at hgt
    change g θ₀ ≤ g θ₁ at hle
    rw [hθ₀] at hgt
    rw [hθ₁] at hle
    exact (not_le_of_gt hgt) hle
  exact ⟨θ₀,θ₁,ht,h₀,h₁⟩

noncomputable def informationCriticalExponent {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    Ioo (0 : ℝ) 1 := (phaseCriticalExponents hp).choose

noncomputable def deletionCriticalExponent {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    Ioo (0 : ℝ) 1 := (phaseCriticalExponents hp).choose_spec.choose

theorem criticalExponents_spec {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    let θ₀ := informationCriticalExponent hp
    let θ₁ := deletionCriticalExponent hp
    θ₀ < θ₁ ∧
      (∀ t : Ioo (0 : ℝ) 1, phaseMargin p t (Real.log 2) = 0 ↔ t = θ₀) ∧
      (∀ t : Ioo (0 : ℝ) 1, phaseMargin p t (deletionOptimizer hp t) = 0 ↔ t = θ₁) :=
  (phaseCriticalExponents hp).choose_spec.choose_spec

theorem criticalExponents_signs {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (θ : Ioo (0 : ℝ) 1) :
    let θ₀ := informationCriticalExponent hp
    let θ₁ := deletionCriticalExponent hp
    (θ ≤ θ₀ ↔ 0 ≤ phaseMargin p θ (Real.log 2)) ∧
      (θ₀ < θ ↔ phaseMargin p θ (Real.log 2) < 0) ∧
      (θ < θ₁ ↔ 0 < phaseMargin p θ (deletionOptimizer hp θ)) ∧
      (θ₁ ≤ θ ↔ phaseMargin p θ (deletionOptimizer hp θ) ≤ 0) := by
  intro θ₀ θ₁
  obtain ⟨_,h₀,h₁⟩ := criticalExponents_spec hp
  have hleft : phaseMargin p θ₀ (Real.log 2) = 0 := (h₀ θ₀).mpr rfl
  have hright : phaseMargin p θ₁ (deletionOptimizer hp θ₁) = 0 := (h₁ θ₁).mpr rfl
  have ha := atLeft_strictAnti hp
  have hb := atOptimum_strictAnti hp
  have hI : θ₀ < θ ↔ phaseMargin p θ (Real.log 2) < 0 := by
    simpa only [hleft] using (ha.lt_iff_gt (a := θ) (b := θ₀)).symm
  have hD : θ < θ₁ ↔ 0 < phaseMargin p θ (deletionOptimizer hp θ) := by
    simpa only [hright] using (hb.lt_iff_gt (a := θ₁) (b := θ)).symm
  exact ⟨by simpa only [not_lt] using not_congr hI,hI,hD,by simpa only [not_lt] using not_congr hD⟩

theorem deletionOptimizer_strict_global {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (θ : Ioo (0 : ℝ) 1) {x : ℝ} (hx : 0 ≤ x) (hne : x ≠ deletionOptimizer hp θ) :
    rowDeletion θ p x < rowDeletion θ p (deletionOptimizer hp θ) := by
  let y := (deletionOptimizer hp θ : ℝ)
  let l := Real.log 2
  obtain ⟨hy,hmax,_⟩ := deletionOptimizer_spec hp θ
  have hl : l ≤ 1 := hy.1.le.trans hy.2.le
  have hclip : clip x ∈ Icc (Real.log 2) 1 := ⟨le_min hl (le_max_left _ _),min_le_left _ _⟩
  have hne' : clip x ≠ y := by
    intro h
    have hxl : l < x := by
      by_contra! hh
      change min 1 (max l x) = y at h
      rw [max_eq_left hh,min_eq_right hl] at h
      exact (not_le_of_gt hy.1) h.symm.le
    have hx₁ : x < 1 := by
      by_contra! hh
      change min 1 (max l x) = y at h
      rw [max_eq_right hxl.le,min_eq_left hh] at h
      exact (not_le_of_gt hy.2) h.le
    change min 1 (max l x) = y at h
    rw [max_eq_right hxl.le,min_eq_right hx₁.le] at h
    exact hne h
  have hle : rowDeletion θ p (clip x) ≤ rowDeletion θ p y := hmax hclip
  have hlt : rowDeletion θ p (clip x) < rowDeletion θ p y := by
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · have hmax' : IsMaxOn (rowDeletion θ p) (Icc l 1) (clip x) :=
        fun z hz => (hmax hz).trans_eq h.symm
      exact (hne' ((rowDeletion_concave θ.2 hp).2.2.eq_of_isMaxOn hmax' hmax hclip
        (deletionOptimizer hp θ).2)).elim
  exact (rowDeletion_le_clip θ.2 hp hx).trans_lt hlt

noncomputable def criticalExponentExtension
    (root : ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) (1/2) → Ioo (0 : ℝ) 1) (p : ℝ) : ℝ :=
  if hp : p ∈ Ioo (0 : ℝ) (1/2) then (root hp : ℝ) else 0

private theorem phaseRoot_tendsto_from_signs
    (root : ∀ {p : ℝ}, p ∈ Ioo (0 : ℝ) (1/2) → Ioo (0 : ℝ) 1)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (hleft : ∀ θ : Ioo (0 : ℝ) 1, (θ : ℝ) < c → ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ hp : p ∈ Ioo (0 : ℝ) (1/2), (θ : ℝ) ≤ root hp)
    (hright : ∀ θ : Ioo (0 : ℝ) 1, c < (θ : ℝ) → ∀ᶠ p : ℝ in 𝓝[>] 0,
      ∀ hp : p ∈ Ioo (0 : ℝ) (1/2), (root hp : ℝ) ≤ θ) :
    Tendsto (criticalExponentExtension root) (𝓝[>] 0) (𝓝 c) := by
  have hp₀ : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  have hp₁ : ∀ᶠ p : ℝ in 𝓝[>] 0, p < 1/2 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨θ,hθ₀,hθc⟩ := exists_between (max_lt ha hc.1)
    let t : Ioo (0 : ℝ) 1 := ⟨θ,(le_max_right _ _).trans_lt hθ₀,hθc.trans hc.2⟩
    filter_upwards [hleft t hθc,hp₀,hp₁] with p hp hp₀ hp₁
    have hpp : p ∈ Ioo (0 : ℝ) (1/2) := ⟨hp₀,hp₁⟩
    rw [criticalExponentExtension,dif_pos hpp]
    exact ((le_max_left _ _).trans_lt hθ₀).trans_le (hp hpp)
  · intro b hb
    obtain ⟨θ,hcθ,hθ₁⟩ := exists_between (lt_min hb hc.2)
    let t : Ioo (0 : ℝ) 1 := ⟨θ,hc.1.trans hcθ,hθ₁.trans_le (min_le_right _ _)⟩
    filter_upwards [hright t hcθ,hp₀,hp₁] with p hp hp₀ hp₁
    have hpp : p ∈ Ioo (0 : ℝ) (1/2) := ⟨hp₀,hp₁⟩
    rw [criticalExponentExtension,dif_pos hpp]
    exact (hp hpp).trans_lt (hθ₁.trans_le (min_le_left _ _))

noncomputable def noiselessPhaseMargin (θ : ℝ) : ℝ :=
  (Real.log 2)^2/θ-Real.log 2/(1-θ)

private theorem noiselessPhaseMargin_pos (θ : Ioo (0 : ℝ) 1)
    (h : (θ : ℝ) < Real.log 2/(1+Real.log 2)) : 0 < noiselessPhaseMargin θ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < 1+Real.log 2 := by positivity
  have hθ := (lt_div_iff₀ hb).mp h
  unfold noiselessPhaseMargin
  apply sub_pos.mpr
  apply (div_lt_div_iff₀ (sub_pos.mpr θ.2.2) θ.2.1).mpr
  have ht : (θ : ℝ) < Real.log 2*(1-θ) := by nlinarith only [hθ]
  nlinarith only [mul_lt_mul_of_pos_left ht hl]

private theorem noiselessPhaseMargin_neg (θ : Ioo (0 : ℝ) 1)
    (h : Real.log 2/(1+Real.log 2) < (θ : ℝ)) : noiselessPhaseMargin θ < 0 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < 1+Real.log 2 := by positivity
  have hθ := (div_lt_iff₀ hb).mp h
  unfold noiselessPhaseMargin
  apply sub_neg.mpr
  apply (div_lt_div_iff₀ θ.2.1 (sub_pos.mpr θ.2.2)).mpr
  have ht : Real.log 2*(1-θ) < (θ : ℝ) := by nlinarith only [hθ]
  nlinarith only [mul_lt_mul_of_pos_left ht hl]

/-- Continuity of the two pointwise surplus profiles at zero noise forces
both critical exponents to the noiseless transition. -/
theorem criticalExponents_tendsto_of_margins
    (hI : ∀ θ : Ioo (0 : ℝ) 1, Tendsto (fun p => phaseMargin p θ (Real.log 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (noiselessPhaseMargin θ)))
    (hD : ∀ θ : Ioo (0 : ℝ) 1, Tendsto
      (fun p : ℝ => if hp : p ∈ Ioo (0 : ℝ) (1/2) then phaseMargin p θ (deletionOptimizer hp θ) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (noiselessPhaseMargin θ))) :
    Tendsto (criticalExponentExtension (@informationCriticalExponent)) (𝓝[>] 0)
        (𝓝 (Real.log 2/(1+Real.log 2))) ∧
      Tendsto (criticalExponentExtension (@deletionCriticalExponent)) (𝓝[>] 0)
        (𝓝 (Real.log 2/(1+Real.log 2))) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : Real.log 2/(1+Real.log 2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hl (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  constructor
  · refine phaseRoot_tendsto_from_signs _ hc ?_ ?_
    · intro θ hθ
      filter_upwards [(hI θ).eventually_const_lt (noiselessPhaseMargin_pos θ hθ)] with p hp hp'
      exact (criticalExponents_signs hp' θ).1.mpr hp.le
    · intro θ hθ
      filter_upwards [(hI θ).eventually_lt_const (noiselessPhaseMargin_neg θ hθ)] with p hp hp'
      exact ((criticalExponents_signs hp' θ).2.1.mpr hp).le
  · refine phaseRoot_tendsto_from_signs _ hc ?_ ?_
    · intro θ hθ
      filter_upwards [(hD θ).eventually_const_lt (noiselessPhaseMargin_pos θ hθ)] with p hp hp'
      rw [dif_pos hp'] at hp
      exact ((criticalExponents_signs hp' θ).2.2.1.mpr hp).le
    · intro θ hθ
      filter_upwards [(hD θ).eventually_lt_const (noiselessPhaseMargin_neg θ hθ)] with p hp hp'
      rw [dif_pos hp'] at hp
      exact (criticalExponents_signs hp' θ).2.2.2.mpr hp.le

open Lean in
run_cmd do
  for decl in #[``deletionOptimizer_spec, ``deletionOptimizer_strictAnti,
      ``phaseMargin_left_strict_lt_optimum, ``phaseCriticalExponents,
      ``criticalExponents_spec, ``criticalExponents_signs, ``deletionOptimizer_strict_global,
      ``criticalExponents_tendsto_of_margins] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
