import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.OptimizedDeletionDerivatives

/-! Parameter continuity and strict monotonicity of the optimized deletion law. -/

open Set Filter
open scoped Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- Joint continuity of the optimized row deletion objective in sparsity
and pool size, at any fixed interior BSC noise. -/
theorem rowDeletion_joint_continuous {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) :
    ContinuousOn (fun a : ℝ × ℝ => rowDeletion a.1 p a.2)
      (Ioo (0 : ℝ) 1 ×ˢ Icc (Real.log 2) 1) := by
  rw [continuousOn_iff_continuous_restrict]
  let A := (Ioo (0 : ℝ) 1 ×ˢ Icc (Real.log 2) 1 : Set (ℝ × ℝ))
  let U := Icc (0 : ℝ) (1/2)
  let J (a : A) (s : U) := a.1.2 * logMoment p s (Real.exp (-a.1.2)) /
    (a.1.1+(s : ℝ)*(1-a.1.1))
  letI : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  have hj : Continuous (Function.uncurry J) := by
    let x := fun z : A × U => z.1.1.2
    let θ := fun z : A × U => z.1.1.1
    let s := fun z : A × U => (z.2 : ℝ)
    have hcX : Continuous x := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    have hcθ : Continuous θ := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hcs : Continuous s := continuous_subtype_val.comp continuous_snd
    have hm : Continuous (fun z : A × U => 1-Real.exp (-x z)*tiltGain p (s z)) := by
      unfold tiltGain
      fun_prop
    have hm' (z : A × U) : 0 < 1-Real.exp (-x z)*tiltGain p (s z) := by
      have hx : 0 < x z := (Real.log_pos (by norm_num)).trans_le z.1.2.2.1
      have hg := tiltGain_mem_Ico hp z.2.2
      apply sub_pos.mpr
      exact (mul_le_of_le_one_left hg.1
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))).trans_lt hg.2
    have hb (z : A × U) : 0 < θ z+s z*(1-θ z) :=
      add_pos_of_pos_of_nonneg z.1.2.1.1
        (mul_nonneg z.2.2.1 (sub_nonneg.mpr z.1.2.1.2.le))
    exact (hcX.mul (hm.log (fun z => (hm' z).ne')).neg).div (by fun_prop) (fun z => (hb z).ne')
  have hh : Continuous (fun a : A => sSup (J a '' (univ : Set U))) :=
    (isCompact_univ : IsCompact (univ : Set U)).continuous_sSup (f := J) hj
  convert hh using 1
  ext a
  unfold Set.domRestrict rowDeletion
  have hSet : ((fun s : ℝ => a.1.2*logMoment p s (Real.exp (-a.1.2)) /
      (a.1.1+s*(1-a.1.1))) '' U) = J a '' (univ : Set U) := by
    ext r
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,hs⟩,mem_univ _,rfl⟩
    · rintro ⟨s,_,rfl⟩
      exact ⟨s,s.prop,rfl⟩
  exact congrArg sSup hSet

/-- At each positive pool size the optimized deletion exponent strictly
decreases as the sparsity exponent increases. -/
theorem rowDeletion_strictAnti_sparsity {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hx : 0 < x) :
    StrictAntiOn (fun θ => rowDeletion θ p x) (Ioo (0 : ℝ) 1) := by
  intro θ₁ h₁ θ₂ h₂ hθ
  obtain ⟨S₁,_,hS₁⟩ := rowDeletion_unique_smooth_tilt h₁.1 h₁.2 hp.1 hp.2
  obtain ⟨S₂,_,hS₂⟩ := rowDeletion_unique_smooth_tilt h₂.1 h₂.2 hp.1 hp.2
  obtain ⟨hs₁,_,hF₁,hm₁⟩ := hS₁ x hx
  obtain ⟨hs₂,_,hF₂,_⟩ := hS₂ x hx
  let s := S₂ x
  let q := Real.exp (-x)
  let b₁ := θ₁+s*(1-θ₁)
  let b₂ := θ₂+s*(1-θ₂)
  have hB₁ : 0 < b₁ := add_pos_of_pos_of_nonneg h₁.1
    (mul_nonneg hs₂.1.le (sub_nonneg.mpr h₁.2.le))
  have hBB : b₁ < b₂ := by
    have h := mul_pos (sub_pos.mpr hθ) (show 0 < 1-s by dsimp [s]; linarith [hs₂.2])
    dsimp [b₁,b₂]
    nlinarith only [h]
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩
  have ha := tiltGain_mem_Ioo hp hs₂
  have hz : 0 < 1-q*tiltGain p s :=
    sub_pos.mpr ((mul_le_of_le_one_left ha.1.le hq.2.le).trans_lt ha.2)
  have hg : 0 < logMoment p s q :=
    neg_pos.mpr (Real.log_neg hz (sub_lt_self _ (mul_pos hq.1 ha.1)))
  have hJ : x*normalizedLogMoment θ₂ p q s < x*normalizedLogMoment θ₁ p q s := by
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hg hB₁ hBB) hx
  have hbound : x*normalizedLogMoment θ₁ p q s ≤ rowDeletion θ₁ p x := by
    by_cases he : s = S₁ x
    · exact (by simpa only [he] using hF₁.symm.le)
    · exact (hm₁ s ⟨hs₂.1.le,hs₂.2.le⟩ he).le.trans (by rw [hF₁])
  exact hF₂.trans_lt (hJ.trans_le hbound)

private theorem continuous_unique_argmax {A X : Type*} [TopologicalSpace A] [MetricSpace X]
    [CompactSpace X] {f : A → X → ℝ} (hf : Continuous (Function.uncurry f))
    (m : A → X) (hmax : ∀ a x, x ≠ m a → f a x < f a (m a)) : Continuous m := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  let K := (Metric.ball (m a) ε)ᶜ
  have hK : IsCompact K := Metric.isOpen_ball.isClosed_compl.isCompact
  rcases Set.eq_empty_or_nonempty K with hK0 | hK0
  · exact Eventually.of_forall fun b => by
      by_contra! hb
      have hh : m b ∈ K := by simpa [K,Metric.mem_ball,not_lt] using hb
      simp [hK0] at hh
  · let F := fun b => sSup (f b '' K)
    have hF : Continuous F := hK.continuous_sSup hf
    have hf0 : Continuous (fun b => f b (m a)) := hf.comp (continuous_id.prodMk continuous_const)
    obtain ⟨x,hx,hFx,_⟩ := hK.exists_sSup_image_eq_and_ge hK0
      (show Continuous (f a) from hf.comp (.prodMk_right a)).continuousOn
    have hxa : x ≠ m a := fun h => by
      have hx' : m a ∈ K := h ▸ hx
      simpa [K,Metric.mem_ball,hε] using hx'
    have hlt : F a < f a (m a) := hFx.trans_lt (hmax a x hxa)
    filter_upwards [hF.continuousAt.eventually_lt hf0.continuousAt hlt] with b hb
    by_contra! hbad
    have hm : m b ∈ K := by simpa [K,Metric.mem_ball,not_lt] using hbad
    have hle : f b (m b) ≤ F b := le_csSup
      (hK.bddAbove_image (show Continuous (f b) from hf.comp (.prodMk_right b)).continuousOn)
      (mem_image_of_mem _ hm)
    have hcmp : f b (m a) ≤ f b (m b) := by
      by_cases he : m a = m b
      · rw [he]
      · exact (hmax b _ he).le
    exact (not_lt_of_ge (hcmp.trans hle)) hb

set_option maxHeartbeats 1600000 in
/-- The unique deletion-optimal pool size depends continuously on
sparsity. Its domain is the exact open parameter interval. -/
theorem rowDeletion_argmax_continuous {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (m : Ioo (0 : ℝ) 1 → Icc (Real.log 2) 1)
    (hmax : ∀ t : Ioo (0 : ℝ) 1, IsMaxOn (rowDeletion t p) (Icc (Real.log 2) 1) (m t)) : Continuous m := by
  let X := Icc (Real.log 2) (1 : ℝ)
  let I := Ioo (0 : ℝ) (1 : ℝ)
  letI : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  let f := fun (t : I) (x : X) => rowDeletion t p x
  have hf : Continuous (Function.uncurry f) := by
    have hh : Continuous (fun a : (I ×ˢ X : Set (ℝ × ℝ)) => rowDeletion a.1.1 p a.1.2) :=
      continuousOn_iff_continuous_domRestrict.mp (rowDeletion_joint_continuous hp)
    let e : I × X → (I ×ˢ X : Set (ℝ × ℝ)) :=
      fun z => ⟨⟨z.1,z.2⟩,z.1.2,z.2.2⟩
    have he : Continuous e := ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    have hcomp := hh.comp he
    change Continuous (fun z : I × X => rowDeletion z.1.1 p z.2.1) at hcomp
    exact hcomp
  apply continuous_unique_argmax hf m
  intro t x hx
  have hle : rowDeletion t p x ≤ rowDeletion t p (m t) := hmax t x.2
  rcases lt_or_eq_of_le hle with h | he
  · exact h
  · have hxm : IsMaxOn (rowDeletion t p) X x := fun z hz => (hmax t hz).trans_eq he.symm
    have hh := (rowDeletion_concave t.2 hp).2.2.eq_of_isMaxOn hxm (hmax t) x.2 (m t).2
    exact (hx (Subtype.ext hh)).elim

open Lean in
run_cmd do
  for decl in #[``rowDeletion_joint_continuous, ``rowDeletion_strictAnti_sparsity,
      ``rowDeletion_argmax_continuous] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
