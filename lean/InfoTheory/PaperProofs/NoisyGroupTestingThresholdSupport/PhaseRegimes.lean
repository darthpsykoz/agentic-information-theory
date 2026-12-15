import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.OptimizedDeletionDerivatives

/-! The three regimes of the exact row-objective maximum. -/

open Set

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

theorem rowObjective_information_limited {θ p : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2))
    (h : rowInformation p (Real.log 2)/(1-θ) ≤ rowDeletion θ p (Real.log 2)) :
    let B := fun x => min (rowInformation p x/(1-θ)) (rowDeletion θ p x)
    B (Real.log 2) = rowInformation p (Real.log 2)/(1-θ) ∧
      ∀ x ∈ Icc (Real.log 2) 1, x ≠ Real.log 2 → B x < B (Real.log 2) := by
  intro B
  have hb : B (Real.log 2) = rowInformation p (Real.log 2)/(1-θ) := min_eq_left h
  refine ⟨hb,fun x hx hne => ?_⟩
  rw [hb]
  have hi := rowInformation_strictAnti hp (mem_Ici.mpr (le_refl (Real.log 2)))
    (show x ∈ Ici (Real.log 2) from hx.1) (lt_of_le_of_ne hx.1 hne.symm)
  exact (min_le_left _ _).trans_lt (div_lt_div_of_pos_right hi (sub_pos.mpr hθ.2))

theorem rowObjective_deletion_limited {θ p xF : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hxF : xF ∈ Ioo (Real.log 2) 1)
    (hm : IsMaxOn (rowDeletion θ p) (Icc (Real.log 2) 1) xF)
    (h : rowDeletion θ p xF ≤ rowInformation p xF/(1-θ)) :
    let B := fun x => min (rowInformation p x/(1-θ)) (rowDeletion θ p x)
    B xF = rowDeletion θ p xF ∧ B xF < rowInformation p (Real.log 2)/(1-θ) ∧
      ∀ x ∈ Icc (Real.log 2) 1, x ≠ xF → B x < B xF := by
  intro B
  have hb : B xF = rowDeletion θ p xF := min_eq_right h
  have hi := rowInformation_strictAnti hp (mem_Ici.mpr (le_refl (Real.log 2)))
    (show xF ∈ Ici (Real.log 2) from hxF.1.le) hxF.1
  refine ⟨hb,hb.trans_lt (h.trans_lt (div_lt_div_of_pos_right hi (sub_pos.mpr hθ.2))),?_⟩
  intro x hx hne
  have hle : rowDeletion θ p x ≤ rowDeletion θ p xF := hm hx
  rcases lt_or_eq_of_le hle with hlt | he
  · exact (min_le_right _ _).trans_lt (hlt.trans_eq hb.symm)
  · have hxm : IsMaxOn (rowDeletion θ p) (Icc (Real.log 2) 1) x :=
      fun y hy => (hm hy).trans_eq he.symm
    exact (hne ((rowDeletion_concave hθ hp).2.2.eq_of_isMaxOn hxm hm hx
      ⟨hxF.1.le,hxF.2.le⟩)).elim

theorem rowObjective_balanced {θ p xF : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hxF : xF ∈ Ioo (Real.log 2) 1)
    (hz : deriv (rowDeletion θ p) xF = 0)
    (hleft : rowDeletion θ p (Real.log 2) < rowInformation p (Real.log 2)/(1-θ))
    (hright : rowInformation p xF/(1-θ) < rowDeletion θ p xF) :
    let B := fun x => min (rowInformation p x/(1-θ)) (rowDeletion θ p x)
    ∃ x ∈ Ioo (Real.log 2) xF,
      rowInformation p x/(1-θ) = rowDeletion θ p x ∧
      (∀ y ∈ Icc (Real.log 2) xF, rowInformation p y/(1-θ) = rowDeletion θ p y → y = x) ∧
      B x < rowInformation p (Real.log 2)/(1-θ) ∧
      ∀ y ∈ Icc (Real.log 2) 1, y ≠ x → B y < B x := by
  intro B
  let l := Real.log 2
  let I := fun x => rowInformation p x/(1-θ)
  let F := rowDeletion θ p
  have hI : StrictAntiOn I (Ici l) :=
    fun _ hx _ hy hxy => div_lt_div_of_pos_right (rowInformation_strictAnti hp hx hy hxy)
      (sub_pos.mpr hθ.2)
  obtain ⟨hFmono,_⟩ := rowDeletion_strictMono_strictAnti hθ hp ⟨hxF.1.le,hxF.2.le⟩ hz
  have hsub : Icc l xF ⊆ Icc l 1 := fun _ hy => ⟨hy.1,hy.2.trans hxF.2.le⟩
  have hIc : ContinuousOn I (Icc l xF) :=
    (((rowInformation_concave hp).1.continuousOn).mono hsub).div_const _
  have hFc : ContinuousOn F (Icc l xF) := (rowDeletion_concave hθ hp).1.continuousOn.mono hsub
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hxF.1.le (hIc.sub hFc)
    (show 0 ∈ Icc (I xF-F xF) (I l-F l) from ⟨sub_nonpos.mpr hright.le,sub_nonneg.mpr hleft.le⟩)
  change I x-F x = 0 at he
  have heq := sub_eq_zero.mp he
  have hx' : x ∈ Ioo l xF := by
    constructor
    · apply lt_of_le_of_ne hx.1
      intro h
      apply hleft.ne
      change F l = I l
      change l = x at h
      rw [h]
      exact heq.symm
    · apply lt_of_le_of_ne hx.2
      intro h
      apply hright.ne
      change I xF = F xF
      rw [← h]
      exact heq
  have hb : B x = I x := min_eq_left heq.le
  have hbF : B x = F x := hb.trans heq
  have hi (y : ℝ) (hy : l ≤ y) (hxy : x < y) : B y < B x :=
    (min_le_left _ _).trans_lt ((hI hx.1 hy hxy).trans_eq hb.symm)
  have hf (y : ℝ) (hy : l ≤ y) (hyx : y < x) : B y < B x :=
    (min_le_right _ _).trans_lt ((hFmono ⟨hy,hyx.le.trans hx.2⟩ hx hyx).trans_eq hbF.symm)
  have hstrict : ∀ y ∈ Icc l 1, y ≠ x → B y < B x := by
    intro y hy hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hf y hy.1 h
    · exact hi y hy.1 h
  refine ⟨x,hx',heq,?_,hb.trans_lt (hI (mem_Ici.mpr (le_refl l)) hx.1 hx'.1),hstrict⟩
  intro y hy hyEq
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (not_lt_of_ge (hI hy.1 hx.1 h).le) ((hyEq.trans_lt ((hFmono hy hx h).trans_eq heq.symm)))
  · exact (not_lt_of_ge (hI hx.1 hy.1 h).le) ((heq.trans_lt ((hFmono hx hy h).trans_eq hyEq.symm)))

open Lean in
run_cmd do
  for decl in #[``rowObjective_information_limited, ``rowObjective_deletion_limited, ``rowObjective_balanced] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
