import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RivalProjection
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RivalTail
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellML
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WordScores

/-! Pairwise maximum-likelihood confusion for a true word and a rival. -/

open InfoTheory InfoTheory.Bridge Real Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u
variable {Y : Type u} [Fintype Y] {n w : ℕ}

theorem word_miss (B : DMC Bool Y) (S : ShellWord n w) (γ : ℝ) :
    (∑ z, if wordScore B S.val z < γ then shellMLLaw B S z else 0) =
      scoreCDFLeft (iidDist (dmcRow B true) w) (activeScoreSum B) γ := by
  have hs : S.val.card = w := (mem_powersetCard.mp S.property).2
  have h := one_active_projection B S.val hs
    (fun x => if activeScoreSum B x < γ then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, restrict_score] at h
  exact h

theorem rival_bound (B : DMC Bool Y) (hb : ∀ y, 0 < B.trans false y)
    (S T : ShellWord n w) (γ : ℝ) {J : ℝ} (hJ : ∀ y, activeScore B y ≤ J) :
    (∑ z, if ¬ wordScore B S.val z < γ ∧ shellMLLaw B S z ≤ shellMLLaw B T z
      then shellMLLaw B S z else 0) ≤
    activeRivalTail B (w - (S.val ∩ T.val).card) (γ - (S.val ∩ T.val).card * J) := by
  let k := (S.val ∩ T.val).card
  have hs : (S.val \ T.val).card = w-k := by
    rw [card_sdiff, (mem_powersetCard.mp S.property).2, inter_comm]
  have ht : (T.val \ S.val).card = w-k := by
    rw [card_sdiff, (mem_powersetCard.mp T.property).2]
  let F := fun x y : Fin (w-k) → Y =>
    if γ - k*J ≤ activeScoreSum B x ∧ activeScoreSum B x ≤ activeScoreSum B y then
      exp (-activeScoreSum B y) else 0
  have he := two_active_projection B (S.val ∪ T.val) _ _ hs ht
    (sdiff_subset.trans subset_union_left) (sdiff_subset.trans subset_union_right)
    (disjoint_sdiff_self_right.mono_left sdiff_subset) F
  simp only [F, restrict_score, mul_ite, mul_zero] at he
  refine le_trans ?_ he.le
  apply sum_le_sum
  intro z _
  have hn : 0 ≤ wordMass B (S.val ∪ T.val) z := (B.power n).nonneg _ _
  have hz : 0 ≤ wordMass B S.val z := (B.power n).nonneg _ _
  split
  · rename_i h
    rcases hz.eq_or_lt with h0|hp
    · change wordMass B S.val z ≤ _
      rw [← h0]
      split <;> first | exact mul_nonneg hn (exp_pos _).le | exact le_rfl
    obtain ⟨h1,h2,h3⟩ := rival_scores B hb S.val T.val z hp h.2 (not_lt.mp h.1) hJ
    split
    · exact h3.le
    · rename_i hnot
      exact False.elim (hnot ⟨h1,h2⟩)
  · split <;> first | exact mul_nonneg hn (exp_pos _).le | exact le_rfl


/-- A second factor of 1/sqrt(w) is supplied by the private rival block.
For overlaps above w/2, exp(2k) absorbs the entire factor w. -/
theorem scaled_rival_bound (B : DMC Bool Y) (hb : ∀ y, 0 < B.trans false y)
    (S T : ShellWord n w) (γ : ℝ) {J C : ℝ} (hJ : ∀ y, activeScore B y ≤ J)
    (hw : 0 < w) (hc : 0 < C)
    (hint : ∀ k : ℕ, 2*k ≤ w → ∀ u, activeUnitMass B (w-k) u ≤ C/√w) :
    (∑ z, if ¬ wordScore B S.val z < γ ∧ shellMLLaw B S z ≤ shellMLLaw B T z
      then shellMLLaw B S z else 0) ≤
      ((1+(C/(1-exp (-1)))^2)*exp (-γ)/w) * overlapScore (exp (J+2)) S T := by
  let k := (S.val ∩ T.val).card
  let H := C/(1-exp (-1))
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  refine (rival_bound B hb S T γ hJ).trans ?_
  change activeRivalTail B (w-k) (γ-k*J) ≤
    (1+H^2)*exp (-γ)/w * exp (J+2)^k
  rw [← exp_nat_mul]
  have he : exp (-γ) * exp (k*(J+2)) = exp (-(γ-k*J))*exp (2*k) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  rw [div_mul_eq_mul_div, mul_assoc, he]
  by_cases hk : 2*k ≤ w
  · refine (activeRivalTail_le B _ _ (by positivity) (hint k hk)).trans ?_
    rw [div_right_comm C, div_pow, sq_sqrt hw'.le, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hw'.le
    change H^2 * _ ≤ _
    rw [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : H^2 ≤ 1+H^2) (exp_pos _).le)
      (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity)))
  · refine (activeRivalTail_crude B _ _).trans ((le_div_iff₀ hw').mpr ?_)
    have hkw : (w:ℝ) ≤ 2*k := by exact_mod_cast (le_of_not_ge hk)
    have hl : (w:ℝ) ≤ exp (2*k) := by linarith [add_one_le_exp (2*(k:ℝ))]
    exact (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans
      (le_mul_of_one_le_left (by positivity) (by nlinarith [sq_nonneg H]))


/-- A budget for the miss test and all pairwise comparisons. -/
theorem ml_budget (hBE : PetrovBerryEsseenFiniteIID.{u}) (B : DMC Bool Y)
    (hb : ∀ y, 0 < B.trans false y) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    let V := binaryVariance B
    ∃ b ≥ 1, ∃ K > 0, ∃ W : ℕ, ∀ w ≥ W, ∃ γ : ℝ, ∃ s > 0, ∀ n : ℕ,
      (∀ S : ShellWord n w, (∑ z, if wordScore B S.val z < γ then shellMLLaw B S z else 0)
        ≤ ε - s) ∧
      ∀ S T : ShellWord n w,
        (∑ z, if ¬ wordScore B S.val z < γ ∧ shellMLLaw B S z ≤ shellMLLaw B T z
          then shellMLLaw B S z else 0) ≤
          (K*s*exp (-binaryRate D V ε w)) * overlapScore b S T := by
  intro D V
  let J := ∑ y, |activeScore B y|
  have hJ : ∀ y, activeScore B y ≤ J := fun y => (le_abs_self _).trans
    (single_le_sum (fun y _ => abs_nonneg (activeScore B y)) (mem_univ y))
  have hJ0 : 0 ≤ J := sum_nonneg fun _ _ => abs_nonneg _
  rcases (finiteVariance_nonneg (dmcRow B true) (activeScore B)).eq_or_lt with he|he
  · have hv : V = 0 := he.symm
    refine ⟨exp J, one_le_exp_iff.mpr hJ0, ε⁻¹, by positivity, 1, fun w _ =>
      ⟨D*w, ε, hε, fun n => ⟨?_,?_⟩⟩⟩
    · intro S
      rw [sub_self]
      exact (zero_score_mass B hv S.val (mem_powersetCard.mp S.property).2).le
    · intro S T
      refine ((rival_bound B hb S T (D*w) hJ).trans (activeRivalTail_crude _ _ _)).trans_eq ?_
      rw [inv_mul_cancel₀ hε.ne', one_mul, hv]
      simp only [binaryRate, sqrt_zero, zero_mul, add_zero, lt_self_iff_false, ite_false,
        overlapScore, ← exp_nat_mul, ← exp_add]
      congr 1
      ring
  · have hv : 0 < V := he
    obtain ⟨C,hc,hint⟩ := activeScore_unitInterval_of_half hBE B hv
    obtain ⟨H,hH,N,hN,hm⟩ := activeScore_miss hBE B hv hε hε'
    let A := 1+(C/(1-exp (-1)))^2
    refine ⟨exp (J+2), one_le_exp_iff.mpr (by positivity), A * exp H,
      by unfold A; positivity, N, ?_⟩
    intro w hw
    have hw' := hN.trans_le hw
    have hwr : 0 < (w : ℝ) := by exact_mod_cast hw'
    refine ⟨activeMissThreshold B ε H w, 1/√w, by positivity, fun n => ⟨?_,?_⟩⟩
    · intro S
      rw [word_miss]
      exact hm w hw
    · intro S T
      refine (scaled_rival_bound B hb S T _ hJ hw' hc (fun k => hint w k hw')).trans_eq ?_
      congr 1
      have hid : -activeMissThreshold B ε H w =
          H + -binaryRate D V ε w + log (√w) := by
        unfold activeMissThreshold binaryRate D
        rw [ite_eq_left hv, Real.log_sqrt hwr.le]
        unfold V
        ring
      rw [hid, exp_add, exp_add, exp_log (sqrt_pos.mpr hwr)]
      change A * _ / (w:ℝ) = _
      field_simp
      <;> ring_nf
      <;> simp [sq_sqrt hwr.le]


run_cmd do
  for result in #[``word_miss, ``rival_bound, ``scaled_rival_bound, ``ml_budget] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
