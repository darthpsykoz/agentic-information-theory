import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.NormalPolymatroid
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic

/-! The finite sharp constant for commuting Brascamp–Lieb data. -/

open Finset BigOperators InfoTheory

namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

variable {r : ℕ} {J : Type*} [Fintype J]

/-- Fractional-partition incidence sets for a commuting datum. -/
def incident (A : J → BlockSet r) (i : Fin r) : Finset J :=
  univ.filter fun j => i ∈ A j

/-- The total weight of sets meeting `S`. -/
noncomputable def touchingWeight (A : J → BlockSet r) (c : J → ℝ) (S : BlockSet r) : ℝ :=
  ∑ j, c j * hit S (A j)

/-- The ratio maximized in the definition of the sharp constant. -/
noncomputable def coverageRatio (A : J → BlockSet r) (c : J → ℝ) (S : BlockSet r) : ℝ :=
  ((S.card : ℝ) - 1) / (touchingWeight A c S - 1)

private def eligibleSubsets (r : ℕ) : Finset (BlockSet r) :=
  univ.filter fun S => 2 ≤ S.card

private theorem eligible_nonempty (hr : 2 ≤ r) : (eligibleSubsets r).Nonempty :=
  ⟨univ, by simp [eligibleSubsets, hr]⟩

/-- The exact combinatorial constant `K_*` for a nontrivial commuting datum. -/
noncomputable def commutingConstant (A : J → BlockSet r) (c : J → ℝ) (hr : 2 ≤ r) : ℝ :=
  ((eligibleSubsets r).image (coverageRatio A c)).max' ((eligible_nonempty hr).image _)

theorem le_commutingConstant (A : J → BlockSet r) (c : J → ℝ) (hr : 2 ≤ r)
    {S : BlockSet r} (hS : 2 ≤ S.card) : coverageRatio A c S ≤ commutingConstant A c hr :=
  Finset.le_max' _ _ (Finset.mem_image.mpr ⟨S, by simp [eligibleSubsets, hS], rfl⟩)

theorem commutingConstant_attained (A : J → BlockSet r) (c : J → ℝ) (hr : 2 ≤ r) :
    ∃ S : BlockSet r, 2 ≤ S.card ∧ coverageRatio A c S = commutingConstant A c hr := by
  obtain ⟨S, hS, h⟩ := Finset.mem_image.mp (Finset.max'_mem _ ((eligible_nonempty hr).image
    (coverageRatio A c)))
  exact ⟨S, by simpa [eligibleSubsets] using hS, h⟩

private theorem hit_symm (S T : BlockSet r) : hit S T = hit T S := by simp [hit, inter_comm]

private theorem touchingWeight_singleton (A : J → BlockSet r) (c : J → ℝ) (i : Fin r) :
    touchingWeight A c {i} = ∑ j ∈ incident A i, c j := by
  unfold touchingWeight incident
  simp_rw [hit_symm {i}, hit_singleton, mul_ite, mul_one, mul_zero, Finset.sum_filter]

private theorem touchingWeight_eq_filter (A : J → BlockSet r) (c : J → ℝ) (S : BlockSet r) :
    touchingWeight A c S = ∑ j ∈ univ.filter (fun j => (S ∩ A j).Nonempty), c j := by
  classical
  unfold touchingWeight hit
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_filter]

omit [Fintype J] in
private theorem sum_lt_sum_of_positive_ssubset {s t : Finset J}
    (h : s ⊂ t) {c : J → ℝ} (hc : ∀ j, 0 < c j) : (∑ j ∈ s, c j) < ∑ j ∈ t, c j := by
  classical
  obtain ⟨j, hj, hjs⟩ := Finset.exists_of_ssubset h
  have hne : (t \ s).Nonempty := ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjs⟩⟩
  have hpos : 0 < ∑ j ∈ t \ s, c j := Finset.sum_pos (fun j _ => hc j) hne
  have he := Finset.sum_sdiff h.subset (f := c)
  linarith

/-- Every eligible denominator is strictly positive under the exact
fractional-partition and distinct-incidence-pattern hypotheses. -/
theorem touchingWeight_gt_one (A : J → BlockSet r) (c : J → ℝ)
    (hc : ∀ j, 0 < c j) (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1)
    (hdist : Function.Injective (incident A)) {S : BlockSet r} (hS : 2 ≤ S.card) :
    1 < touchingWeight A c S := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hS
  let I := incident A a
  let I' := incident A b
  let T := univ.filter fun j => (S ∩ A j).Nonempty
  have hIS : I ⊆ T := by
    intro j hj
    have hja := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, Finset.mem_inter.mpr ⟨ha, hja⟩⟩⟩
  have hI'S : I' ⊆ T := by
    intro j hj
    have hjb := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, Finset.mem_inter.mpr ⟨hb, hjb⟩⟩⟩
  have hdiff : ¬ I' ⊆ I := by
    intro hsub
    have hne : I' ≠ I := fun he => hab (hdist he).symm
    have hlt : I' ⊂ I := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hsum := sum_lt_sum_of_positive_ssubset hlt hc
    change (∑ j ∈ incident A b, c j) < ∑ j ∈ incident A a, c j at hsum
    rw [hbal, hbal] at hsum
    exact (lt_irrefl (1 : ℝ)) hsum
  have hstrict : I ⊂ T := Finset.ssubset_iff_subset_ne.mpr
    ⟨hIS, fun he => hdiff (he ▸ hI'S)⟩
  rw [touchingWeight_eq_filter]
  have hsum : (∑ j ∈ I, c j) < ∑ j ∈ T, c j :=
    sum_lt_sum_of_positive_ssubset hstrict hc
  change (∑ j ∈ incident A a, c j) < _ at hsum
  rwa [hbal] at hsum

theorem commutingConstant_pos (A : J → BlockSet r) (c : J → ℝ) (hr : 2 ≤ r)
    (hc : ∀ j, 0 < c j) (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1)
    (hdist : Function.Injective (incident A)) : 0 < commutingConstant A c hr := by
  obtain ⟨S, hS, he⟩ := commutingConstant_attained A c hr
  rw [← he]
  have hcS : (1 : ℝ) < S.card := by exact_mod_cast (show 1 < S.card from hS)
  exact div_pos (sub_pos.mpr hcS) (sub_pos.mpr (touchingWeight_gt_one A c hc hbal hdist hS))

/-- The two linear functionals of the entropy vector in the commuting proof. -/
noncomputable def blockDeficit (A : J → BlockSet r) (c : J → ℝ) (h : BlockSet r → ℝ) : ℝ :=
  (∑ j, c j * h (A j)) - h univ

noncomputable def blockTotalCorrelation (h : BlockSet r → ℝ) : ℝ :=
  (∑ i : Fin r, h {i}) - h univ

private theorem card_eq_sum_hit (S : BlockSet r) : (S.card : ℝ) = ∑ i, hit S {i} := by
  simp [hit_singleton]

private theorem weighted_card (A : J → BlockSet r) (c : J → ℝ)
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) :
    (∑ j, c j * ((A j).card : ℝ)) = r := calc
  _ = ∑ j, ∑ i, c j * hit (A j) {i} := by simp_rw [card_eq_sum_hit, Finset.mul_sum]
  _ = ∑ i, touchingWeight A c {i} := by rw [Finset.sum_comm]; simp only [touchingWeight, hit_symm]
  _ = _ := by simp [touchingWeight_singleton, hbal]

private theorem shift_to_polymatroid (h : BlockSet r → ℝ)
    (hz : h ∅ = 0) (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) :
    ∃ M : ℝ, IsPolymatroid r (fun T => h T + M * T.card) := by
  let M := 2 * ∑ T : BlockSet r, |h T|
  have hM (T : BlockSet r) : |h T| ≤ ∑ U : BlockSet r, |h U| :=
    Finset.single_le_sum (fun U _ => abs_nonneg (h U)) (Finset.mem_univ T)
  refine ⟨M, by simp [hz], ?_, ?_⟩
  · intro S T hST
    by_cases he : S = T
    · simp [he]
    have hcard : (S.card : ℝ) + 1 ≤ T.card := by
      exact_mod_cast Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hST, he⟩)
    have hbound : h S - h T ≤ M := by
      dsimp [M]
      linarith [hM S, hM T, le_abs_self (h S), neg_le_abs (h T)]
    have hprod := mul_le_mul_of_nonneg_left hcard (show 0 ≤ M by positivity)
    linarith
  · intro S T
    have hcard : (((S ∪ T).card : ℕ) : ℝ) + (S ∩ T).card = (S.card : ℝ) + T.card := by
      exact_mod_cast Finset.card_union_add_card_inter S T
    have ht := congrArg (M * ·) hcard
    simp only [mul_add] at ht
    linarith [hsub S T]

private theorem deficit_modular_shift (A : J → BlockSet r) (c : J → ℝ)
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (h : BlockSet r → ℝ) (M : ℝ) :
    blockDeficit A c (fun T => h T + M * T.card) = blockDeficit A c h := by
  unfold blockDeficit
  have hprod : (∑ j, c j * (M * ((A j).card : ℝ))) = M * r := calc
    _ = M * ∑ j, c j * ((A j).card : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [weighted_card A c hbal]
  simp only [mul_add, Finset.sum_add_distrib, Finset.card_univ, Fintype.card_fin, hprod]
  ring

private theorem correlation_modular_shift (h : BlockSet r → ℝ) (M : ℝ) :
    blockTotalCorrelation (fun T => h T + M * T.card) = blockTotalCorrelation h := by
  unfold blockTotalCorrelation
  simp [Finset.sum_add_distrib, mul_comm]

private theorem blockDeficit_cover (A : J → BlockSet r) (c : J → ℝ)
    (g : CoverageOn (univ : BlockSet r)) :
    blockDeficit A c g.eval =
      ∑ S : BlockSet r, g.weight S * (touchingWeight A c S - hit S univ) := by
  unfold blockDeficit CoverageOn.eval touchingWeight
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  have he : (∑ j, c j * ∑ S : BlockSet r, g.weight S * hit S (A j)) =
      ∑ S : BlockSet r, g.weight S * ∑ j, c j * hit S (A j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [he]

private theorem blockCorrelation_cover (g : CoverageOn (univ : BlockSet r)) :
    blockTotalCorrelation g.eval =
      ∑ S : BlockSet r, g.weight S * ((S.card : ℝ) - hit S univ) := by
  unfold blockTotalCorrelation CoverageOn.eval
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp_rw [card_eq_sum_hit, Finset.mul_sum]

/-- Exact global bound for every signed submodular entropy vector. This is the
combinatorial estimate in Theorem 2(b), with all dependencies on normal
polymatroid domination discharged by the local Lean proof. -/
theorem blockTotalCorrelation_le_commutingConstant_deficit (A : J → BlockSet r) (c : J → ℝ)
    (hr : 2 ≤ r) (hc : ∀ j, 0 < c j) (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1)
    (hdist : Function.Injective (incident A)) (h : BlockSet r → ℝ)
    (hz : h ∅ = 0) (hsub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) :
    blockTotalCorrelation h ≤ commutingConstant A c hr * blockDeficit A c h := by
  obtain ⟨M, hM⟩ := shift_to_polymatroid h hz hsub
  let H (T : BlockSet r) := h T + M * T.card
  let K := commutingConstant A c hr
  have hK : 0 < K := commutingConstant_pos A c hr hc hbal hdist
  obtain ⟨g, hg, hgS, hgT⟩ := exists_normal_polymatroid_minorant univ H hM
  have htc : blockTotalCorrelation g.eval = blockTotalCorrelation H := by
    unfold blockTotalCorrelation
    simp_rw [hgS _ (Finset.mem_univ _), hgT]
  have hδ : blockDeficit A c g.eval ≤ blockDeficit A c H := by
    unfold blockDeficit
    rw [hgT]
    exact sub_le_sub_right (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hg _ (Finset.subset_univ _)) (hc j).le)) _
  have hatom (S : BlockSet r) :
      (S.card : ℝ) - hit S univ ≤ K * (touchingWeight A c S - hit S univ) := by
    by_cases hS : 2 ≤ S.card
    · have hNe : S.Nonempty := Finset.card_pos.mp (by omega)
      rw [hit_univ hNe]
      exact (div_le_iff₀ (sub_pos.mpr (touchingWeight_gt_one A c hc hbal hdist hS))).mp
        (le_commutingConstant A c hr hS)
    · have hsmall : S.card ≤ 1 := by omega
      by_cases h0 : S = ∅
      · simp [h0, hit, touchingWeight]
      · have hp : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        rw [hit_univ (Finset.singleton_nonempty _), touchingWeight_singleton, hbal]
        simp
  calc
    blockTotalCorrelation h = blockTotalCorrelation H := (correlation_modular_shift h M).symm
    _ = blockTotalCorrelation g.eval := htc.symm
    _ ≤ K * blockDeficit A c g.eval := by
      rw [blockCorrelation_cover, blockDeficit_cover, Finset.mul_sum]
      refine Finset.sum_le_sum (fun S _ => ?_)
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left (hatom S) (g.nonneg S)
    _ ≤ K * blockDeficit A c H := mul_le_mul_of_nonneg_left hδ hK.le
    _ = K * blockDeficit A c h := by rw [deficit_modular_shift A c hbal]

/-- A maximizing coverage atom attains the commuting bound for every
positive scalar multiple, the finite sharpness calculation of Theorem 2(b). -/
theorem commutingConstant_step_sharp (A : J → BlockSet r) (c : J → ℝ)
    (hr : 2 ≤ r) (hc : ∀ j, 0 < c j) (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1)
    (hdist : Function.Injective (incident A)) :
    ∃ S : BlockSet r, 2 ≤ S.card ∧ ∀ t : ℝ, 0 < t →
      let h := fun T => t * hit S T
      0 < blockDeficit A c h ∧
        blockTotalCorrelation h = commutingConstant A c hr * blockDeficit A c h := by
  obtain ⟨S, hS, he⟩ := commutingConstant_attained A c hr
  have hNe : S.Nonempty := Finset.card_pos.mp (by omega)
  have hden : 0 < touchingWeight A c S - 1 :=
    sub_pos.mpr (touchingWeight_gt_one A c hc hbal hdist hS)
  refine ⟨S, hS, fun t ht => ?_⟩
  have hδ : blockDeficit A c (fun T => t * hit S T) = t * (touchingWeight A c S - 1) := by
    unfold blockDeficit touchingWeight
    dsimp only
    rw [hit_univ hNe, mul_one, mul_sub, mul_one, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have htc : blockTotalCorrelation (fun T => t * hit S T) = t * ((S.card : ℝ) - 1) := by
    unfold blockTotalCorrelation
    dsimp only
    rw [hit_univ hNe, mul_one, mul_sub, mul_one, card_eq_sum_hit, Finset.mul_sum]
  have hratio : (S.card : ℝ) - 1 = commutingConstant A c hr * (touchingWeight A c S - 1) :=
    (div_eq_iff hden.ne').mp he
  dsimp only
  rw [hδ, htc, hratio]
  exact ⟨mul_pos ht hden, by ring⟩

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
