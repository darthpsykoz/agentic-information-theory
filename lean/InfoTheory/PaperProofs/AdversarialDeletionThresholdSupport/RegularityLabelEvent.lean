import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityLabelLaw
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityEvent
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMarkConcentration

/-! Marginal events of the actual finite translated-pairing label vector. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

open Classical in
private theorem regularityEventMass_map {A X : Type*} [Fintype A] [Fintype X] (p : ProbDist A)
    (f : A → X) (S : Finset X) :
    regularityEventMass (p.map f) S = ∑ a, if f a ∈ S then p.pmf a else 0 := by
  classical
  unfold regularityEventMass ProbDist.map
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : f a ∈ S
  · rw [if_pos h,Finset.sum_eq_single (f a)]
    · simp
    · intro x hx hne
      simp [Ne.symm hne]
    · exact fun hh => (hh h).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero fun x hx => ?_
    have hne : f a ≠ x := fun he => h (he ▸ hx)
    simp [hne]

private theorem uniform_pi_eq_pieceProduct {J : Type*} [Fintype J] [DecidableEq J]
    {A : J → Type*} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] (ω : ∀ j, A j) :
    (ProbDist.uniform : ProbDist (∀ j, A j)).pmf ω =
      pairPieceProductWeight (fun j => (ProbDist.uniform : ProbDist (A j)).pmf) ω := by
  unfold ProbDist.uniform pairPieceProductWeight
  simp only [Fintype.card_pi,Nat.cast_prod,Finset.prod_div_distrib,Finset.prod_const_one]

open Classical in
/-- The probability of a label exceeding its threshold at one coordinate,
under the full joint uniform-shift law, is the actual residual probability
for the shift and demand index at that coordinate. -/
theorem regularityLabelAt_tail_eq {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L k : ℕ}
    (hL : ∀ j, (cfg j).last ≤ L) (pos : ℤ) (j : J) (hk : k ≤ (cfg j).last) :
    let W := pairingWidth (cfg j).base (cfg j).last
    let p := (cfg j).numerator
    regularityEventMass (regularityLabelAt g cfg hL pos)
      (Finset.univ.filter fun y => k < (y j).val) =
      (∑ a : Fin W × Fin p, if demandUnpairedAt g p (cfg j).denominator (cfg j).base
        (a.1.val : ℤ) (pos,a.2.val) k then (1 : ℝ) else 0)/((W : ℝ)*p) := by
  classical
  let A (j : J) := Fin (pairingWidth (cfg j).base (cfg j).last) × Fin (cfg j).numerator
  letI (j : J) : Nonempty (A j) := ⟨⟨⟨0,Nat.mul_pos (cfg j).base_pos (by positivity)⟩,⟨0,(cfg j).numerator_pos⟩⟩⟩
  let p (j : J) := (ProbDist.uniform : ProbDist (A j)).pmf
  let f (j' : J) (a : A j') := if j' = j then
    if demandUnpairedAt g (cfg j').numerator (cfg j').denominator (cfg j').base
      (a.1.val : ℤ) (pos,a.2.val) k then (1 : ℝ) else 0 else 0
  have hf (ω : ∀ j, A j) : ∑ j', f j' (ω j') = f j (ω j) := by
    rw [Finset.sum_eq_single j]
    · intro b hb hne
      simp [f,hne]
    · exact fun h => (h (Finset.mem_univ j)).elim
  have hm := pairPieceProduct_sum_mean p f (fun j => (ProbDist.uniform : ProbDist (A j)).sum_one)
  simp only [hf] at hm
  rw [Finset.sum_eq_single j] at hm
  rotate_left
  · intro j' _ hj'
    simp [f,hj']
  · exact fun h => (h (Finset.mem_univ j)).elim
  unfold regularityLabelAt
  rw [regularityEventMass_map]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,regularityLabelVector,
    regularityFiniteLabel_tail _ _ _ _ _ hk,uniform_pi_eq_pieceProduct]
  let event (a : A j) := demandUnpairedAt g (cfg j).numerator (cfg j).denominator (cfg j).base
    (a.1.val : ℤ) (pos,a.2.val) k
  have hcard : (Fintype.card (A j) : ℝ) =
      (pairingWidth (cfg j).base (cfg j).last : ℝ)*(cfg j).numerator := by simp [A]
  calc
    _ = ∑ ω, pairPieceProductWeight p ω*f j (ω j) := by
      refine Finset.sum_congr rfl fun ω _ => ?_
      change (if event (ω j) then pairPieceProductWeight p ω else 0) = _
      by_cases he : event (ω j) <;> simp only [f,event] at he ⊢ <;> simp only [he,ite_true,ite_false,mul_one,mul_zero]
    _ = ∑ a, p j a*f j a := hm
    _ = _ := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      have heq : p j a = 1/((pairingWidth (cfg j).base (cfg j).last : ℝ)*(cfg j).numerator) := by
        dsimp only [p,ProbDist.uniform]
        rw [hcard]
      rw [heq]
      by_cases he : event a
      · simp only [event] at he
        simp only [f,he,ite_true,mul_one]
      · simp only [event] at he
        simp only [f,he,ite_true,ite_false,mul_zero,zero_div]

open Classical in
private theorem regularity_residualCount (g : ℤ → ℕ) (cfg : RegularityLabelCoordinate)
    (τ left : ℤ) (len : ℕ) {k : ℕ} (hk : k ≤ cfg.last) :
    (∑ a : Fin len × Fin cfg.numerator,
      if demandUnpairedAt g cfg.numerator cfg.denominator cfg.base τ
        (left+(a.1.val : ℤ),a.2.val) k then (1 : ℝ) else 0) =
      (observedResidual g cfg.numerator cfg.denominator cfg.base k τ left len).card := by
  classical
  let f (a : Fin len × Fin cfg.numerator) : GapDemand := (left+(a.1.val : ℤ),a.2.val)
  let S := Finset.univ.filter fun a => demandUnpairedAt g cfg.numerator cfg.denominator cfg.base τ (f a) k
  let R := observedResidual g cfg.numerator cfg.denominator cfg.base k τ left len
  have hcast : (S.card : ℝ) = ∑ a : Fin len × Fin cfg.numerator,
      if demandUnpairedAt g cfg.numerator cfg.denominator cfg.base τ (f a) k then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [S]
  have hcard : S.card = R.card := by
    apply Finset.card_bij (fun a _ => f a)
    · intro a ha
      have ha' := (Finset.mem_filter.mp ha).2
      apply (mem_observedResidual_iff_label g cfg.numerator cfg.denominator cfg.base τ left (f a) len hk).mpr
      have h₁ := a.1.isLt
      have h₂ := a.2.isLt
      refine ⟨?_,?_,h₂,(demandUnpairedAt_iff_label _ _ _ _ _ _ hk).mp ha'⟩ <;> dsimp [f] <;> omega
    · intro a ha b hb hab
      have h₁ := congrArg Prod.fst hab
      have h₂ := congrArg Prod.snd hab
      exact Prod.ext (Fin.ext (by dsimp [f] at h₁; omega)) (Fin.ext h₂)
    · intro d hd
      obtain ⟨hx₁,hx₂,hy,hlabel⟩ :=
        (mem_observedResidual_iff_label g cfg.numerator cfg.denominator cfg.base τ left d len hk).mp hd
      have hval : ((d.1-left).toNat : ℤ) = d.1-left := Int.toNat_of_nonneg (by omega)
      let a : Fin len × Fin cfg.numerator := ⟨⟨(d.1-left).toNat,by omega⟩,⟨d.2,hy⟩⟩
      have ha : f a = d := by
        apply Prod.ext
        · dsimp only [f,a]
          omega
        · rfl
      refine ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,ha⟩
      rw [ha]
      exact (demandUnpairedAt_iff_label _ _ _ _ _ _ hk).mpr hlabel
  exact hcast.symm.trans (by exact_mod_cast hcard)

/-- The true coordinate-tail probability on an observation interval equals
the normalized residual count used in Lemma 7. -/
theorem regularityIntervalLabelLaw_tail_eq {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L k len : ℕ}
    (hL : ∀ j, (cfg j).last ≤ L) (hlen : 0 < len) (left : ℤ) (j : J) (hk : k ≤ (cfg j).last) :
    regularityEventMass (regularityIntervalLabelLaw g cfg hL hlen left)
      (Finset.univ.filter fun y => k < (y j).val) =
      lateDemandProbability g (cfg j).numerator (cfg j).denominator (cfg j).base k
        (pairingWidth (cfg j).base (cfg j).last) left len := by
  classical
  let W := pairingWidth (cfg j).base (cfg j).last
  let p := (cfg j).numerator
  let q := (cfg j).denominator
  let a := (cfg j).base
  let res (τ : ℤ) := (observedResidual g p q a k τ left len).card
  let S : Finset (J → Fin (L+2)) := Finset.univ.filter fun y => k < (y j).val
  have hmean : regularityEventMass (regularityIntervalLabelLaw g cfg hL hlen left) S =
      (∑ i : Fin len, regularityEventMass (regularityLabelAt g cfg hL (left+(i.val : ℤ))) S)/(len : ℝ) := by
    unfold regularityEventMass regularityIntervalLabelLaw dyadicLawMean
    simp only [← Finset.sum_div]
    rw [Finset.sum_comm]
  have hn : (∑ τ : Fin W, (res τ.val : ℝ)) = ∑ τ ∈ Finset.Ico (0 : ℤ) (W : ℤ), (res τ : ℝ) := by
    apply Finset.sum_bij (fun (τ : Fin W) _ => (τ.val : ℤ))
    · intro τ _
      have ht := τ.isLt
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
    · intro u _ v _ h
      exact Fin.ext (by omega)
    · intro τ hτ
      have hh := Finset.mem_Ico.mp hτ
      have ht := Int.toNat_of_nonneg hh.1
      exact ⟨⟨τ.toNat,by omega⟩,Finset.mem_univ _,ht⟩
    · intros
      rfl
  change regularityEventMass (regularityIntervalLabelLaw g cfg hL hlen left) S = _
  rw [hmean]
  have htail (i : Fin len) : regularityEventMass (regularityLabelAt g cfg hL (left+(i.val : ℤ))) S =
      (∑ u : Fin W × Fin p, if demandUnpairedAt g p q a (u.1.val : ℤ)
        (left+(i.val : ℤ),u.2.val) k then (1 : ℝ) else 0)/((W : ℝ)*p) :=
    regularityLabelAt_tail_eq g cfg hL _ j hk
  simp_rw [htail,Fintype.sum_prod_type]
  rw [← Finset.sum_div,div_div,Finset.sum_comm]
  have hc (τ : Fin W) : (∑ i : Fin len, ∑ u : Fin p,
      if demandUnpairedAt g p q a (τ.val : ℤ) (left+(i.val : ℤ),u.val) k then (1 : ℝ) else 0) =
      (res τ.val : ℝ) := by
    simpa only [Fintype.sum_prod_type] using regularity_residualCount g (cfg j) (τ.val : ℤ) left len hk
  rw [Finset.sum_congr rfl fun τ _ => hc τ,hn]
  unfold lateDemandProbability
  rw [Nat.cast_sum]
  change (∑ τ ∈ Finset.Ico (0 : ℤ) (W : ℤ), (res τ : ℝ))/((W : ℝ)*p*len) =
    (∑ τ ∈ Finset.Ico (0 : ℤ) (W : ℤ), (res τ : ℝ))/((W : ℝ)*len*p)
  ring

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
