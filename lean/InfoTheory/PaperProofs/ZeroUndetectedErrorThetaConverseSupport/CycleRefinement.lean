import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.CycleLower
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Pentagon
import InfoTheory.PaperProofs.HaemersQuantumFunctionalBarrierSupport.CycleTheta
import InfoTheory.Solutions.CommonInformationExactVsWyner
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.GraphEquality
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Refinement
import InfoTheory.Bridge.UniversalCoding

/-! Refining the nearest-neighbor cycle channel into pairs and triples. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {q : ℕ} [NeZero q]

private theorem cycle_neighbors (x y : ZMod q) (hq : 5 ≤ q) :
    (cycleGraph q).Adj x y ↔ y = x+1 ∨ y = x-1 := by
  change (x ≠ y ∧ (x-y = 1 ∨ y-x = 1)) ↔ _
  constructor
  · rintro ⟨_,h | h⟩
    · right; linear_combination -h
    · left; linear_combination h
  · rintro (h | h)
    · refine ⟨fun he => zmod_one_ne_zero hq (by linear_combination -he-h), Or.inr ?_⟩
      linear_combination h
    · refine ⟨fun he => zmod_one_ne_zero hq (by linear_combination he+h), Or.inl ?_⟩
      linear_combination -h

private noncomputable def cycleRefinedTrans (ε : ℝ) (x : ZMod q) (a : Bool × ZMod q) : ℝ :=
  if a.1 then (if x = a.2 then ε else if (cycleGraph q).Adj x a.2 then ε/2 else 0)
  else if x = a.2 ∨ x = a.2 + 1 then (1-2*ε)/2 else 0

private theorem cycle_pair_sum (x : ZMod q) (hq : 5 ≤ q) (a : ℝ) :
    (∑ b : ZMod q, if x = b ∨ x = b+1 then a else 0) = 2*a := by
  have hne : x ≠ x-1 := by intro h; exact zmod_one_ne_zero hq (by linear_combination h)
  have h (b : ZMod q) : x = b+1 ↔ x-1 = b := by
    constructor <;> intro h <;> linear_combination h
  have he (b : ZMod q) :
      (if x = b ∨ x = b+1 then a else 0) =
        (if x = b then a else 0) + (if x-1 = b then a else 0) := by
    simp only [h b]
    by_cases h' : x = b
    · subst b; simp [Ne.symm hne]
    · simp [h']
  simp_rw [he, Finset.sum_add_distrib]
  simp
  ring

theorem cycle_triple_sum (x : ZMod q) (hq : 5 ≤ q) (a b : ℝ) :
    (∑ y : ZMod q, if x = y then a else if (cycleGraph q).Adj x y then b else 0) =
      a + 2*b := by
  have he (y : ZMod q) :
      (if x = y then a else if (cycleGraph q).Adj x y then b else 0) =
        (if x = y then a else 0) + (if (cycleGraph q).Adj x y then b else 0) := by
    by_cases h : x=y
    · subst y; simp
    · simp [h]
  simp_rw [he, Finset.sum_add_distrib]
  have hl : (∑ y : ZMod q, if x=y then a else 0) = a := by simp
  rw [hl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const]
  have hc : (Finset.univ.filter fun y => (cycleGraph q).Adj x y).card = 2 := cycleGraph_regular hq x
  rw [hc]
  simp [nsmul_eq_mul]

private noncomputable def cyclePairTriple (hq : 5 ≤ q) (ε : ℝ) (hε : 0 < ε) (hε₂ : ε ≤ 1/2) :
    DMC (ZMod q) (Bool × ZMod q) where
  trans := cycleRefinedTrans ε
  nonneg _ _ := by unfold cycleRefinedTrans; split_ifs <;> linarith
  sum_one x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    change ((∑ y : ZMod q, if x=y then ε else if (cycleGraph q).Adj x y then ε/2 else 0) +
      (∑ y : ZMod q, if x=y ∨ x=y+1 then (1-2*ε)/2 else 0)) = 1
    rw [cycle_pair_sum x hq, cycle_triple_sum x hq]
    ring

private noncomputable def pairTripleLabels (a : Bool × ZMod q) : Finset (ZMod q) :=
  Finset.univ.filter fun x => if a.1 then x = a.2 ∨ (cycleGraph q).Adj x a.2
    else x = a.2 ∨ x = a.2+1

private noncomputable def pairTripleRoute (W : DMC (ZMod q) (ZMod q)) (ε : ℝ) (x : ZMod q)
    (a : Bool × ZMod q) (y : ZMod q) : ℝ :=
  if a.1 then if y = a.2 then (if x = y then ε else W.trans x y) else 0
  else if x = y ∧ (x = a.2 ∨ x = a.2+1) then (1-2*ε)/2 else 0

/-- The pair-and-triple refinement gives the upper value of the
noisy-cycle output-set converse up to noise one half. -/
theorem cycleGraphNoise_U_le {q : ℕ} [NeZero q] (hq : 5 ≤ q)
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1/2) :
    U (graphNoise (cycleGraph q) 2 (cycleGraph_regular hq) (by decide) ε hε (by linarith)) ≤
      log2 ((q : ℝ)/2) - ε := by
  classical
  have hε₁ : ε < 1 := by linarith
  let W := graphNoise (cycleGraph q) 2 (cycleGraph_regular hq) (by decide) ε hε hε₁
  let V := cyclePairTriple hq ε hε hε₂
  have hW (x y : ZMod q) : 0 < W.trans x y ↔ x = y ∨ (cycleGraph q).Adj x y :=
    positive_graphNoise_iff _ _ _ _ _ _ _ _ _
  have hplus (x : ZMod q) : (cycleGraph q).Adj x (x+1) :=
    (cycle_neighbors x _ hq).mpr (Or.inl rfl)
  have hminus (x : ZMod q) : (cycleGraph q).Adj x (x-1) :=
    (cycle_neighbors x _ hq).mpr (Or.inr rfl)
  refine (U_le_labeled_capacity W V pairTripleLabels (pairTripleRoute W ε) ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro x a y
    unfold pairTripleRoute
    split_ifs <;> first | exact W.nonneg _ _ | linarith
  · rintro x ⟨b,i⟩
    cases b
    · change (∑ y, if x = y ∧ (x = i ∨ x = i+1) then (1-2*ε)/2 else 0) = _
      by_cases hi : x = i ∨ x = i+1 <;> simp [V,cyclePairTriple,cycleRefinedTrans,hi]
    · change (∑ y, if y=i then (if x=y then ε else W.trans x y) else 0) = _
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
      by_cases hi : x=i <;> simp [V,cyclePairTriple,cycleRefinedTrans,hi,W,graphNoise]
  · intro x y
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    change (∑ i, if y=i then (if x=y then ε else W.trans x y) else 0) +
      (∑ i, if x=y ∧ (x=i ∨ x=i+1) then (1-2*ε)/2 else 0) = W.trans x y
    by_cases he : x=y
    · simp only [he, true_and, ite_true]
      rw [cycle_pair_sum y hq]
      simp [W, graphNoise]
      ring
    · simp [he]
  · rintro x ⟨b,i⟩ h
    cases b
    · change 0 < (if x=i ∨ x=i+1 then (1-2*ε)/2 else 0) at h
      have hm : x=i ∨ x=i+1 := by by_contra hn; simp [hn] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
    · change 0 < (if x=i then ε else if (cycleGraph q).Adj x i then ε/2 else 0) at h
      have hm : x=i ∨ (cycleGraph q).Adj x i := by by_contra! hn; simp [hn.1,hn.2] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  · rintro x ⟨b,i⟩ y h z hz
    have hz' := (Finset.mem_filter.mp hz).2
    cases b
    · have hh : x=y ∧ (x=i ∨ x=i+1) := by
        by_contra hn
        simp [pairTripleRoute,hn] at h
      change z=i ∨ z=i+1 at hz'
      rw [← hh.1]
      rcases hz' with hz' | hz' <;> rcases hh.2 with hx | hx <;> rw [hz', hx]
      · exact (hW _ _).mpr (Or.inl rfl)
      · exact (hW _ _).mpr (Or.inr (hplus i))
      · exact (hW _ _).mpr (Or.inr (hplus i).symm)
      · exact (hW _ _).mpr (Or.inl rfl)
    · have hi : y=i := by by_contra hn; simp [pairTripleRoute,hn] at h
      subst y
      exact (hW _ _).mpr hz'
  · let N : ℝ := q
    have hN : 0 < N := by dsimp [N]; exact_mod_cast (show 0 < q by omega)
    let Q : ProbDist (Bool × ZMod q) := ⟨fun b => (if b.1 then 2*ε else 1-2*ε)/N,
      fun b => by split_ifs <;> exact div_nonneg (by linarith) hN.le, by
        rw [Fintype.sum_prod_type,Fintype.sum_bool]
        simp [nsmul_eq_mul,ZMod.card,N,hN.ne']
        field_simp [hN.ne']
        ring⟩
    let f (x : ZMod q) : ProbDist (Bool × ZMod q) := ⟨V.trans x,V.nonneg x,V.sum_one x⟩
    have hac (x : ZMod q) : AbsCont (f x) Q := by
      rintro ⟨b,i⟩ he
      cases b
      · change (1-2*ε)/N = 0 at he
        have hz := (div_eq_zero_iff.mp he).resolve_right hN.ne'
        simp [f,V,cyclePairTriple,cycleRefinedTrans,hz]
      · exact ((div_pos (by linarith : 0 < 2*ε) hN).ne' he).elim
    have hrow (x : ZMod q) : klDivergence (f x) Q = log2 (N/2) - ε := by
      unfold klDivergence
      rw [Fintype.sum_prod_type,Fintype.sum_bool]
      have h₁ : ε / (2*ε/N) = N/2 := by field_simp [hε.ne'] <;> norm_num
      have h₂ : (ε/2) / (2*ε/N) = N/4 := by field_simp [hε.ne'] <;> norm_num
      have hlog : log2 (N/4) = log2 (N/2)-1 := by
        unfold log2
        rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
          show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
        field_simp [show Real.log 2 ≠ 0 from (Real.log_pos (by norm_num)).ne']
        ring
      have ht (i : ZMod q) :
          (if (f x).pmf (true,i) ≤ 0 then 0 else
            (f x).pmf (true,i) * log2 ((f x).pmf (true,i) / Q.pmf (true,i))) =
          if x=i then ε * log2 (N/2) else if (cycleGraph q).Adj x i then ε/2 * log2 (N/4) else 0 := by
        change (if cycleRefinedTrans ε x (true,i) ≤ 0 then _ else _) = _
        unfold cycleRefinedTrans
        change (if (if x=i then ε else if (cycleGraph q).Adj x i then ε/2 else 0) ≤ 0
          then 0 else (if x=i then ε else if (cycleGraph q).Adj x i then ε/2 else 0) *
          log2 ((if x=i then ε else if (cycleGraph q).Adj x i then ε/2 else 0) / (2*ε/N))) = _
        by_cases h : x=i <;> by_cases h' : (cycleGraph q).Adj x i <;>
          simp [h,h',hε.not_ge, (half_pos hε).not_ge, h₁,h₂]
      have he (i : ZMod q) :
          (if (f x).pmf (false,i) ≤ 0 then 0 else
            (f x).pmf (false,i) * log2 ((f x).pmf (false,i) / Q.pmf (false,i))) =
          if x=i ∨ x=i+1 then (1-2*ε)/2 * log2 (N/2) else 0 := by
        change (if (if x=i ∨ x=i+1 then (1-2*ε)/2 else 0) ≤ 0 then 0 else
          (if x=i ∨ x=i+1 then (1-2*ε)/2 else 0) *
            log2 ((if x=i ∨ x=i+1 then (1-2*ε)/2 else 0) / ((1-2*ε)/N))) = _
        by_cases h : x=i ∨ x=i+1
        · by_cases hp : 1-2*ε = 0
          · simp [h,hp]
          · have hp' : 0 < 1-2*ε := lt_of_le_of_ne (by linarith) (Ne.symm hp)
            have hr : ((1-2*ε)/2) / ((1-2*ε)/N) = N/2 := by field_simp [hp]
            simp [h,hr,(half_pos hp').not_ge]
        · simp [h]
      simp_rw [ht,he]
      rw [cycle_triple_sum _ hq,cycle_pair_sum _ hq,hlog]
      ring
    apply csSup_le (Known.capacity_set_nonempty V)
    rintro _ ⟨P,rfl⟩
    have h := (Bridge.redundancy_ge_mutualInfo P f Q (fun x _ => hac x)).1
    change mutualInfo (Bridge.jointPrior P f) ≤ log2 (N/2)-ε
    simpa only [hrow, ← Finset.sum_mul, P.sum_one, one_mul] using h

theorem entropy_le_crossWeight {X : Type*} [Fintype X] [Nonempty X]
    (P : ProbDist X) (w : X → ℝ) (hn : ∀ x, 0 ≤ w x)
    (hm : ∑ x, w x ≤ 1) (hpos : ∀ x, 0 < P.pmf x → 0 < w x) :
    shannonEntropy P ≤ ∑ x, P.pmf x * (-log2 (w x)) := by
  classical
  let z : X := Classical.arbitrary X
  let Q : ProbDist X := ⟨fun x => w x + if x=z then 1-∑ x, w x else 0,
    fun x => add_nonneg (hn x) (by split_ifs <;> linarith), by simp [Finset.sum_add_distrib]⟩
  have hQ (x : X) : w x ≤ Q.pmf x := le_add_of_nonneg_right (by
    change 0 ≤ if x=z then 1-∑ x, w x else 0
    split_ifs <;> linarith)
  have hAC : AbsCont P Q := by
    intro x hzero
    by_contra! hh
    exact ((hpos x (lt_of_le_of_ne (P.nonneg x) (Ne.symm hh))).trans_le (hQ x)).ne' hzero
  have hk := Bridge.klDivergence_nonneg P Q hAC
  apply le_of_sub_nonneg
  unfold shannonEntropy
  rw [← Finset.sum_sub_distrib]
  refine hk.trans (Finset.sum_le_sum fun x _ => ?_)
  by_cases hp : 0 < P.pmf x
  · have hw := hpos x hp
    have hqp := hw.trans_le (hQ x)
    have hl : log2 (w x) ≤ log2 (Q.pmf x) :=
      div_le_div_of_nonneg_right (Real.log_le_log hw (hQ x)) (Real.log_nonneg (by norm_num))
    have he : log2 (P.pmf x / Q.pmf x) = log2 (P.pmf x) - log2 (Q.pmf x) := by
      unfold log2
      rw [Real.log_div hp.ne' hqp.ne', sub_div]
    rw [if_neg hp.not_ge, negPLogP, if_neg hp.not_ge, he]
    nlinarith [mul_le_mul_of_nonneg_left hl hp.le]
  · have hz := le_antisymm (le_of_not_gt hp) (P.nonneg x)
    simp [hz,negPLogP]

private noncomputable def cycleClosed (y : ZMod q) : Finset (ZMod q) :=
  Finset.univ.filter fun x => x = y ∨ (cycleGraph q).Adj x y

private theorem cycleClosed_card (hq : 5 ≤ q) (y : ZMod q) : (cycleClosed y).card = 3 := by
  let N : Finset (ZMod q) := Finset.univ.filter ((cycleGraph q).Adj y)
  have he : cycleClosed y = insert y N := by
    ext x
    simp only [cycleClosed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,N]
    exact or_congr_right ⟨SimpleGraph.Adj.symm, SimpleGraph.Adj.symm⟩
  rw [he, Finset.card_insert_of_notMem (by simp [N]), cycleGraph_regular hq y]

private theorem cycleClosed_injective (hq : 5 ≤ q) : Function.Injective (cycleClosed (q := q)) := by
  intro x y h
  by_contra! hn
  have hx : x ∈ cycleClosed y := h ▸ (by simp [cycleClosed] : x ∈ cycleClosed x)
  have hxy := ((Finset.mem_filter.mp hx).2).resolve_left hn
  have hex : ∃ z, (cycleGraph q).Adj x z ∧ z ≠ y := by
    by_contra! hh
    have hsmall : (Finset.univ.filter ((cycleGraph q).Adj x)).card ≤ 1 := by
      simpa using (Finset.card_mono (b := {y}) (fun z hz => Finset.mem_singleton.mpr
        (hh z (Finset.mem_filter.mp hz).2)))
    rw [cycleGraph_regular hq x] at hsmall
    omega
  obtain ⟨z,hxz,hzy⟩ := hex
  have hz : z ∈ cycleClosed y := h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hxz.symm⟩
  have hzy' := ((Finset.mem_filter.mp hz).2).resolve_left hzy
  exact cycle_no_triangle hq x y z hxy hzy'.symm hxz.symm

/-- Every output-set refinement of the noisy cycle has capacity at least
`log₂(q/2) - ε`. -/
theorem cycleGraphNoise_le_U {q : ℕ} [NeZero q] (hq : 5 ≤ q)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    log2 ((q : ℝ)/2) - ε ≤
      U (graphNoise (cycleGraph q) 2 (cycleGraph_regular hq) (by decide) ε hε hε₁) := by
  classical
  let W := graphNoise (cycleGraph q) 2 (cycleGraph_regular hq) (by decide) ε hε hε₁
  have hposT (x y : ZMod q) : 0 < W.trans x y ↔ x ∈ cycleClosed y := by
    rw [show 0 < W.trans x y ↔ x = y ∨ (cycleGraph q).Adj x y from
      positive_graphNoise_iff _ _ _ _ _ _ _ _ _]
    simp [cycleClosed]
  have hne : (Set.range fun R : OutputRefinement W => R.refined.capacity).Nonempty :=
    outputRefinement_nonempty W
  apply le_csInf hne
  rintro _ ⟨R,rfl⟩
  let V := R.refined
  let M := R.route.mass
  let J := V.joint (ProbDist.uniform : ProbDist (ZMod q))
  let N : ℝ := q
  have hN : 0 < N := Nat.cast_pos.mpr (by omega)
  have hJ (x : ZMod q) (A : Finset (ZMod q)) : J.pmf (x,A) = V.trans x A / N := by
    simp [J,DMC.joint,ProbDist.uniform,ZMod.card,N,div_eq_mul_inv,mul_comm]
  let active (A : Finset (ZMod q)) := ∃ x y, 0 < M x A y
  let center (A : Finset (ZMod q)) : ZMod q :=
    if h : active A then h.choose_spec.choose else 0
  have hsub (A : Finset (ZMod q)) (hA : active A) : A ⊆ cycleClosed (center A) := by
    intro x hx
    unfold center
    rw [dif_pos hA]
    exact (hposT _ _).mp (R.subset _ _ _ hA.choose_spec.choose_spec x hx)
  have hact (A : Finset (ZMod q)) (h : 0 < J.snd.pmf A) : active A := by
    by_contra hn
    change ¬ ∃ x y, 0 < M x A y at hn
    push Not at hn
    exact h.not_ge (show (∑ x, J.pmf (x,A)) ≤ 0 from Finset.sum_nonpos fun x _ => by
      rw [hJ, ← R.route.left]
      exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun y _ => hn x y) hN.le)
  let off (A : Finset (ZMod q)) (x : ZMod q) : Prop := A.card = 3 ∧ x ≠ center A
  let w (A : Finset (ZMod q)) (x : ZMod q) : ℝ := if x ∈ A then
      (if off A x then 1/4 else 1/2) else 0
  have hw (A : Finset (ZMod q)) (hA : active A) : (∑ x, w A x) ≤ 1 := by
    have hcard := Finset.card_mono (hsub A hA)
    rw [cycleClosed_card hq] at hcard
    unfold w
    rw [← Finset.sum_filter]
    have he : (Finset.univ.filter fun x => x ∈ A) = A := by ext x; simp
    rw [he]
    by_cases h : A.card = 3
    · have hc : center A ∈ A := by
        have he := Finset.eq_of_subset_of_card_le (hsub A hA) (by rw [cycleClosed_card hq, h])
        have hh : center A ∈ cycleClosed (center A) := by simp [cycleClosed]
        rwa [← he] at hh
      have hsplit (x : ZMod q) :
          (if off A x then (1/4 : ℝ) else 1/2) = 1/4 + if x = center A then 1/4 else 0 := by
        by_cases hx : x=center A <;> norm_num [off,h,hx]
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [Finset.sum_const, Finset.sum_ite_eq', if_pos hc, h]
      norm_num
    · have hle : A.card ≤ 2 := by omega
      simp only [off,h,false_and,ite_false,Finset.sum_const,nsmul_eq_mul]
      have hcast : (A.card : ℝ) ≤ 2 := by exact_mod_cast hle
      linarith
  have hdiag (A : Finset (ZMod q)) (x : ZMod q) (ho : off A x) : M x A x = 0 := by
    by_contra hh
    have hp : 0 < M x A x := lt_of_le_of_ne (R.route.nonneg _ _ _) (Ne.symm hh)
    have hA : active A := ⟨x,x,hp⟩
    have hsub' : A ⊆ cycleClosed x := fun z hz => (hposT _ _).mp (R.subset _ _ _ hp z hz)
    have hc y (hhy : A ⊆ cycleClosed y) : A = cycleClosed y :=
      Finset.eq_of_subset_of_card_le hhy (by rw [cycleClosed_card hq,ho.1])
    exact ho.2 (cycleClosed_injective hq ((hc x hsub').symm.trans (hc _ (hsub A hA))))
  have hCE : condEntropy J ≤ ∑ A, ∑ x, J.pmf (x,A) * (1 + if off A x then 1 else 0) := by
    rw [InfoTheory.Solutions.CommonInformationExactVsWyner.condEntropy_eq_sum_condDist]
    apply Finset.sum_le_sum
    intro A _
    by_cases hA : 0 < J.snd.pmf A
    · rw [dif_pos hA]
      let P := InfoTheory.Solutions.CommonInformationExactVsWyner.condDist J A hA
      have hpmf (x : ZMod q) (hx : 0 < P.pmf x) : x ∈ A := by
        have hp : 0 < J.pmf (x,A) := (div_pos_iff_of_pos_right hA).mp hx
        rw [hJ] at hp
        exact R.label x A ((div_pos_iff_of_pos_right hN).mp hp)
      have hwpos (x : ZMod q) (hx : 0 < P.pmf x) : 0 < w A x := by
        unfold w
        rw [if_pos (hpmf x hx)]
        split_ifs <;> norm_num
      have h := mul_le_mul_of_nonneg_left
        (entropy_le_crossWeight P (w A) (fun x => by unfold w; split_ifs <;> norm_num)
          (hw A (hact A hA)) hwpos) hA.le
      refine h.trans (le_of_eq ?_)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x ∈ A
      · have hlog : -log2 (w A x) = 1 + if off A x then 1 else 0 := by
          have logtwo : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          have h₂ : log2 (1/2 : ℝ) = -1 := by
            unfold log2
            rw [one_div,Real.log_inv]
            field_simp [logtwo]
          have h₄ : log2 (1/4 : ℝ) = -2 := by
            unfold log2
            rw [one_div,Real.log_inv,show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
            field_simp [logtwo] <;> norm_num
          by_cases ho : off A x <;> norm_num [w,h,ho,h₂,h₄]
        rw [hlog, ← mul_assoc]
        change (J.snd.pmf A * (J.pmf (x,A)/J.snd.pmf A)) * _ = _
        field_simp [hA.ne']
      · have hz : V.trans x A = 0 := le_antisymm
          (le_of_not_gt fun hp => h (R.label x A hp)) (V.nonneg x A)
        have hj : J.pmf (x,A) = 0 := by rw [hJ,hz,zero_div]
        have hp : P.pmf x = 0 := by change J.pmf (x,A)/J.snd.pmf A = 0; simp [hj]
        simp [hj,hp]
    · rw [dif_neg hA]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (J.nonneg _) (by split_ifs <;> norm_num)
  have hδ (x : ZMod q) : (∑ y, if x = y then (0 : ℝ) else W.trans x y) = ε := by
    have hf (y : ZMod q) : W.trans x y =
        (if x=y then 1-ε else 0) + (if x=y then 0 else W.trans x y) := by
      by_cases h : x=y <;> simp [W,graphNoise,h]
    have h := W.sum_one x
    have hh := Finset.sum_congr rfl (fun y (_ : y ∈ Finset.univ) => hf y)
    rw [Finset.sum_add_distrib] at hh
    have hs : (∑ y : ZMod q, if x=y then 1-ε else 0) = 1-ε := by simp
    linarith
  have hOff (x : ZMod q) : (∑ A, if off A x then V.trans x A else 0) ≤ ε := by
    rw [← hδ x]
    have hl (A) : V.trans x A = ∑ y, M x A y := (R.route.left x A).symm
    simp_rw [hl]
    rw [show (∑ A, if off A x then ∑ y, M x A y else 0) =
        ∑ A, ∑ y, if off A x then M x A y else 0 by
      apply Finset.sum_congr rfl
      intro A _
      by_cases h : off A x <;> simp [h], Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases h : x=y
    · subst y
      have hz : (∑ A, if off A x then M x A x else 0) = 0 :=
        Finset.sum_eq_zero fun A _ => by split_ifs with h; exact hdiag A x h; rfl
      simp [hz]
    · rw [if_neg h, ← R.route.right]
      exact Finset.sum_le_sum fun A _ => by split_ifs <;> first | exact le_rfl | exact R.route.nonneg _ _ _
  have hE : condEntropy J ≤ 1+ε := by
    refine hCE.trans ?_
    have ht (x : ZMod q) (A : Finset (ZMod q)) :
        J.pmf (x,A) * (1 + if off A x then 1 else 0) =
          J.pmf (x,A) + (if off A x then V.trans x A else 0) / N := by
      rw [hJ]
      split_ifs <;> ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (f := fun A x => if off A x then V.trans x A else 0)]
    have hsum : (∑ A, ∑ x, J.pmf (x,A)) = 1 := by
      rw [← Fintype.sum_prod_type_right]
      exact J.sum_one
    rw [hsum]
    apply add_le_add_right
    rw [div_le_iff₀ hN]
    have h := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hOff x)
    simpa [nsmul_eq_mul,ZMod.card,N,mul_comm] using h
  have hMI : V.mutualInfo ProbDist.uniform = log2 N - condEntropy J := by
    change mutualInfo J = _
    have hH := Known.shannonEntropy_joint_fst V (ProbDist.uniform : ProbDist (ZMod q))
    rw [Known.shannonEntropy_uniform,ZMod.card] at hH
    unfold mutualInfo condEntropy
    change shannonEntropy J.fst + _ - _ = _
    rw [hH]
    change log2 N + _ - _ = _
    ring
  refine le_trans ?_ (Known.mutualInfo_le_capacity V ProbDist.uniform)
  rw [hMI]
  have hlog : log2 (N/2) = log2 N - 1 := by
    unfold log2
    rw [Real.log_div hN.ne' (by norm_num),sub_div,div_self (Real.log_pos (by norm_num)).ne']
  change log2 (N/2)-ε ≤ _
  rw [hlog]
  linarith

/-- Exact output-set refinement value on the noisy cycle up to noise one half. -/
theorem cycleGraphNoise_U {q : ℕ} [NeZero q] (hq : 5 ≤ q)
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1/2) :
    U (graphNoise (cycleGraph q) 2 (cycleGraph_regular hq) (by decide) ε hε (by linarith)) =
      log2 ((q : ℝ)/2) - ε :=
  le_antisymm (cycleGraphNoise_U_le hq hε hε₂) (cycleGraphNoise_le_U hq hε (by linarith))

/-- Above noise one half, a decoder of the refined output cannot increase
the conditional entropy of the uniform cycle input beyond the unrefined value. -/
theorem cycleGraphNoise_U_high {q : ℕ} [NeZero q] (hq : 5 ≤ q)
    {ε : ℝ} (hε₂ : 1/2 ≤ ε) (hε₁ : ε < 1) :
    let W := graphNoise (cycleGraph q) 2 (cycleGraph_regular hq) (by decide)
      ε (by linarith) hε₁
    U W = log2 (q : ℝ) - binaryEntropy ε - ε ∧
      W.capacity = log2 (q : ℝ) - binaryEntropy ε - ε := by
  classical
  have hε : 0 < ε := by linarith
  have hε' : 0 < 1-ε := sub_pos.mpr hε₁
  let W := graphNoise (cycleGraph q) 2 (cycleGraph_regular hq) (by decide) ε hε hε₁
  let N : ℝ := q
  have hN : 0 < N := Nat.cast_pos.mpr (by omega)
  have hlog₂ : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hrow (x : ZMod q) :
      (∑ y, negPLogP (W.trans x y)) = binaryEntropy ε + ε := by
    dsimp only [W, graphNoise]
    simp only [apply_ite negPLogP, show negPLogP 0 = 0 by simp [negPLogP]]
    rw [cycle_triple_sum x hq]
    simp only [binaryEntropy, negPLogP, if_neg hε.not_ge, if_neg hε'.not_ge,
      if_neg (by linarith : ¬ ε / 2 ≤ 0), log2]
    rw [Real.log_div hε.ne' (by norm_num)]
    field_simp [hlog₂]
    ring_nf
    simp only [if_neg hε.not_ge]
    field_simp [hlog₂]
    ring
  have hupper : W.capacity ≤ log2 N - binaryEntropy ε - ε := by
    apply csSup_le (Known.capacity_set_nonempty W)
    rintro _ ⟨P,rfl⟩
    rw [Known.mutualInfo_eq_entropy_output_sub]
    simp_rw [hrow, ← Finset.sum_mul, P.sum_one, one_mul]
    have h := Bridge.shannonEntropy_le_log2_card ((W.joint P).snd)
    rw [ZMod.card] at h
    change _ ≤ log2 (q : ℝ) at h
    linarith
  have hlower : log2 N - binaryEntropy ε - ε ≤ U W := by
    have hposT (x y : ZMod q) : 0 < W.trans x y ↔ x ∈ cycleClosed y := by
      rw [show 0 < W.trans x y ↔ x = y ∨ (cycleGraph q).Adj x y from
        positive_graphNoise_iff _ _ _ _ _ _ _ _ _]
      simp [cycleClosed]
    apply le_csInf (outputRefinement_nonempty W)
    rintro _ ⟨R,rfl⟩
    let V := R.refined
    let M := R.route.mass
    let J := V.joint (ProbDist.uniform : ProbDist (ZMod q))
    have hJ (x : ZMod q) (A : Finset (ZMod q)) : J.pmf (x,A) = V.trans x A / N := by
      simp [J,DMC.joint,ProbDist.uniform,ZMod.card,N,div_eq_mul_inv,mul_comm]
    let active (A : Finset (ZMod q)) := ∃ x y, 0 < M x A y
    let center (A : Finset (ZMod q)) : ZMod q :=
      if h : active A then h.choose_spec.choose else 0
    have hsub (A : Finset (ZMod q)) (hA : active A) : A ⊆ cycleClosed (center A) := by
      intro x hx
      unfold center
      rw [dif_pos hA]
      exact (hposT _ _).mp (R.subset _ _ _ hA.choose_spec.choose_spec x hx)
    let w (A : Finset (ZMod q)) (x : ZMod q) : ℝ := if x ∈ A then
      (if A.card = 3 then W.trans x (center A) else 1/2) else 0
    have hwnd (x y : ZMod q) : W.trans x y ≤ 1/2 := by
      dsimp only [W, graphNoise]
      split_ifs <;> linarith
    have hw (A : Finset (ZMod q)) (hA : active A) : (∑ x, w A x) ≤ 1 := by
      have hcard := Finset.card_mono (hsub A hA)
      rw [cycleClosed_card hq] at hcard
      unfold w
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      by_cases h : A.card = 3
      · have hsum : (∑ x, W.trans x (center A)) = 1 := by
          have hsymm (x : ZMod q) : W.trans x (center A) = W.trans (center A) x := by
            dsimp only [W, graphNoise]
            rw [eq_comm (a := x), (cycleGraph q).adj_comm x (center A)]
          simp_rw [hsymm]
          exact W.sum_one _
        simp only [if_pos h]
        rw [← hsum]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => W.nonneg _ _)
      · simp only [if_neg h, Finset.sum_const, nsmul_eq_mul]
        have hle : (A.card : ℝ) ≤ 2 := by exact_mod_cast (show A.card ≤ 2 by omega)
        linarith
    have hroute (x : ZMod q) (A : Finset (ZMod q)) (y : ZMod q) (hm : 0 < M x A y) :
        0 < W.trans x y ∧ W.trans x y ≤ w A x := by
      have ht : M x A y ≤ W.trans x y := by
        rw [← R.route.right]
        exact Finset.single_le_sum (fun a _ => R.route.nonneg x a y) (Finset.mem_univ A)
      have hv : M x A y ≤ V.trans x A := by
        rw [← R.route.left]
        exact Finset.single_le_sum (fun z _ => R.route.nonneg x A z) (Finset.mem_univ y)
      refine ⟨hm.trans_le ht, ?_⟩
      change W.trans x y ≤ if x ∈ A then (if A.card = 3 then W.trans x (center A) else 1/2)
        else 0
      rw [if_pos (R.label x A (hm.trans_le hv))]
      by_cases hc : A.card = 3
      · have hsub' : A ⊆ cycleClosed y := fun z hz => (hposT _ _).mp (R.subset _ _ _ hm z hz)
        have hfull t (ht' : A ⊆ cycleClosed t) : A = cycleClosed t :=
          Finset.eq_of_subset_of_card_le ht' (by rw [cycleClosed_card hq, hc])
        have he := cycleClosed_injective hq
          ((hfull y hsub').symm.trans (hfull _ (hsub A ⟨x,y,hm⟩)))
        rw [if_pos hc, he]
      · rw [if_neg hc]
        exact hwnd _ _
    have hfind (x : ZMod q) (A : Finset (ZMod q)) (hp : 0 < J.pmf (x,A)) :
        ∃ y, 0 < M x A y := by
      rw [hJ, ← R.route.left] at hp
      by_contra! hn
      exact ((div_pos_iff_of_pos_right hN).mp hp).not_ge
        (Finset.sum_nonpos fun y _ => hn y)
    have hCE : condEntropy J ≤ ∑ A, ∑ x, J.pmf (x,A) * (-log2 (w A x)) := by
      rw [InfoTheory.Solutions.CommonInformationExactVsWyner.condEntropy_eq_sum_condDist]
      apply Finset.sum_le_sum
      intro A _
      by_cases hA : 0 < J.snd.pmf A
      · rw [dif_pos hA]
        let P := InfoTheory.Solutions.CommonInformationExactVsWyner.condDist J A hA
        have hJA : ∃ x, 0 < J.pmf (x,A) := by
          change 0 < ∑ x, J.pmf (x,A) at hA
          by_contra! hn
          exact hA.not_ge (Finset.sum_nonpos fun x _ => hn x)
        obtain ⟨x,hx⟩ := hJA
        obtain ⟨y,hy⟩ := hfind x A hx
        have h := mul_le_mul_of_nonneg_left
          (entropy_le_crossWeight P (w A)
            (fun t => by unfold w; split_ifs <;> first | exact W.nonneg _ _ | norm_num)
            (hw A ⟨x,y,hy⟩) (fun t ht => by
              obtain ⟨z,hz⟩ := hfind t A ((div_pos_iff_of_pos_right hA).mp ht)
              exact (hroute t A z hz).1.trans_le (hroute t A z hz).2)) hA.le
        refine h.trans (le_of_eq ?_)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        change J.snd.pmf A * (J.pmf (t,A) / J.snd.pmf A * _) = _
        field_simp [hA.ne']
      · rw [dif_neg hA]
        have hz (x : ZMod q) : J.pmf (x,A) = 0 := by
          refine le_antisymm ?_ (J.nonneg _)
          exact (Finset.single_le_sum (fun t _ => J.nonneg (t,A)) (Finset.mem_univ x)).trans
            (le_of_not_gt hA)
        simp [hz]
    have hweighted : (∑ A, ∑ x, J.pmf (x,A) * (-log2 (w A x))) ≤
        ∑ x, ∑ y, negPLogP (W.trans x y) / N := by
      have hJM (x : ZMod q) (A : Finset (ZMod q)) :
          J.pmf (x,A) = (∑ y, M x A y) / N := by
        rw [hJ]
        exact congrArg (· / N) (R.route.left x A).symm
      simp_rw [hJM, Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      have he : negPLogP (W.trans x y) = W.trans x y * (-log2 (W.trans x y)) := by
        unfold negPLogP
        by_cases ht : W.trans x y ≤ 0
        · rw [if_pos ht, le_antisymm ht (W.nonneg _ _), zero_mul]
        · rw [if_neg ht]
          ring
      rw [he, ← div_mul_eq_mul_div, ← R.route.right, Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro A _
      by_cases hm : 0 < M x A y
      · have hcomp := hroute x A y hm
        have hlog : log2 (W.trans x y) ≤ log2 (w A x) :=
          div_le_div_of_nonneg_right (Real.log_le_log hcomp.1 hcomp.2)
            (Real.log_nonneg (by norm_num))
        rw [← R.route.right x y] at hlog
        exact mul_le_mul_of_nonneg_left (neg_le_neg hlog) (div_nonneg hm.le hN.le)
      · have hz := le_antisymm (le_of_not_gt hm) (R.route.nonneg x A y)
        change M x A y / N * _ ≤ M x A y / N * _
        simp [hz]
    have hE : condEntropy J ≤ binaryEntropy ε + ε := by
      refine hCE.trans (hweighted.trans (le_of_eq ?_))
      simp_rw [← Finset.sum_div, hrow]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      change (N * (binaryEntropy ε + ε)) / N = _
      exact mul_div_cancel_left₀ _ hN.ne'
    have hMI : V.mutualInfo ProbDist.uniform = log2 N - condEntropy J := by
      change mutualInfo J = _
      have hH := Known.shannonEntropy_joint_fst V (ProbDist.uniform : ProbDist (ZMod q))
      rw [Known.shannonEntropy_uniform,ZMod.card] at hH
      unfold mutualInfo condEntropy
      change shannonEntropy J.fst + _ - _ = _
      rw [hH]
      change log2 N + _ - _ = _
      ring
    refine le_trans ?_ (Known.mutualInfo_le_capacity V ProbDist.uniform)
    rw [hMI]
    linarith
  change U W = _ ∧ W.capacity = _
  have hchain := U_le_capacity W
  exact ⟨le_antisymm (hchain.trans hupper) hlower, le_antisymm hupper (hlower.trans hchain)⟩

/-- The two-branch expression for odd cycles with the explicit cosine formula
for the frozen Lovász theta number substituted. -/
theorem oddCycleGraphNoise_thetaCirc (m : ℕ) (hm : 2 ≤ m) [NeZero (2*m+1)]
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    let q := 2*m+1
    let t := (q : ℝ)*Real.cos (Real.pi/(q : ℝ))/(1+Real.cos (Real.pi/(q : ℝ)))
    thetaCirc (graphNoise (cycleGraph q) 2 (cycleGraph_regular (by omega)) (by decide) ε hε hε₁) =
      if ε ≤ 1-t/(q : ℝ) then (1-ε)*log2 t + ε*log2 (((q : ℝ)-t)/2)
      else log2 (q : ℝ) - binaryEntropy ε - ε*log2 2 := by
  dsimp only
  rw [cycleGraphNoise_thetaCirc (by omega : 5 ≤ 2*m+1) hε hε₁,
    HaemersQuantumFunctionalBarrier.lovaszTheta_oddCycle m hm]

/-- The odd-cycle theta value strictly improves on the output-set refinement
converse throughout the interval where the refinement value is affine. -/
theorem oddCycleGraphNoise_thetaCirc_lt_U (m : ℕ) (hm : 2 ≤ m) [NeZero (2*m+1)]
    {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1/2) :
    let W := graphNoise (cycleGraph (2*m+1)) 2 (cycleGraph_regular (by omega)) (by decide)
      ε hε (by linarith)
    thetaCirc W < U W := by
  let q := 2*m+1
  let N : ℝ := q
  let T := lovaszTheta (cycleGraph q)
  have hn : 5 ≤ q := by omega
  have hN : 0 < N := Nat.cast_pos.mpr (by omega)
  have hT : 0 < T := by
    obtain ⟨t,ht,_,he,_⟩ := lovaszTheta_constant (cycleGraph q)
    change 0 < lovaszTheta (cycleGraph q)
    rw [he]
    exact inv_pos.mpr ht
  have hTN : T < N/2 := HaemersQuantumFunctionalBarrier.lovaszTheta_oddCycle_lt_half m hm
  have hsmall : ε ≤ 1-T/N := by
    have h := (div_lt_iff₀ hN).mpr (show T < (1/2)*N by linarith)
    linarith
  dsimp only
  rw [cycleGraphNoise_U (q := q) hn hε hε₂,
    cycleGraphNoise_thetaCirc (q := q) hn hε (by linarith), if_pos hsmall]
  have hpos : 0 < (N-T)/2 := by linarith
  have hl₀ : log2 T < log2 (N/2) :=
    div_lt_div_of_pos_right (Real.log_lt_log hT hTN) (Real.log_pos (by norm_num))
  have hl₁ : log2 T + log2 ((N-T)/2) < 2*log2 (N/2)-1 := by
    have hprod : T*((N-T)/2) < (N/2)^2/2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hTN.ne)]
    have hl := Real.log_lt_log (mul_pos hT hpos) hprod
    rw [Real.log_mul hT.ne' hpos.ne',
      Real.log_div (pow_ne_zero _ (div_pos hN two_pos).ne') (by norm_num),Real.log_pow] at hl
    unfold log2
    have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [show 2*(Real.log (N/2)/Real.log 2)-1 =
      (2*Real.log (N/2)-Real.log 2)/Real.log 2 by field_simp [h₂.ne']]
    rw [← add_div]
    exact div_lt_div_of_pos_right (by simpa using hl) h₂
  change (1-ε)*log2 T + ε*log2 ((N-T)/2) < log2 (N/2)-ε
  nlinarith [mul_nonneg (show 0 ≤ 1-2*ε by linarith) (sub_nonneg.mpr hl₀.le),
    mul_pos hε (sub_pos.mpr hl₁)]

private theorem cycle_linear_lt_entropy {N T ε : ℝ}
    (hN : 0 < N) (hT : 0 < T) (hTN : T < N) (hε : 0 < ε)
    (hsmall : ε < 1-T/N) :
    (1-ε)*log2 T + ε*log2 ((N-T)/2) < log2 N - binaryEntropy ε - ε := by
  have hq : 0 < 1-T/N := sub_pos.mpr ((div_lt_one hN).mpr hTN)
  have hq' : 0 < T/N := div_pos hT hN
  have hε' : 0 < 1-ε := by linarith
  let P : ProbDist Bool := ⟨fun x => if x then ε else 1-ε,
    fun x => by cases x; exact hε'.le; exact hε.le, by simp⟩
  let Q : ProbDist Bool := ⟨fun x => if x then 1-T/N else T/N,
    fun x => by cases x; exact hq'.le; exact hq.le, by simp⟩
  have hac : AbsCont P Q := by
    intro x hx
    cases x
    · exact (hq'.ne' hx).elim
    · exact (hq.ne' hx).elim
  have hpos : 0 < klDivergence P Q := by
    by_contra! h
    have he := (Bridge.klDivergence_eq_zero_iff P Q hac).mp
      (le_antisymm h (Bridge.klDivergence_nonneg P Q hac))
    exact hsmall.ne (congrArg (fun D : ProbDist Bool => D.pmf true) he)
  have hdiff : klDivergence P Q =
      (log2 N - binaryEntropy ε - ε) - ((1-ε)*log2 T + ε*log2 ((N-T)/2)) := by
    unfold klDivergence
    simp only [P,Q,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
      if_neg hε.not_ge,if_neg hε'.not_ge, binaryEntropy,negPLogP,log2]
    rw [show 1-T/N = (N-T)/N by field_simp [hN.ne'],
      Real.log_div hε.ne' (div_pos (sub_pos.mpr hTN) hN).ne',
      Real.log_div hε'.ne' hq'.ne', Real.log_div (sub_pos.mpr hTN).ne' hN.ne',
      Real.log_div hT.ne' hN.ne',
      Real.log_div (sub_pos.mpr hTN).ne' (by norm_num : (2 : ℝ) ≠ 0)]
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    ring
  rw [hdiff] at hpos
  exact sub_pos.mp hpos

/-- The theta bound strictly improves on the output-set refinement bound
throughout the low branch, including noise levels above one half. -/
theorem oddCycleGraphNoise_thetaCirc_lt_U_full (m : ℕ) (hm : 2 ≤ m) [NeZero (2*m+1)]
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 -
      lovaszTheta (cycleGraph (2*m+1)) / (Fintype.card (ZMod (2*m+1)) : ℝ)) :
    let W := graphNoise (cycleGraph (2*m+1)) 2 (cycleGraph_regular (by omega)) (by decide)
      ε hε (by
        have hN : (0 : ℝ) < Fintype.card (ZMod (2*m+1)) := by positivity
        obtain ⟨t,ht,_,he,_⟩ := lovaszTheta_constant (cycleGraph (2*m+1))
        have hp : 0 < lovaszTheta (cycleGraph (2*m+1)) := by rw [he]; exact inv_pos.mpr ht
        linarith [div_pos hp hN])
    thetaCirc W < U W := by
  have hn : 5 ≤ 2*m+1 := by omega
  let N : ℝ := (2*m+1 : ℕ)
  let T := lovaszTheta (cycleGraph (2*m+1))
  have hN : 0 < N := Nat.cast_pos.mpr (by omega)
  have hT : 0 < T := by
    obtain ⟨t,ht,_,he,_⟩ := lovaszTheta_constant (cycleGraph (2*m+1))
    change 0 < lovaszTheta _
    rw [he]
    exact inv_pos.mpr ht
  have hTN : T < N := by
    linarith [HaemersQuantumFunctionalBarrier.lovaszTheta_oddCycle_lt_half m hm]
  have hs : ε < 1-T/N := by simpa [ZMod.card, T, N] using hsmall
  have hε₁ : ε < 1 := by linarith [div_pos hT hN]
  by_cases hhalf : ε ≤ 1/2
  · exact oddCycleGraphNoise_thetaCirc_lt_U m hm hε hhalf
  · have hh : 1/2 ≤ ε := (lt_of_not_ge hhalf).le
    dsimp only
    rw [(cycleGraphNoise_U_high hn hh hε₁).1,
      cycleGraphNoise_thetaCirc hn hε hε₁, if_pos hs.le]
    exact cycle_linear_lt_entropy hN hT hTN hε hs

private def pentagonEdge (p : ZMod 5 × Fin 2) : ZMod 5 := p.1 - p.2.val

private theorem pentagonEdge_diagonal :
    ∀ v : ZMod 5, ∀ i j : Fin 2, pentagonEdge (v,i) = pentagonEdge (v,j) ↔ i = j := by
  decide

private theorem pentagonEdge_separated :
    ∀ v w : ZMod 5, v ≠ w → ¬ (cycleGraph 5).Adj v w →
      ∀ i j : Fin 2, pentagonEdge (v,i) ≠ pentagonEdge (w,j) := by
  change ∀ v w : ZMod 5, v ≠ w → ¬ (v ≠ w ∧ (v-w = 1 ∨ w-v = 1)) →
    ∀ i j : Fin 2, pentagonEdge (v,i) ≠ pentagonEdge (w,j)
  decide

/-- The two incident edges at each vertex give a rank-five, block-size-two
representation of the pentagon. The odd-cycle fractional lower bound is sharp. -/
theorem pentagon_fractionalMinrank (F : Type*) [Field F] :
    HaemersQuantumFunctionalBarrier.fractionalMinrank F (cycleGraph 5) = 5/2 := by
  classical
  refine le_antisymm ?_ (by
    simpa using (HaemersQuantumFunctionalBarrier.fractionalMinrank_oddCycle_ge (F := F) 2 (by decide)))
  let L : Matrix (ZMod 5 × Fin 2) (ZMod 5) F :=
    Matrix.of fun a k => if k = pentagonEdge a then 1 else 0
  have hentry (a b : ZMod 5 × Fin 2) :
      (L * L.transpose) a b = if pentagonEdge a = pentagonEdge b then 1 else 0 := by
    rw [Matrix.mul_apply]
    simp only [L, Matrix.of_apply, Matrix.transpose_apply, ite_mul, one_mul, zero_mul]
    simp
  have hfit : HaemersQuantumFunctionalBarrier.FractionalFits (cycleGraph 5) (L * L.transpose) := by
    constructor
    · intro v
      ext i j
      change (L * L.transpose) (v,i) (v,j) = _
      rw [hentry]
      simp [pentagonEdge_diagonal, Matrix.one_apply]
    · intro v w hne hn
      ext i j
      change (L * L.transpose) (v,i) (w,j) = _
      rw [hentry]
      simp [pentagonEdge_separated v w hne hn i j]
  have hrank : (L * L.transpose).rank ≤ 5 :=
    (Matrix.rank_mul_le_left _ _).trans (by simpa only [ZMod.card] using L.rank_le_card_width)
  exact (HaemersQuantumFunctionalBarrier.fractionalMinrank_le (by decide : 0 < 2) hfit).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast hrank) (by positivity))

/-- The exact refinement and both printed comparisons on the rational pentagon. -/
theorem noisyPentagon_refinement_and_fractional (F : Type*) [Field F] :
    U noisyPentagon = log2 (5/2) - 1/100 ∧ (1.311928 : ℝ) < U noisyPentagon ∧
    (1.321928 : ℝ) < log2 (HaemersQuantumFunctionalBarrier.fractionalMinrank F (cycleGraph 5)) ∧
    thetaCirc noisyPentagon < U noisyPentagon ∧
    thetaCirc noisyPentagon < log2 (HaemersQuantumFunctionalBarrier.fractionalMinrank F (cycleGraph 5)) := by
  have hU := cycleGraphNoise_U (q := 5) (by decide) (ε := 1/100) (by norm_num) (by norm_num)
  have hU' : U noisyPentagon = log2 (5/2) - 1/100 := by
    simpa only [noisyPentagon, Nat.cast_ofNat] using hU
  rw [hU', pentagon_fractionalMinrank F]
  exact ⟨rfl, by linarith [pentagon_log_five_halves_gt], pentagon_log_five_halves_gt,
    by linarith [noisyPentagon_thetaCirc_lt, pentagon_log_five_halves_gt],
    by linarith [noisyPentagon_thetaCirc_lt, pentagon_log_five_halves_gt]⟩

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
