import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairPrefixMarkLaw
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTwoEndedAveraging

/-! Both traversals use the same leader-prefix law, with orientation supplied by
an actual gap list and its reverse. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

set_option maxHeartbeats 800000 in
/-- On any positive-probability good mark outcome, construct the actual
ordered traversal and control its mean over the independent skip. -/
theorem exists_pairTwoEnded_good_plan
    (leader follower : List ℕ) {A B T l ν v : ℕ} {u S k β τ Λ : ℝ}
    (hlB : leader.length = B) (hfB : follower.length = B) (hA : A ≤ B)
    (hν : 0 < ν) (hv : 0 < v) (hl : 0 < l) (hB : 0 < B)
    (hk : 0 ≤ k) (hβ : 0 < β) (hτ : 0 < τ)
    (hAu : (A : ℝ) ≤ u*(B : ℝ)) (hT : (T : ℝ) ≤ τ*(B : ℝ))
    (hskip : τ*(B : ℝ) ≤ (T : ℝ)+1)
    (hS : 0 ≤ 2+S) (hu : (2+S)*u=1-2*τ) (hΛ : Λ ≤ 3*τ*(B : ℝ)/4)
    (hscale : (v : ℝ) < 110*(B : ℝ)/l)
    (hz : ∀ a N, a+N ≤ B → windowZeroCount (fun j => (leader.getD j 0 : ℝ)) a N ≤ 2*(N : ℝ)+7*(B : ℝ)/l)
    (hcut : ∀ h : ℕ, v<h → h≤B → slidingDeficit (fun j => (follower.getD j 0 : ℝ)) B 1 h ≤ (B : ℝ)/4)
    (hreg : ∀ a N : ℕ, a+N≤B → ∀ h : ℕ, 0<h → h≤B →
      |slidingDeficit (fun j => (follower.getD (a+j) 0 : ℝ)) N 1 h -
        (N : ℝ)/B*slidingDeficit (fun j => (follower.getD j 0 : ℝ)) B 1 h|
          ≤ 13*(B : ℝ)/l+3*h)
    (ω : PairPrefixMarkOutcome leader A ν v)
    (hω : 0 < pairPrefixMarkWeight leader A ν v k β ω)
    (hgood : pairPrefixMarkedExcess leader A ν v ω ≤ (A : ℝ)*S+Λ+τ*(B : ℝ)/4) :
    let E := pairPrefixMarkedExcess leader A ν v ω
    let W := pairPrefixMarkedWidth leader A ν v ω
    let D := (1/4 : ℝ)+1361/(τ*(l : ℝ))
    ∃ steps : List PairTraversalStep,
      steps.flatMap PairTraversalStep.leaderGaps = leader.take A ∧
      ((steps.map PairTraversalStep.excess).sum : ℝ) = E ∧
      (A : ℝ)+(1-D)*E-D*W ≤ pairMeanSkipLength T steps follower ∧
      0 ≤ pairMeanSkipLength T steps follower ∧ pairMeanSkipLength T steps follower ≤ B := by
  have hA' : A ≤ leader.length := hlB ▸ hA
  obtain ⟨steps,hsteps,hw,he,hwin⟩ := exists_pairLeader_prefix_global_plan leader hA' hν hv hk hβ ω hω
  change ((steps.map PairTraversalStep.excess).sum : ℝ) = pairPrefixMarkedExcess leader A ν v ω at he
  have hW : ((steps.map PairTraversalStep.markedWidth).sum : ℝ) = pairPrefixMarkedWidth leader A ν v ω := by
    rw [hw,Nat.cast_sum]
    simp only [pairPrefixMarkedWidth,pairPieceMarkedWidth,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  have hlen : (steps.flatMap PairTraversalStep.leaderGaps).length = A := by
    rw [hsteps,List.length_take,min_eq_left hA']
  have hwidth (step : PairTraversalStep) (hs : step ∈ steps) (hp : 0<step.excess) :
      v<step.reservedWidth ∧ (step.reservedWidth : ℝ) ≤ 337*(B : ℝ)/l := by
    obtain ⟨a,ha,hslice⟩ := hwin step hs hp
    exact pairTraversal_markedWidth_bounds (B:=B) (l:=l) step hp hslice (ha.trans hA')
      (hz a v (ha.trans hA)) hscale
  have hbudget := pairTraversal_noCross_budget hAu hT hS hu (he.trans_le hgood) hΛ
  have hfit : T+pairReservedWidth steps ≤ B := by
    rw [pairReservedWidth_eq,hlen]
    omega
  have hmean := pairTraversal_skip_mean_lower (v:=v) (T:=T) (l:=(l : ℝ)) (τ:=τ) follower
    (by rw [hfB]; exact_mod_cast hB) (by exact_mod_cast hl) hτ (by rwa [hfB])
    (by simpa only [hfB] using hcut) (by simpa only [hfB] using hreg) steps
    (hfB ▸ hfit) (by simpa only [hfB] using hwidth)
  dsimp only at hmean ⊢
  rw [hlen,he,hW] at hmean
  refine ⟨steps,hsteps,he,hmean,?_,?_⟩
  · unfold pairMeanSkipLength
    positivity
  · unfold pairMeanSkipLength
    apply (div_le_iff₀ (by positivity : 0 < (T : ℝ)+1)).mpr
    calc
      _ ≤ ∑ _ ∈ Finset.range (T+1), (B : ℝ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        have hh := pairTraversal_length_add_shortfall steps (follower.drop s)
        exact_mod_cast (show (pairTraversal steps (follower.drop s)).length ≤ B by omega)
      _ = _ := by simp [nsmul_eq_mul,mul_comm]

set_option maxHeartbeats 800000 in
/-- Apply the manuscript's moment and concentration estimates to the actual
prefix of an ordered gap word. -/
theorem pairPrefixMarkActualStats (gaps : List ℕ) {A l ν : ℕ}
    (hν : 0 < ν) (hl : 110 ≤ l) (hBl : l ≤ gaps.length) (hA : A≤gaps.length)
    (hAhalf : (A : ℝ) ≤ (gaps.length : ℝ)/2) (Γ : Set ℝ) {k β τ : ℝ}
    (hk : 0 ≤ k) (hβ : 0 < β) (hτ : 0 < τ) (hΓk : 1+k ∈ Γ) (hΓkβ : 1+(k+β) ∈ Γ)
    (v : ℕ) (hv_eq : v = pairSelectedWidth (fun j => (gaps.getD j 0 : ℝ)) gaps.length) (hv : 0 < v)
    (hρ : pairBlockDensity (fun j => (gaps.getD j 0 : ℝ)) gaps.length ≤ 2)
    (hx : pairBlockDensity (fun j => (gaps.getD j 0 : ℝ)) gaps.length-1 > -(181/1000 : ℝ))
    (hZ : ∀ a N, a+N≤gaps.length →
      |windowZeroCount (fun j => (gaps.getD j 0 : ℝ)) a N-
        pairBlockDensity (fun j => (gaps.getD j 0 : ℝ)) gaps.length*N| ≤ 7*(gaps.length : ℝ)/l)
    (hF : ∀ a N, a+N≤gaps.length → ∀ c ∈ Γ, ∀ h, 0 < h → h ≤ gaps.length →
      |slidingDeficit (fun j => (gaps.getD (a+j) 0 : ℝ)) N c h -
        (N : ℝ)/gaps.length*slidingDeficit (fun j => (gaps.getD j 0 : ℝ)) gaps.length c h|
          ≤ (5*c+8)*(gaps.length : ℝ)/l+3*c*h) :
    let g := fun j => (gaps.getD j 0 : ℝ)
    let B := gaps.length
    let H := pairNormalizedExcess g B v
    let V := (H k-H (k+β))/β
    let S := H k+k*V
    let Λ := pairMarkError B l ν k β
    let p := pairPrefixMarkWeight gaps A ν v k β
    let e := pairPrefixMarkedExcess gaps A ν v
    let w := pairPrefixMarkedWidth gaps A ν v
    let Mexcess := ∑ ω, p ω*e ω
    let Mwidth := ∑ ω, p ω*w ω
    Mwidth ≤ (A : ℝ)*V+Λ ∧ (A : ℝ)*(S-β)-Λ ≤ Mexcess ∧ Mexcess ≤ (A : ℝ)*S+Λ ∧
      (∑ ω, if Mexcess+τ*(B : ℝ)/4 < e ω then p ω else 0) ≤
        32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2) := by
  subst v
  let g := fun j => (gaps.getD j 0 : ℝ)
  let B := gaps.length
  let v := pairSelectedWidth g B
  let start (i : Fin ν) := pairPieceStart A ν i.val
  let width (i : Fin ν) := (pairGapPiece gaps A ν i.val).length
  have hp (i : Fin ν) : start i+width i ≤ B := by
    dsimp only [start,width,B]
    rw [pairGapPiece_length gaps hA i.isLt]
    exact (pairPiece_end_le A i.isLt).trans hA
  have hB : 0 < B := by dsimp only [B]; omega
  have hl' : 0 < l := by omega
  have hwidthsum : (∑ i : Fin ν, (width i : ℝ)) = A := by
    simp only [width,pairGapPiece_length gaps hA,Fin.isLt,← Nat.cast_sum,pairPieceWidth_sum A hν]
  have hw (i : Fin ν) : (width i : ℝ) ≤ (B : ℝ)/(2*(ν : ℝ))+1 := by
    have hν' : 0 < (ν : ℝ) := Nat.cast_pos.mpr hν
    have hs := pairPieceWidth_le A hν i.val
    have hd := div_le_div_of_nonneg_right hAhalf hν'.le
    dsimp only [width]
    rw [pairGapPiece_length gaps hA i.isLt]
    rw [div_div] at hd
    linarith only [hs,hd]
  have hz (i : Fin ν) : windowZeroCount g (start i) (width i) ≤ 2*(width i : ℝ)+7*(B : ℝ)/l := by
    have h := (abs_le.mp (hZ (start i) (width i) (hp i))).2
    have h' := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (width i))
    linarith only [h,h']
  have hm := pairMarksMean_piece_bounds g (fun _ => Nat.cast_nonneg _) hB hl Γ hv hρ hx hZ hF
    hk hβ hΓk hΓkβ start width hp
  have ht := pairActualMarks_tail g (fun _ => Nat.cast_nonneg _) hν hv hl' hBl hτ hβ.le k start width hw hz
  dsimp only at hm ht ⊢
  rw [hwidthsum] at hm
  rw [pairPrefixMarkedWidth_mean gaps A ν hv k β, pairPrefixMarkedExcess_mean gaps A ν hv k β]
  exact ⟨hm.1,hm.2.1,hm.2.2,ht⟩

/-- The mean of the signed traversal lower bound uses the actual width and
excess means with their original coefficients. -/
theorem pairTraversal_weighted_gain_mean {X : Type*} [Fintype X] (p e w : X → ℝ)
    (hp : ∑ x, p x = 1) (A D : ℝ) :
    (∑ x, p x*(A+(1-D)*e x-D*w x)) = A+(1-D)*(∑ x, p x*e x)-D*(∑ x, p x*w x) := by
  simp only [mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul]
  have he : (∑ x, p x*((1-D)*e x)) = (1-D)*(∑ x, p x*e x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hw : (∑ x, p x*(D*w x)) = D*(∑ x, p x*w x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [he,hw]

/-- Bound the weighted traversal gain and the absolute scale used when the
good event fails. -/
theorem pairTraversal_weighted_gain_bounds {X : Type*} [Fintype X] (p e w : X → ℝ)
    (hp₀ : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    {A B u S V β Λ D : ℝ} (hB : 0 ≤ B) (hAB : A ≤ B)
    (hA : A ≤ u*B) (hA' : u*B ≤ A+1) (hV : 0 ≤ V ∧ V ≤ 1) (hS : -4 ≤ S ∧ S ≤ 4)
    (hβ : 0 ≤ β) (hD : 1/4 ≤ D ∧ D ≤ 1)
    (he : ∀ x, 0 ≤ e x ∧ e x ≤ 3*B) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B)
    (hE : A*(S-β)-Λ ≤ ∑ x, p x*e x) (hW : (∑ x, p x*w x) ≤ A*V+Λ) :
    let F := fun x => A+(1-D)*e x-D*w x
    (∀ x, F x ≤ 5*B) ∧
      u*B*(1+3/4*(S-β)-V/4) - Λ - 4*(D-1/4)*B - (4+β) ≤ ∑ x, p x*F x := by
  dsimp only
  constructor
  · intro x
    have hE' := mul_le_mul_of_nonneg_right (show 1-D ≤ 1 by linarith only [hD.1]) (he x).1
    have hW' := mul_nonneg (show 0 ≤ D by linarith only [hD.1]) (hw x).1
    linarith only [hAB,hB,(he x).2,hE',hW']
  · rw [pairTraversal_weighted_gain_mean p e w hp A D]
    have hW' : (∑ x, p x*w x) ≤ B := by
      calc
        _ ≤ ∑ x, p x*B := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hw x).2 (hp₀ x)
        _ = _ := by rw [← Finset.sum_mul,hp,one_mul]
    have hE' : (∑ x, p x*e x) ≤ 3*B := by
      calc
        _ ≤ ∑ x, p x*(3*B) := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (he x).2 (hp₀ x)
        _ = _ := by rw [← Finset.sum_mul,hp,one_mul]
    exact pairTraversal_mean_algebra hA hA' hV hS hβ hD.1 hW hE hW' hE'

set_option maxHeartbeats 1200000 in
/-- Join two independently marked traversals of the actual block words,
with the second word leading on its reversed suffix. -/
theorem pairTwoEnded_actual_averaging (first second : List ℕ) {A B T l ν v : ℕ}
    {u S V k β τ Λ D : ℝ}
    (hfirst : first.length = B) (hsecond : second.length = B) (hAB : A ≤ B)
    (hB : 0 < B) (hl : 1 ≤ l) (hν : 0 < ν) (hv : 0 < v)
    (hA : (A : ℝ) ≤ u*(B : ℝ)) (hA' : u*(B : ℝ) ≤ (A : ℝ)+1)
    (hT : (T : ℝ) ≤ τ*(B : ℝ)) (hτ : 0 < τ) (hβ : 0 ≤ β)
    (hV : 0 ≤ V ∧ V ≤ 1) (hS : -4 ≤ S ∧ S ≤ 4) (hS' : 0 ≤ 2+S)
    (hu : (2+S)*u=1-2*τ) (hΛ : Λ ≤ 3*τ*(B : ℝ)/4) (hD : 1/4 ≤ D ∧ D ≤ 1)
    (hZ : ∀ gaps ∈ [first,second.reverse], ((gaps.take A).sum : ℝ) ≤ 3*(B : ℝ))
    (hstats : ∀ gaps ∈ [first,second.reverse],
      let p := pairPrefixMarkWeight gaps A ν v k β
      let e := pairPrefixMarkedExcess gaps A ν v
      let w := pairPrefixMarkedWidth gaps A ν v
      let μ := ∑ ω, p ω*e ω
      (∑ ω, p ω*w ω) ≤ (A : ℝ)*V+Λ ∧ (A : ℝ)*(S-β)-Λ ≤ μ ∧ μ ≤ (A : ℝ)*S+Λ ∧
        (∑ ω, if μ+τ*(B : ℝ)/4 < e ω then p ω else 0) ≤
          32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2))
    (hplan : ∀ leader follower : List ℕ,
      (leader=first ∧ follower=second ∨ leader=second.reverse ∧ follower=first.reverse) →
      ∀ ω : PairPrefixMarkOutcome leader A ν v,
        0 < pairPrefixMarkWeight leader A ν v k β ω →
        pairPrefixMarkedExcess leader A ν v ω ≤ (A : ℝ)*S+Λ+τ*(B : ℝ)/4 →
        ∃ steps : List PairTraversalStep,
          steps.flatMap PairTraversalStep.leaderGaps = leader.take A ∧
          ((steps.map PairTraversalStep.excess).sum : ℝ) = pairPrefixMarkedExcess leader A ν v ω ∧
          (A : ℝ)+(1-D)*pairPrefixMarkedExcess leader A ν v ω-D*pairPrefixMarkedWidth leader A ν v ω ≤
            pairMeanSkipLength T steps follower ∧
          0 ≤ pairMeanSkipLength T steps follower ∧ pairMeanSkipLength T steps follower ≤ B) :
    2*u*(1+3/4*(S-β)-V/4)*(B : ℝ) -
      2*(Λ+4*(D-1/4)*(B : ℝ)+(4+β)) -
      12*(B : ℝ)*(32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2)) ≤
      (pairLcsLength (unitGapWord false first) (unitGapWord false second) : ℝ) := by
  classical
  let p (gaps : List ℕ) := pairPrefixMarkWeight gaps A ν v k β
  let e (gaps : List ℕ) := pairPrefixMarkedExcess gaps A ν v
  let w (gaps : List ℕ) := pairPrefixMarkedWidth gaps A ν v
  let μ (gaps : List ℕ) := ∑ ω, p gaps ω*e gaps ω
  let G (gaps : List ℕ) (ω : PairPrefixMarkOutcome gaps A ν v) :=
    0 < p gaps ω ∧ e gaps ω ≤ μ gaps+τ*(B : ℝ)/4
  let F (gaps : List ℕ) (ω : PairPrefixMarkOutcome gaps A ν v) :=
    (A : ℝ)+(1-D)*e gaps ω-D*w gaps ω
  have hb : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
  have ha : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hp₀ (gaps : List ℕ) := pairPrefixMarkWeight_nonneg gaps A ν v k hβ
  have hp₁ (gaps : List ℕ) := pairPrefixMarkWeight_sum_one gaps A ν hv k β
  have hG (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) (ω : PairPrefixMarkOutcome gaps A ν v)
      (h : G gaps ω) : e gaps ω ≤ (A : ℝ)*S+Λ+τ*(B : ℝ)/4 :=
    h.2.trans (add_le_add_left (hstats gaps hg).2.2.1 _)
  have hbad (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) :
      (∑ ω, if G gaps ω then 0 else p gaps ω) ≤
        32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2) := by
    refine le_trans ?_ (hstats gaps hg).2.2.2
    apply le_of_eq
    refine Finset.sum_congr rfl fun ω _ => ?_
    change (if G gaps ω then 0 else p gaps ω) =
      if μ gaps+τ*(B : ℝ)/4 < e gaps ω then p gaps ω else 0
    by_cases hp : 0 < p gaps ω
    · by_cases he : μ gaps+τ*(B : ℝ)/4 < e gaps ω
      · simp only [G,hp,he,not_le.mpr he, true_and,ite_false,ite_true]
      · simp only [G,hp,he,le_of_not_gt he,true_and,ite_false,ite_true]
    · have hzero : p gaps ω = 0 := le_antisymm (le_of_not_gt hp) (hp₀ gaps ω)
      simp only [hzero,ite_self]
  have hW (gaps : List ℕ) (hg : gaps.length = B) (ω : PairPrefixMarkOutcome gaps A ν v) :
      0 ≤ w gaps ω ∧ w gaps ω ≤ (B : ℝ) := by
    have hh := pairPrefixMarkedWidth_bounds gaps (hg ▸ hAB) hν hv ω
    exact ⟨hh.1,hh.2.trans ha⟩
  have hE (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse])
      (ω : PairPrefixMarkOutcome gaps A ν v) : 0 ≤ e gaps ω ∧ e gaps ω ≤ 3*(B : ℝ) := by
    have hh := pairPrefixMarkedExcess_bounds gaps hν hv ω
    exact ⟨hh.1,hh.2.trans (hZ gaps hg)⟩
  have hleft : first ∈ [first,second.reverse] := by simp
  have hright : second.reverse ∈ [first,second.reverse] := by simp
  have hrevB : second.reverse.length = B := by simpa using hsecond
  have hF₁ := pairTraversal_weighted_gain_bounds (p first) (e first) (w first) (hp₀ first) (hp₁ first)
    hb ha hA hA' hV hS hβ hD (hE first hleft) (hW first hfirst)
    (hstats first hleft).2.1 (hstats first hleft).1
  have hF₂ := pairTraversal_weighted_gain_bounds (p second.reverse) (e second.reverse) (w second.reverse)
    (hp₀ second.reverse) (hp₁ second.reverse) hb ha hA hA' hV hS hβ hD
    (hE second.reverse hright) (hW second.reverse hrevB)
    (hstats second.reverse hright).2.1 (hstats second.reverse hright).1
  choose planL certL using fun ω (hg : G first ω) =>
    hplan first second (Or.inl ⟨rfl,rfl⟩) ω hg.1 (hG first hleft ω hg)
  choose planR certR using fun ω (hg : G second.reverse ω) =>
    hplan second.reverse first.reverse (Or.inr ⟨rfl,rfl⟩) ω hg.1 (hG second.reverse hright ω hg)
  let L (ω : PairPrefixMarkOutcome first A ν v) := if h : G first ω then pairMeanSkipLength T (planL ω h) second else 0
  let R (ω : PairPrefixMarkOutcome second.reverse A ν v) := if h : G second.reverse ω then
    pairMeanSkipLength T (planR ω h) first.reverse else 0
  have hL (ω : PairPrefixMarkOutcome first A ν v) (hg : G first ω) : F first ω ≤ L ω ∧ 0 ≤ L ω ∧ L ω ≤ B := by
    simpa only [F,L,hg,dite_true] using (certL ω hg).2.2
  have hR (ω : PairPrefixMarkOutcome second.reverse A ν v) (hg : G second.reverse ω) :
      F second.reverse ω ≤ R ω ∧ 0 ≤ R ω ∧ R ω ≤ B := by
    simpa only [F,R,hg,dite_true] using (certR ω hg).2.2
  have hjoin (x : PairPrefixMarkOutcome first A ν v) (y : PairPrefixMarkOutcome second.reverse A ν v)
      (hx : G first x) (hy : G second.reverse y) : L x+R y ≤
      (pairLcsLength (unitGapWord false first) (unitGapWord false second) : ℝ) := by
    simp only [L,R,hx,hy,dite_true]
    exact pairTwoEnded_good_skip_mean first second (planL x hx) (planR y hy) hfirst hsecond hAB
      (certL x hx).1 (certR y hy).1 hA hT hS' hu hΛ
      ((certL x hx).2.1.trans_le (hG first hleft x hx))
      ((certR y hy).2.1.trans_le (hG second.reverse hright y hy))
  have hf := pairTwoEnded_mark_averaging
    (Cl := Λ+4*(D-1/4)*(B : ℝ)+(4+β)) (Cr := Λ+4*(D-1/4)*(B : ℝ)+(4+β)) (p first) (F first) L (p second.reverse) (F second.reverse) R
    (hp₀ first) (hp₀ second.reverse) (hp₁ first) (hp₁ second.reverse) (G first) (G second.reverse)
    hb (Nat.cast_nonneg _) hF₁.1 hF₂.1
    (show u*(B : ℝ)*(1+3/4*(S-β)-V/4)-(Λ+4*(D-1/4)*(B : ℝ)+(4+β)) ≤ _ from by
      nlinarith only [hF₁.2])
    (by nlinarith only [hF₂.2]) hL hR hjoin (hbad first hleft) (hbad second.reverse hright)
  nlinarith only [hf]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
