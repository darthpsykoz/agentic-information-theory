import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTraversalMean

/-! Deterministic crossing budgets and finite averaging for the two traversals. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The good-mark event guarantees the two occupied unit ranges fit inside
the block. The combined factor `2 + S` handles the leader floor directly. -/
theorem pairTraversal_noCross_budget {B A T E : ℕ} {u S τ Λ : ℝ}
    (hA : (A : ℝ) ≤ u*(B : ℝ)) (hT : (T : ℝ) ≤ τ*(B : ℝ))
    (hS : 0 ≤ 2+S) (hu : (2+S)*u=1-2*τ)
    (hgood : (E : ℝ) ≤ (A : ℝ)*S+Λ+τ*(B : ℝ)/4)
    (hΛ : Λ ≤ 3*τ*(B : ℝ)/4) : T+A+A+E ≤ B := by
  have ha := mul_le_mul_of_nonneg_left hA hS
  rw [← mul_assoc,hu] at ha
  have h : (T : ℝ)+A+A+E ≤ B := by nlinarith only [ha,hT,hgood,hΛ]
  exact_mod_cast h

/-- The threshold of every marked reservation lies beyond the chosen
width; its local zero mass supplies the uniform upper-width estimate. -/
theorem pairTraversal_markedWidth_bounds {gaps : List ℕ} {v B l a : ℕ}
    (step : PairTraversalStep) (hstep : 0 < step.excess)
    (hpiece : step.leaderGaps = (gaps.drop a).take v) (hfull : a+v ≤ gaps.length)
    (hz : windowZeroCount (fun j => (gaps.getD j 0 : ℝ)) a v ≤ 2*(v : ℝ)+7*(B : ℝ)/l)
    (hscale : (v : ℝ) < 110*(B : ℝ)/l) :
    v < step.reservedWidth ∧ (step.reservedWidth : ℝ) ≤ 337*(B : ℝ)/l := by
  cases step with
  | single z => simp [PairTraversalStep.excess] at hstep
  | marked cell hcell =>
    change cell = (gaps.drop a).take v at hpiece
    change v<cell.sum ∧ (cell.sum : ℝ) ≤ _
    have hlen : cell.length=v := by rw [hpiece,List.length_take,List.length_drop,min_eq_left (by omega)]
    have hsum : (cell.sum : ℝ) = windowZeroCount (fun j => (gaps.getD j 0 : ℝ)) a v := by
      rw [hpiece,windowZeroCount_list]
    refine ⟨by rwa [← hlen],?_⟩
    rw [hsum]
    have hnn : 0 ≤ (B : ℝ)/l := by positivity
    ring_nf at hz hscale hnn ⊢
    linarith only [hz,hscale,hnn]

/-- An expectation restricted to the good event is within a bound on the
summand times the probability of the bad event. -/
theorem pairGood_expectation_lower {A : Type*} [Fintype A]
    (p f : A → ℝ) (hp : ∀ x, 0 ≤ p x)
    (good : A → Prop) [DecidablePred good] {M : ℝ} (hM : ∀ x, f x ≤ M) :
    (∑ x, p x*f x)-M*(∑ x, if good x then 0 else p x) ≤
      ∑ x, if good x then p x*f x else 0 := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : good x
  · simp [h]
  · simp only [h,ite_false]
    exact sub_nonpos.mpr (by simpa only [mul_comm M] using mul_le_mul_of_nonneg_left (hM x) (hp x))

/-- Combining independent left and right traversals loses at most one block
width times the failure probability of the other traversal on each side. -/
theorem pairTwoEnded_averaging {A C : Type*} [Fintype A] [Fintype C]
    (p L : A → ℝ) (q R : C → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ y, q y = 1)
    (G₁ : A → Prop) (G₂ : C → Prop) [DecidablePred G₁] [DecidablePred G₂]
    {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hL : ∀ x, G₁ x → 0 ≤ L x ∧ L x ≤ B)
    (hR : ∀ y, G₂ y → 0 ≤ R y ∧ R y ≤ B)
    (hjoin : ∀ x y, G₁ x → G₂ y → L x+R y ≤ M) :
    (∑ x, if G₁ x then p x*L x else 0) + (∑ y, if G₂ y then q y*R y else 0) -
      B*((∑ x, if G₁ x then 0 else p x)+(∑ y, if G₂ y then 0 else q y)) ≤ M := by
  let ℓ (x : A) := if G₁ x then L x else 0
  let r (y : C) := if G₂ y then R y else 0
  let b₁ (x : A) := if G₁ x then (0 : ℝ) else 1
  let b₂ (y : C) := if G₂ y then (0 : ℝ) else 1
  have hpCell (x : A) (y : C) :
      (ℓ x-B*b₁ x)+(r y-B*b₂ y) ≤ M := by
    by_cases h₁ : G₁ x
    · by_cases h₂ : G₂ y
      · simpa [ℓ,r,b₁,b₂,h₁,h₂] using hjoin x y h₁ h₂
      · simp [ℓ,r,b₁,b₂,h₁,h₂]
        linarith only [(hL x h₁).2,hM]
    · by_cases h₂ : G₂ y
      · simp [ℓ,r,b₁,b₂,h₁,h₂]
        linarith only [(hR y h₂).2,hM]
      · simp [ℓ,r,b₁,b₂,h₁,h₂]
        linarith only [hB,hM]
  let L' (x : A) := ℓ x-B*b₁ x
  let R' (y : C) := r y-B*b₂ y
  have hpCell' (x : A) (y : C) : L' x + R' y ≤ M := hpCell x y
  have hy (x : A) : L' x + (∑ y, q y*R' y) ≤ M := by
    have H := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hpCell' x y) (hq y)
    simpa only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hq₁,one_mul] using H
  have hx : (∑ x, p x*L' x) + (∑ y, q y*R' y) ≤ M := by
    have H := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hy x) (hp x)
    simpa only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp₁,one_mul] using H
  have hpull : (∑ i, p i*(B*b₁ i)) = B*(∑ i, p i*b₁ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have qpull : (∑ i, q i*(B*b₂ i)) = B*(∑ i, q i*b₂ i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [L',R',mul_sub,Finset.sum_sub_distrib] at hx
  rw [hpull,qpull] at hx
  simp only [ℓ,r,b₁,b₂,mul_ite,mul_zero,mul_one] at hx
  linarith only [hx]

/-- The coefficient and error in the last averaging step of Lemma 11. -/
theorem pairTraversal_mean_algebra {A B u V S β Λ D Mwidth Mexcess : ℝ}
    (hA : A ≤ u*B) (hA' : u*B ≤ A+1)
    (hBV : 0 ≤ V ∧ V ≤ 1) (hBS : -4 ≤ S ∧ S ≤ 4) (hβ : 0 ≤ β)
    (hD : 1/4 ≤ D)
    (hW₁ : Mwidth ≤ A*V+Λ) (hE₁ : A*(S-β)-Λ ≤ Mexcess)
    (hW₂ : Mwidth ≤ B) (hE₂ : Mexcess ≤ 3*B) :
    u*B*(1+3/4*(S-β)-V/4) - Λ - 4*(D-1/4)*B - (4+β) ≤
      A+(1-D)*Mexcess-D*Mwidth := by
  let r := 1+3/4*(S-β)-V/4
  have hr : r ≤ 4+β := by dsimp only [r]; linarith only [hBS.2,hBV.1,hβ]
  have hc := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hA)
  have hd := mul_le_mul_of_nonneg_right (show u*B-A ≤ 1 by linarith only [hA'])
    (show 0 ≤ 4+β by linarith only [hβ])
  have he := mul_le_mul_of_nonneg_left (show Mexcess+Mwidth ≤ 4*B by linarith only [hE₂,hW₂])
    (sub_nonneg.mpr hD)
  have hf : A*r - Λ ≤ A+3/4*Mexcess-1/4*Mwidth := by
    dsimp only [r]
    linarith only [hW₁,hE₁]
  change u*B*r - Λ - 4*(D-1/4)*B - (4+β) ≤ _
  simp only [one_mul] at hd
  nlinarith only [hc,hd,he,hf]

/-- Converting the two exact bad-event bounds into the printed finite
coefficient of the two-ended error and an explicit remaining term. -/
theorem pairTwoEnded_tail_constants {B ν τ l Ω C M : ℝ}
    (hB : 0 ≤ B) (hl : 1 ≤ l)
    (hτ : 0 < τ) (hν : 0 ≤ ν)
    (hM : Ω*B-12*B*(32/(ν*τ^2)+2592*ν/(τ^2*l^2))-C*B/l ≤ M) :
    (Ω-384/(ν*τ^2)-(C+31104*ν/τ^2)/l)*B ≤ M := by
  have hl' : 0 < l := by linarith only [hl]
  have hd : 1/l^2 ≤ 1/l := by
    apply one_div_le_one_div_of_le hl'
    nlinarith only [mul_nonneg hl'.le (sub_nonneg.mpr hl)]
  have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ 31104*ν/τ^2*B by positivity)
  have he : 12*B*(32/(ν*τ^2)+2592*ν/(τ^2*l^2)) =
      384/(ν*τ^2)*B + (31104*ν/τ^2*B)*(1/l^2) := by ring
  rw [he] at hM
  calc
    _ = Ω*B - (384/(ν*τ^2)*B + (31104*ν/τ^2*B)*(1/l)) - C*B/l := by ring
    _ ≤ _ := by linarith only [hM,hm]

/-- The exact uniform expectation of a traversal over the skips from 0 to T. -/
noncomputable def pairMeanSkipLength (T : ℕ) (steps : List PairTraversalStep) (gaps : List ℕ) : ℝ :=
  (∑ s ∈ Finset.range (T+1), ((pairTraversal steps (gaps.drop s)).length : ℝ))/((T : ℝ)+1)

/-- For a realized pair of plans, valid budgets give the two-skip lower bound
on the length of an actual common subsequence of the two block words. -/
theorem pairTwoEnded_skip_mean_bound (first second : List ℕ)
    (leftSteps rightSteps : List PairTraversalStep) (T A : ℕ)
    (hl : leftSteps.flatMap PairTraversalStep.leaderGaps = first.take A)
    (hr : rightSteps.flatMap PairTraversalStep.leaderGaps = second.reverse.take A)
    (hfirst : A + (T + pairReservedWidth rightSteps) ≤ first.length)
    (hsecond : (T + pairReservedWidth leftSteps) + A ≤ second.length) :
    pairMeanSkipLength T leftSteps second + pairMeanSkipLength T rightSteps first.reverse ≤
      (pairLcsLength (unitGapWord false first) (unitGapWord false second) : ℝ) := by
  let L (s : ℕ) := ((pairTraversal leftSteps (second.drop s)).length : ℝ)
  let R (s : ℕ) := ((pairTraversal rightSteps (first.reverse.drop s)).length : ℝ)
  let M := (pairLcsLength (unitGapWord false first) (unitGapWord false second) : ℝ)
  let d := (T : ℝ)+1
  have hd : 0 < d := by dsimp only [d]; positivity
  have hxy {x y : ℕ} (hx : x ∈ Finset.range (T+1)) (hy : y ∈ Finset.range (T+1)) : L x+R y ≤ M := by
    have hx' : x ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
    have hy' : y ≤ T := Nat.le_of_lt_succ (Finset.mem_range.mp hy)
    have h := pairTwoEnded_commonSubsequence first second leftSteps rightSteps x y A A hl hr
      (by omega) (by omega)
    have hlen := le_pairLcsLength h.1 h.2.1
    simp only [List.length_append,List.length_reverse] at hlen
    dsimp only [L,R,M]
    exact_mod_cast hlen
  have hy (x : ℕ) (hx : x ∈ Finset.range (T+1)) : L x+(∑ y ∈ Finset.range (T+1), R y)/d ≤ M := by
    have h := Finset.sum_le_sum fun y hy => hxy hx hy
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,
      Nat.cast_one] at h
    apply le_of_mul_le_mul_right _ hd
    rw [add_mul,div_mul_cancel₀ _ hd.ne']
    dsimp only [d]
    linarith only [h]
  have hx := Finset.sum_le_sum hy
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at hx
  change (∑ x ∈ Finset.range (T+1), L x)/d + (∑ y ∈ Finset.range (T+1), R y)/d ≤ M
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul,div_mul_cancel₀ _ hd.ne',div_mul_cancel₀ _ hd.ne']
  dsimp only [d] at hx ⊢
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd.ne'] at hx
  linarith only [hx]

/-- On both good events the noncrossing budgets give a common subsequence
whose length dominates the sum of the two conditional skip means. -/
theorem pairTwoEnded_good_skip_mean (first second : List ℕ)
    (leftSteps rightSteps : List PairTraversalStep) {B T A : ℕ} {u S τ Λ : ℝ}
    (hfirst : first.length = B) (hsecond : second.length = B) (hAB : A ≤ B)
    (hl : leftSteps.flatMap PairTraversalStep.leaderGaps = first.take A)
    (hr : rightSteps.flatMap PairTraversalStep.leaderGaps = second.reverse.take A)
    (hA : (A : ℝ) ≤ u*(B : ℝ)) (hT : (T : ℝ) ≤ τ*(B : ℝ))
    (hS : 0 ≤ 2+S) (hu : (2+S)*u=1-2*τ) (hΛ : Λ ≤ 3*τ*(B : ℝ)/4)
    (hG₁ : ((leftSteps.map PairTraversalStep.excess).sum : ℝ) ≤ (A : ℝ)*S+Λ+τ*(B : ℝ)/4)
    (hG₂ : ((rightSteps.map PairTraversalStep.excess).sum : ℝ) ≤ (A : ℝ)*S+Λ+τ*(B : ℝ)/4) :
    pairMeanSkipLength T leftSteps second + pairMeanSkipLength T rightSteps first.reverse ≤
      (pairLcsLength (unitGapWord false first) (unitGapWord false second) : ℝ) := by
  have h₁ := pairTraversal_noCross_budget hA hT hS hu hG₁ hΛ
  have h₂ := pairTraversal_noCross_budget hA hT hS hu hG₂ hΛ
  apply pairTwoEnded_skip_mean_bound first second leftSteps rightSteps T A hl hr
  · rw [pairReservedWidth_eq,hr,List.length_take,List.length_reverse,hsecond,min_eq_left hAB,hfirst]
    omega
  · rw [pairReservedWidth_eq,hl,List.length_take,hfirst,min_eq_left hAB,hsecond]
    omega

/-- Averaging on each good event and joining optimizes only against actual
positive-probability outcomes. It incurs the printed loss of six block
widths for each side's failure probability. -/
theorem pairTwoEnded_mark_averaging {A C : Type*} [Fintype A] [Fintype C]
    (p F L : A → ℝ) (q H R : C → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ y, q y = 1)
    (G₁ : A → Prop) (G₂ : C → Prop) [DecidablePred G₁] [DecidablePred G₂]
    {B M tail Cl Cr len : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hF : ∀ x, F x ≤ 5*B) (hH : ∀ y, H y ≤ 5*B)
    (hFμ : len-Cl ≤ ∑ x, p x*F x) (hHμ : len-Cr ≤ ∑ y, q y*H y)
    (hL : ∀ x, G₁ x → F x ≤ L x ∧ 0 ≤ L x ∧ L x ≤ B)
    (hR : ∀ y, G₂ y → H y ≤ R y ∧ 0 ≤ R y ∧ R y ≤ B)
    (hjoin : ∀ x y, G₁ x → G₂ y → L x+R y ≤ M)
    (hbad₁ : (∑ x, if G₁ x then 0 else p x) ≤ tail)
    (hbad₂ : (∑ y, if G₂ y then 0 else q y) ≤ tail) :
    2*len-Cl-Cr-12*B*tail ≤ M := by
  have hFL : (∑ x, if G₁ x then p x*F x else 0) ≤ ∑ x, if G₁ x then p x*L x else 0 := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : G₁ x
    · simpa only [hx,ite_true] using mul_le_mul_of_nonneg_left (hL x hx).1 (hp x)
    · simp only [hx,ite_false,le_rfl]
  have hHR : (∑ y, if G₂ y then q y*H y else 0) ≤ ∑ y, if G₂ y then q y*R y else 0 := by
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : G₂ y
    · simpa only [hy,ite_true] using mul_le_mul_of_nonneg_left (hR y hy).1 (hq y)
    · simp only [hy,ite_false,le_rfl]
  have h₁ := (pairGood_expectation_lower p F hp G₁ hF).trans hFL
  have h₂ := (pairGood_expectation_lower q H hq G₂ hH).trans hHR
  have h₃ := pairTwoEnded_averaging p L q R hp hq hp₁ hq₁ G₁ G₂ hB hM
    (fun x hx => (hL x hx).2) (fun y hy => (hR y hy).2) hjoin
  have htail := mul_le_mul_of_nonneg_left (add_le_add hbad₁ hbad₂) (show 0 ≤ 6*B by positivity)
  nlinarith only [h₁,h₂,h₃,htail,hFμ,hHμ]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
