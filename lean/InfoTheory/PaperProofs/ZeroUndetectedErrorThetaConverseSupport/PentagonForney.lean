import InfoTheory.PaperProofs.PentagonFourierRigidity
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Equitable
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.Pentagon

/-! The two-letter uniform Forney functional of the pentagon Shannon code. -/

open scoped BigOperators
open InfoTheory.PaperProofs.PentagonFourierRigidity
open InfoTheory.Problems.ZeroUndetectedErrorCapacity

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

/-- The Shannon line, parametrized by its first coordinate. -/
def pentagonShannonWord : ZMod 5 ↪ (Fin 2 → ZMod 5) :=
  ⟨fun k => ![k, 2*k], fun _ _ h => congrFun h 0⟩

def pentagonShannonLine : Finset (Fin 2 → ZMod 5) :=
  Finset.univ.map pentagonShannonWord

private def pentagonStep (d : ZMod 5) : Bool :=
  decide (d = 0 ∨ d = 1 ∨ d = -1)

private theorem pentagonShannonCount (a b : ZMod 5) :
    ((Finset.univ : Finset (ZMod 5)).filter (fun k =>
      pentagonStep (k-a) && pentagonStep (2*k-b))).card =
        if b = 2*a then 1 else 2 := by
  revert a b
  decide

private theorem pentagonShannon_ambiguity (y : Fin 2 → ZMod 5) :
    NA pentagonShannonLine y = if y ∈ pentagonShannonLine then 1 else 2 := by
  classical
  have hmem : y ∈ pentagonShannonLine ↔ y 1 = 2 * y 0 := by
    unfold pentagonShannonLine
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      rfl
    · intro h
      refine ⟨y 0, ?_⟩
      funext i
      fin_cases i
      · rfl
      · exact h.symm
  have hCount : NA pentagonShannonLine y = if y 1 = 2 * y 0 then 1 else 2 := by
    rw [NA, pentagonShannonLine, Finset.filter_map, Finset.card_map]
    convert pentagonShannonCount (y 0) (y 1) using 2
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      compat_iff, Fin.forall_fin_two, pentagonStep, Bool.and_eq_true, decide_eq_true_eq]
    rfl
  by_cases hy : y ∈ pentagonShannonLine
  · rw [if_pos hy, hCount, if_pos (hmem.mp hy)]
  · rw [if_neg hy, hCount, if_neg (mt hmem.mpr hy)]

/-- The exact two-letter Forney evaluation used in Theorem 5 and in the pairing
proposition, with the fixed closed-neighborhood ambiguity count at the endpoints. -/
theorem pentagonShannon_forney (ε : ℝ) :
    forney ε pentagonShannonLine / 2 =
      Real.logb 2 5 / 2 - ε + ε ^ 2 / 2 := by
  classical
  have hcard : pentagonShannonLine.card = 5 := by simp [pentagonShannonLine]
  have hsep : ∀ x ∈ pentagonShannonLine, ∀ y ∈ pentagonShannonLine,
      Compat y x → y = x := by
    intro x hx y hy hc
    have hmem : pentagonShannonLine.filter (Compat y) = {y} := by
      have hcard' : (pentagonShannonLine.filter (Compat y)).card = 1 := by
        change NA pentagonShannonLine y = 1
        simp [pentagonShannon_ambiguity, hy]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard'
      have hy' : y ∈ pentagonShannonLine.filter (Compat y) :=
        Finset.mem_filter.mpr ⟨hy, Or.inl rfl⟩
      rw [hz, Finset.mem_singleton] at hy'
      simpa [hy'] using hz
    have hx' := Finset.mem_filter.mpr ⟨hx, hc⟩
    rw [hmem, Finset.mem_singleton] at hx'
    exact hx'.symm
  have hrow (x) (hx : x ∈ pentagonShannonLine) :
      (∑ y, Wn ε x y * Real.logb 2 (NA pentagonShannonLine y)) = 1 - (1 - ε)^2 := by
    calc
      _ = ∑ y, if y = x then 0 else Wn ε x y := by
        apply Finset.sum_congr rfl
        intro y _
        by_cases hW : Wn ε x y = 0
        · simp [hW]
        by_cases hy : y ∈ pentagonShannonLine
        · have hxy := hsep x hx y hy (compat_of_Wn_ne_zero hW)
          simp [hxy, hx, pentagonShannon_ambiguity]
        · have hxy : y ≠ x := fun h => hy (h.symm ▸ hx)
          simp [hxy, hy, pentagonShannon_ambiguity]
      _ = _ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.filter_ne',
          Finset.sum_erase_eq_sub (Finset.mem_univ x), Wn_sum, Wn_self]
  unfold forney
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  ring


/-- The same pentagon channel including the noise endpoints. -/
noncomputable def pentagonEndpointChannel (ε : ℝ) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    DMC (ZMod 5) (ZMod 5) :=
  ⟨fun x y => chan ε (y - x), fun x y => chan_nonneg h₀ h₁ (y - x), chan_sum ε⟩

/-- The operational lower bound in Theorem 5, conditional on the published
multiletter Forney bound. The actual compatible set may shrink at the endpoints. -/
theorem pentagonForney_capacity_lower (hForney : ForneyMultiletterLowerBound)
    {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    (1/2 : ℝ) * log2 5 - ε + ε ^ 2 / 2 ≤
      zeroUndetectedErrorCapacity (pentagonEndpointChannel ε h₀ h₁) := by
  classical
  let W := pentagonEndpointChannel ε h₀ h₁
  let A := pentagonShannonLine
  have hnA : A.Nonempty := ⟨pentagonShannonWord 0, by simp [A, pentagonShannonLine]⟩
  have hl (x y : Fin 2 → ZMod 5) : (W.power 2).trans x y = Wn ε x y := rfl
  have hcnt (y : Fin 2 → ZMod 5) : supportedCodeCount (W.power 2) A y ≤ NA A y := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, compat_of_Wn_ne_zero (ne_of_gt ((hl x y) ▸ hx.2))⟩
  have hsum : (∑ x ∈ A, ∑ y, (W.power 2).trans x y *
      log2 (supportedCodeCount (W.power 2) A y)) ≤
      ∑ x ∈ A, ∑ y, Wn ε x y * Real.logb 2 (NA A y) := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => ?_
    rw [hl]
    by_cases hy : Wn ε x y = 0
    · simp [hy]
    have hpos : 0 < (W.power 2).trans x y := by
      rw [hl]
      exact lt_of_le_of_ne (Wn_nonneg h₀ h₁ x y) (Ne.symm hy)
    have hcard : (0 : ℝ) < supportedCodeCount (W.power 2) A y :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hpos⟩⟩)
    apply mul_le_mul_of_nonneg_left _ (Wn_nonneg h₀ h₁ x y)
    change Real.logb 2 _ ≤ Real.logb 2 _
    exact Real.logb_le_logb_of_le (by norm_num) hcard (by exact_mod_cast hcnt y)
  have hineq : forney ε A ≤ uniformForney (W.power 2) A := by
    unfold forney uniformForney
    exact sub_le_sub_left (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg A.card)) _
  have h := (div_le_div_of_nonneg_right hineq (by norm_num : (0:ℝ) ≤ 2)).trans
    (hForney W 2 (by decide) A hnA)
  have he := pentagonShannon_forney ε
  change forney ε A / 2 = _ at he
  rw [he] at h
  change (1/2 : ℝ) * log2 5 - ε + ε ^ 2 / 2 ≤ zeroUndetectedErrorCapacity W
  have heq : (1/2 : ℝ) * log2 5 - ε + ε ^ 2 / 2 =
      log2 5 / 2 - ε + ε ^ 2 / 2 := by ring
  exact heq.trans_le h


/-- Agreement of the endpoint-inclusive definition with the existing graph-noise
channel in the open interval. -/
theorem pentagonEndpointChannel_eq {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    pentagonEndpointChannel ε hε.le hε₁.le = pentagonChannel ε hε hε₁ := by
  classical
  have he : (pentagonEndpointChannel ε hε.le hε₁.le).trans =
      (pentagonChannel ε hε hε₁).trans := by
    funext x y
    have hadj : ∀ x y : ZMod 5, (cycleGraph 5).Adj x y ↔ y - x = 1 ∨ y - x = -1 := by
      simp only [cycleGraph]
      decide
    simp only [pentagonEndpointChannel, pentagonChannel, graphNoise]
    by_cases hxy : x = y
    · simp [hxy, chan]
    · have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      norm_num [chan, hxy, hne, hadj]
  suffices ∀ (W V : DMC (ZMod 5) (ZMod 5)), W.trans = V.trans → W = V from this _ _ he
  intro W V h
  cases W with
  | mk w _ _ =>
    cases V with
    | mk v _ _ =>
      change w = v at h
      subst v
      rfl

/-- The entire two-sided bound in the low-noise window of Theorem 5. -/
theorem pentagonCapacity_window (hForney : ForneyMultiletterLowerBound)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 1 - 1 / Real.sqrt 5) :
    let W := pentagonChannel ε hε hε₁
    (1/2 : ℝ) * log2 5 - ε + ε ^ 2 / 2 ≤ zeroUndetectedErrorCapacity W ∧
    zeroUndetectedErrorCapacity W ≤ thetaCirc W ∧
    thetaCirc W = (1/2 : ℝ) * log2 5 - ε * log2 ((Real.sqrt 5 + 1) / 2) := by
  use (pentagonEndpointChannel_eq hε hε₁) ▸ pentagonForney_capacity_lower hForney hε.le hε₁.le
  exact ⟨zeroUndetectedErrorCapacity_le_thetaCirc _, pentagon_thetaCirc_linear hε hsmall⟩

/-- The stated strict capacity bracket at crossover probability one hundredth. -/
theorem pentagonCapacity_bracket (hForney : ForneyMultiletterLowerBound) :
    (1151014 / 1000000 : ℝ) < zeroUndetectedErrorCapacity noisyPentagon ∧
      zeroUndetectedErrorCapacity noisyPentagon < (1154022 / 1000000 : ℝ) := by
  have hl := pentagonForney_capacity_lower hForney (ε := 1/100) (by norm_num) (by norm_num)
  rw [pentagonEndpointChannel_eq (by norm_num) (by norm_num)] at hl
  exact ⟨pentagon_expression_lower.trans_le hl,
    (zeroUndetectedErrorCapacity_le_thetaCirc _).trans_lt noisyPentagon_thetaCirc_lt⟩

/-- The two-sided finite-noise slope bounds in Theorem 5. -/
theorem pentagonCapacity_slope_bounds (hForney : ForneyMultiletterLowerBound)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ 1 - 1 / Real.sqrt 5) :
    let d := ((1/2 : ℝ) * log2 5 -
      zeroUndetectedErrorCapacity (pentagonChannel ε hε hε₁)) / ε
    (694241 / 1000000 : ℝ) < log2 ((Real.sqrt 5 + 1) / 2) ∧
    log2 ((Real.sqrt 5 + 1) / 2) ≤ d ∧ d ≤ 1 - ε / 2 := by
  obtain ⟨hl, hm, he⟩ := pentagonCapacity_window hForney hε hε₁ hsmall
  rw [he] at hm
  refine ⟨pentagon_log_golden_gt, (le_div_iff₀ hε).mpr ?_, (div_le_iff₀ hε).mpr ?_⟩
  · linarith [mul_comm ε (log2 ((Real.sqrt 5 + 1) / 2))]
  · nlinarith

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
