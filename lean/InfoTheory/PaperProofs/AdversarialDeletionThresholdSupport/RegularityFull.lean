import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityDyadicSelection
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityLocal
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularitySize
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Log

/-! All-subinterval regularity for the manuscript's padded integer gap arrays. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The manuscript uses one label for every base width and rational threshold. -/
abbrev RegularityCoordinateIndex (l : ℕ) (Γ : Finset ℚ) := Fin (2*l) × ↥Γ

/-- Use the maximal progression level whose window fits the padded length. -/
def regularityCoordinate (T l : ℕ) (Γ : Finset ℚ) (hΓ : ∀ c ∈ Γ, 0<c)
    (j : RegularityCoordinateIndex l Γ) : RegularityLabelCoordinate where
  numerator := j.2.val.num.natAbs
  denominator := j.2.val.den
  base := j.1.val+1
  last := ((2^T)/(j.1.val+1)).log2
  numerator_pos := Int.natAbs_pos.mpr (Rat.num_pos.mpr (hΓ j.2.val j.2.property)).ne'
  denominator_pos := j.2.val.pos
  base_pos := by omega

theorem regularityCoordinate_last_le (T l : ℕ) (Γ : Finset ℚ) (hΓ : ∀ c ∈ Γ, 0<c)
    (j : RegularityCoordinateIndex l Γ) : (regularityCoordinate T l Γ hΓ j).last ≤ T := by
  change ((2^T)/(j.1.val+1)).log2 ≤ T
  have h := Nat.log_mono_right (b:=2) (Nat.div_le_self (2^T) (j.1.val+1))
  simpa only [← Nat.log2_eq_log_two,Nat.log2_two_pow] using h

private theorem regularityCoordinate_available {T l : ℕ} (Γ : Finset ℚ) (hΓ : ∀ c ∈ Γ,0<c)
    (c : ℚ) (hc : c∈Γ) {a k : ℕ} (ha : 0<a) (ha' : a≤2*l) (hw : pairingWidth a k≤2^T) :
    ∃ j, (regularityCoordinate T l Γ hΓ j).base=a ∧ k≤(regularityCoordinate T l Γ hΓ j).last ∧
      ((regularityCoordinate T l Γ hΓ j).numerator : ℝ)/(regularityCoordinate T l Γ hΓ j).denominator=(c : ℝ) := by
  let j : RegularityCoordinateIndex l Γ := ⟨⟨a-1,by omega⟩,⟨c,hc⟩⟩
  have hbase : j.1.val+1=a := by dsimp only [j]; omega
  refine ⟨j,hbase,?_,?_⟩
  · change k ≤ ((2^T)/(j.1.val+1)).log2
    rw [hbase]
    have hpow : 2^k ≤ (2^T)/a := (Nat.le_div_iff_mul_le ha).mpr (by simpa [pairingWidth,Nat.mul_comm] using hw)
    have ht := Nat.log_mono_right (b:=2) hpow
    simpa only [← Nat.log2_eq_log_two,Nat.log2_two_pow] using ht
  · change (c.num.natAbs : ℝ)/(c.den : ℝ) = (c : ℝ)
    rw [Rat.cast_def]
    have he := Int.natAbs_of_nonneg (Rat.num_pos.mpr (hΓ c hc)).le
    exact congrArg (fun v : ℤ => (v : ℝ)/(c.den : ℝ)) he

/-- The actual exceptional-block test in Proposition 3. -/
def regularityDyadicExceptionalBlock (g : ℤ → ℕ) {J : Type*} [Fintype J] [DecidableEq J]
    (cfg : J → RegularityLabelCoordinate) {L : ℕ} (hL : ∀ j, (cfg j).last ≤ L)
    (T d l : ℕ) (i : Fin (2^d)) : Prop :=
  (∃ j : Fin (2^l), 1/(l : ℝ) < tvDistance
    (regularityDyadicLabelLaw g cfg hL T (d+l) (regularityChildIndex i j))
    (regularityDyadicLabelLaw g cfg hL T d i)) ∨
  (regularityDyadicDensity g T d i ≤ 2 ∧ ∃ j : Fin (2^l),
    1/(l : ℝ) < |regularityDyadicDensity g T (d+l) (regularityChildIndex i j)-
      regularityDyadicDensity g T d i|)

set_option maxHeartbeats 1500000 in
/-- Proposition 3. At some admissible level of the actual padded dyadic
array, the total exceptional width is at most `P/l` and all nonexceptional
low-density blocks satisfy the two printed local inequalities. -/
theorem pair_allSubinterval_regularity (l : ℕ) (hl : 2≤l) (Γ : Finset ℚ)
    (hΓ : ∀ c ∈ Γ, 0<c) (hΓ' : Γ.card≤l) :
    ∃ T₀ : ℕ, ∀ T ≥ T₀, ∀ g : ℤ → ℕ, gapCount g 0 (2^T) ≤ 2^T →
      let cfg := regularityCoordinate T l Γ hΓ
      let hL := regularityCoordinate_last_le T l Γ hΓ
      ∃ s ∈ Finset.Icc 1 (regularityDepthBudget l (2^T)+1),
        let d := s*l
        let B : ℕ := 2^(T-d)
        let exceptional := regularityDyadicExceptionalBlock g cfg hL T d l
        (d+l≤T) ∧
        regularityParentMass exceptional*((2^T : ℕ) : ℝ) ≤ ((2^T : ℕ) : ℝ)/(l : ℝ) ∧
        ∀ i : Fin (2^d), ¬ exceptional i → regularityDyadicDensity g T d i ≤ 2 →
        let left := regularityBlockStart T d i
        let ρ := regularityDyadicDensity g T d i
        let a (j : ℕ) := (g (left+(j : ℤ)) : ℝ)
        (∀ start N : ℕ, start+N≤B → |windowZeroCount a start N-ρ*(N : ℝ)| ≤ 7*(B : ℝ)/l) ∧
        (∀ start N : ℕ, start+N≤B → ∀ c : ℚ, c∈Γ → ∀ h : ℕ, 0<h → h≤B →
          |slidingDeficit (fun i => a (start+i)) N (c : ℝ) h-(N : ℝ)/(B : ℝ)*slidingDeficit a B (c : ℝ) h| ≤
            (5*(c : ℝ)+8)*(B : ℝ)/l+3*(c : ℝ)*h) := by
  classical
  have hl' : 0 < l := by omega
  obtain ⟨T₀,hT₀⟩ := regularityDepthBudget_fits hl'
  refine ⟨T₀,?_⟩
  intro T hT g hg
  dsimp only
  let cfg := regularityCoordinate T l Γ hΓ
  let hL := regularityCoordinate_last_le T l Γ hΓ
  have hcard : Fintype.card (RegularityCoordinateIndex l Γ) ≤ 2*l^2 := by
    simp only [RegularityCoordinateIndex,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    nlinarith only [Nat.mul_le_mul_left (2*l) hΓ']
  obtain ⟨s,hs,hbad⟩ := exists_actual_regularity_depth g cfg hL hl' le_rfl hcard hg (hT₀ T hT)
  let d := s*l
  let B := 2^(T-d)
  let b := 2^(T-(d+l))
  let m := 2^l
  have hd : d+l≤T := by
    have hs' := (Finset.mem_Icc.mp hs).2
    have hm := Nat.mul_le_mul_right l (Nat.succ_le_succ hs')
    have hp : d+l ≤ (regularityDepthBudget l (2^T)+2)*l := by simpa only [d,Nat.succ_mul] using hm
    exact hp.trans (hT₀ T hT)
  have hwidth : B=m*b := regularityWidth_split hd
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨s,hs,hd,?_,?_⟩
  · change regularityDyadicExceptionalMass g cfg hL T d l*((2^T : ℕ) : ℝ) ≤ _
    calc
      _ ≤ (1/(l : ℝ))*((2^T : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hbad (by positivity)
      _ = _ := by ring
  intro i hgood hρ
  let left := regularityBlockStart T d i
  let ρ := regularityDyadicDensity g T d i
  have hρ' : (gapCount g left (m*b) : ℝ)/((m*b : ℕ) : ℝ) ≤ 2 := by
    rw [← hwidth]
    exact hρ
  have hD (j : Fin m) :
      |(gapCount g (left+((j.val*b : ℕ) : ℤ)) b : ℝ)/(b : ℝ)-
        (gapCount g left (m*b) : ℝ)/((m*b : ℕ) : ℝ)| ≤ 1/(l : ℝ) := by
    rw [← hwidth,← regularityBlockStart_child hd i j]
    exact le_of_not_gt fun hj => hgood (Or.inr ⟨hρ,j,hj⟩)
  have hb : 0 < b := by dsimp [b]; positivity
  have hTV (j : Fin m) :
      tvDistance (regularityIntervalLabelLaw g cfg hL hb (left+((j.val*b : ℕ) : ℤ)))
        (regularityIntervalLabelLaw g cfg hL (len:=m*b) (by dsimp [m,b]; positivity) left) ≤ 1/(l : ℝ) := by
    have hj : tvDistance (regularityDyadicLabelLaw g cfg hL T (d+l) (regularityChildIndex i j))
        (regularityDyadicLabelLaw g cfg hL T d i) ≤ 1/(l : ℝ) :=
      le_of_not_gt fun hj => hgood (Or.inl ⟨j,hj⟩)
    unfold regularityDyadicLabelLaw at hj
    rw [regularityBlockStart_child hd] at hj
    simpa only [← hwidth] using hj
  let C : Set ℝ := (fun c : ℚ => (c : ℝ)) '' (Γ : Set ℚ)
  have hC : ∀ c ∈ C, 0<c := by
    rintro _ ⟨c,hc,rfl⟩
    change 0 < (c : ℝ)
    exact_mod_cast hΓ c hc
  have hm : l≤m := by dsimp [m]; exact Nat.le_of_lt (Nat.lt_pow_self (n:=l) (by decide : 1<2))
  have hcfg : ∀ c ∈ C, ∀ a k, 0 < a → a≤2*l → pairingWidth a k≤m*b →
      ∃ j, (cfg j).base=a ∧ k≤(cfg j).last ∧ ((cfg j).numerator : ℝ)/(cfg j).denominator=c := by
    rintro _ ⟨c,hc,rfl⟩ a k ha ha' hw
    have hB' : B≤2^T := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    exact regularityCoordinate_available Γ hΓ c hc ha ha' (hw.trans (hwidth ▸ hB'))
  have h := regularityLocal_bounds g cfg hL hl hm hb left C hC hcfg hρ' hD hTV
  dsimp only at h
  rw [← hwidth] at h
  refine ⟨h.1,?_⟩
  intro start N hN c hc k hk hkB
  exact h.2 start N hN _ ⟨c,hc,rfl⟩ k hk hkB

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
