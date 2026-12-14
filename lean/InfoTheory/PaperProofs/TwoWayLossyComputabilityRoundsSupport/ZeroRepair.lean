import InfoTheory.Core.Entropy
import Mathlib.Tactic

/-! The three deterministic repair messages and their exact distortion guarantees. -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

open Finset

variable {X Y : Type*}

def repairFirst (row : X → Bool) (x : X) : Option X :=
  if row x then some x else none

/-- The left tag denotes a reply to a revealed row, the right tag denotes a revealed column. -/
def repairSecond (col : Y → Bool) (y : Y) (first : Option X) : Option (Y ⊕ Y) :=
  match first with
  | some _ => some (.inl y)
  | none => if col y then some (.inr y) else none

def repairThird (x : X) (second : Option (Y ⊕ Y)) : Option X :=
  match second with
  | some (.inr _) => some x
  | _ => none

def repairDecodeX (old : Y → X) (y : Y) (first third : Option X) : X :=
  (first.or third).getD (old y)

def repairDecodeY (old : X → Y) (x : X) (second : Option (Y ⊕ Y)) : Y :=
  (second.map (Sum.elim id id)).getD (old x)

def repairOutputs (row : X → Bool) (col : Y → Bool) (oldX : Y → X) (oldY : X → Y)
    (x : X) (y : Y) : X × Y :=
  let first := repairFirst row x
  let second := repairSecond col y first
  let third := repairThird x second
  (repairDecodeX oldX y first third, repairDecodeY oldY x second)

theorem repairOutputs_eq (row : X → Bool) (col : Y → Bool) (oldX : Y → X) (oldY : X → Y)
    (x : X) (y : Y) :
    repairOutputs row col oldX oldY x y =
      if row x || col y then (x,y) else (oldX y, oldY x) := by
  cases hr : row x <;> cases hc : col y <;>
    simp [repairOutputs, repairFirst, repairSecond, repairThird, repairDecodeX, repairDecodeY, hr, hc]

noncomputable def deletedRow (a : X → ℝ) (b : Y → ℝ) (bad : X → Y → Prop) (x : X) : Bool := by
  classical
  exact decide (∃ y, bad x y ∧ a x ≤ b y)

noncomputable def deletedColumn (a : X → ℝ) (b : Y → ℝ) (bad : X → Y → Prop) (y : Y) : Bool := by
  classical
  exact decide (∃ x, bad x y ∧ b y < a x)

theorem deletedRow_or_deletedColumn (a : X → ℝ) (b : Y → ℝ) (bad : X → Y → Prop)
    {x : X} {y : Y} (hb : bad x y) :
    deletedRow a b bad x = true ∨ deletedColumn a b bad y = true := by
  classical
  rcases le_or_gt (a x) (b y) with h | h
  · exact Or.inl (by simpa [deletedRow] using (show ∃ y, bad x y ∧ a x ≤ b y from ⟨y,hb,h⟩))
  · exact Or.inr (by simpa [deletedColumn] using (show ∃ x, bad x y ∧ b y < a x from ⟨x,hb,h⟩))

/-- Sum of the original distortions in the selected hard-zero coordinates. -/
def hardDistortion (hardX hardY : Bool) (d₁ d₂ : ℝ) : ℝ :=
  (if hardX then d₁ else 0) + (if hardY then d₂ else 0)

/-- Three appended messages remove every positive-support hard-distortion pair
and never increase either distortion at any input. -/
theorem threeRoundRepair_pointwise (a : X → ℝ) (b : Y → ℝ) (mass : X → Y → ℝ)
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hn₁ : ∀ x z, 0 ≤ d₁ x z) (hn₂ : ∀ y z, 0 ≤ d₂ y z)
    (hd₁ : ∀ x, d₁ x x = 0) (hd₂ : ∀ y, d₂ y y = 0)
    (oldX : Y → X) (oldY : X → Y) (hardX hardY : Bool) (x : X) (y : Y) :
    let bad (x : X) (y : Y) := 0 < mass x y ∧
      0 < hardDistortion hardX hardY (d₁ x (oldX y)) (d₂ y (oldY x))
    let out := repairOutputs (deletedRow a b bad) (deletedColumn a b bad) oldX oldY x y
    d₁ x out.1 ≤ d₁ x (oldX y) ∧ d₂ y out.2 ≤ d₂ y (oldY x) ∧
    (0 < mass x y → (hardX = true → d₁ x out.1 = 0) ∧ (hardY = true → d₂ y out.2 = 0)) := by
  dsimp only
  rw [repairOutputs_eq]
  split_ifs with h
  · simpa [hd₁, hd₂] using ⟨hn₁ x (oldX y), hn₂ y (oldY x)⟩
  · refine ⟨le_rfl, le_rfl, fun hm => ?_⟩
    have hn : ¬ 0 < hardDistortion hardX hardY (d₁ x (oldX y)) (d₂ y (oldY x)) := by
      intro hpos
      have hflag := deletedRow_or_deletedColumn a b
        (fun x y => 0 < mass x y ∧
          0 < hardDistortion hardX hardY (d₁ x (oldX y)) (d₂ y (oldY x))) (x := x) (y := y) ⟨hm,hpos⟩
      rcases hflag with hrow | hcol
      · exact h (by simp [hrow])
      · exact h (by simp [hcol])
    have ht := le_of_not_gt hn
    constructor
    · intro hx
      have hrest : 0 ≤ if hardY then d₂ y (oldY x) else 0 := by split <;> simp [hn₂]
      simp only [hardDistortion, hx, ite_true] at ht
      linarith [hn₁ x (oldX y)]
    · intro hy
      have hrest : 0 ≤ if hardX then d₁ x (oldX y) else 0 := by split <;> simp [hn₁]
      simp only [hardDistortion, hy, ite_true] at ht
      linarith [hn₂ y (oldY x)]

/-- The three-message repair at every leaf zeroes the selected expected distortions
and preserves both original expected-distortion upper bounds. -/
theorem threeRoundRepair_distortions {T : Type*} [Fintype X] [Fintype Y] [Fintype T]
    (joint : InfoTheory.ProbDist (X × Y × T)) (a : T → X → ℝ) (b : T → Y → ℝ)
    (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ)
    (hn₁ : ∀ x z, 0 ≤ d₁ x z) (hn₂ : ∀ y z, 0 ≤ d₂ y z)
    (hd₁ : ∀ x, d₁ x x = 0) (hd₂ : ∀ y, d₂ y y = 0)
    (oldX : T → Y → X) (oldY : T → X → Y) (hardX hardY : Bool) :
    let bad (t : T) (x : X) (y : Y) := 0 < joint.pmf (x,y,t) ∧
      0 < hardDistortion hardX hardY (d₁ x (oldX t y)) (d₂ y (oldY t x))
    let out (x : X) (y : Y) (t : T) :=
      repairOutputs (deletedRow (a t) (b t) (bad t)) (deletedColumn (a t) (b t) (bad t))
        (oldX t) (oldY t) x y
    let δ₁ := ∑ z : X × Y × T, joint.pmf z * d₁ z.1 (out z.1 z.2.1 z.2.2).1
    let δ₂ := ∑ z : X × Y × T, joint.pmf z * d₂ z.2.1 (out z.1 z.2.1 z.2.2).2
    δ₁ ≤ (∑ z : X × Y × T, joint.pmf z * d₁ z.1 (oldX z.2.2 z.2.1)) ∧
      δ₂ ≤ (∑ z : X × Y × T, joint.pmf z * d₂ z.2.1 (oldY z.2.2 z.1)) ∧
      (hardX = true → δ₁ = 0) ∧ (hardY = true → δ₂ = 0) := by
  have hlocal (z : X × Y × T) :=
    threeRoundRepair_pointwise (a z.2.2) (b z.2.2) (fun x y => joint.pmf (x,y,z.2.2))
      d₁ d₂ hn₁ hn₂ hd₁ hd₂ (oldX z.2.2) (oldY z.2.2) hardX hardY z.1 z.2.1
  dsimp only
  refine ⟨sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hlocal z).1 (joint.nonneg z)),
    sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left (hlocal z).2.1 (joint.nonneg z)), ?_, ?_⟩
  · intro hX
    apply sum_eq_zero
    intro z _
    rcases lt_or_eq_of_le (joint.nonneg z) with hp | hz
    · rw [((hlocal z).2.2 hp).1 hX, mul_zero]
    · rw [← hz, zero_mul]
  · intro hY
    apply sum_eq_zero
    intro z _
    rcases lt_or_eq_of_le (joint.nonneg z) with hp | hz
    · rw [((hlocal z).2.2 hp).2 hY, mul_zero]
    · rw [← hz, zero_mul]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
