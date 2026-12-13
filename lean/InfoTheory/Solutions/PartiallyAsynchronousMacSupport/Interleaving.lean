import InfoTheory.Problems.PartiallyAsynchronousMac

/-! Row-major interleaving in the finite observation window, including a padded long block. -/

namespace InfoTheory.Solutions.PartiallyAsynchronousMac

open InfoTheory.Problems.PartiallyAsynchronousMac (shiftedSym)

private theorem rowIndex_lt {m B : ℕ} (j : Fin m) (c : Fin B) :
    j.val * B + c.val < m * B := by
  have h := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
  rw [Nat.succ_mul] at h
  have := c.isLt
  omega

/-- Serialize a matrix of short words row by row, appending (r) padding symbols. -/
def interleaveWord {X : Type*} {m B r : ℕ} (pad : X) (words : Fin B → Fin m → X)
    (i : Fin (m * B + r)) : X :=
  if hi : i.val < m * B then
    words (finProdFinEquiv.symm ⟨i.val, hi⟩).2 (finProdFinEquiv.symm ⟨i.val, hi⟩).1
  else pad

theorem interleaveWord_at {X : Type*} {m B r : ℕ} (pad : X) (words : Fin B → Fin m → X)
    (j : Fin m) (c : Fin B) (i : Fin (m * B + r)) (hi : i.val = j.val * B + c.val) :
    interleaveWord pad words i = words c j := by
  have hdata : i.val < m * B := by rw [hi]; exact rowIndex_lt j c
  have hindex : (⟨i.val, hdata⟩ : Fin (m * B)) = finProdFinEquiv (j, c) := by
    apply Fin.ext
    simpa [finProdFinEquiv, Nat.add_comm, Nat.mul_comm] using hi
  rw [interleaveWord, dite_eq_left hdata, hindex, Equiv.symm_apply_apply]

/-- Short delay for output column (c) when the sender's long delay is (D). -/
def columnDelay {B : ℕ} (D : ℕ) (c : Fin B) : ℕ :=
  (D + (B - 1 - c.val)) / B

/-- Sender column appearing in the current word at output column (c). -/
def currentColumn {B : ℕ} (D : ℕ) (c : Fin B) : Fin B :=
  ⟨B - 1 - (D + (B - 1 - c.val)) % B, by have := c.isLt; omega⟩

theorem columnDelay_balance {B : ℕ} (D : ℕ) (c : Fin B) :
    D + (currentColumn D c).val = columnDelay D c * B + c.val := by
  have hB : 0 < B := Nat.zero_lt_of_lt c.isLt
  have hmod := Nat.mod_lt (D + (B - 1 - c.val)) hB
  have hdiv := Nat.mod_add_div (D + (B - 1 - c.val)) B
  rw [Nat.mul_comm B] at hdiv
  have := c.isLt
  unfold currentColumn columnDelay
  dsimp only
  omega

/-- Trimming columns with (D > dB+c) keeps the short delay within (d). -/
theorem columnDelay_le_iff {B D d : ℕ} (c : Fin B) :
    columnDelay D c ≤ d ↔ D ≤ d * B + c.val := by
  have h := columnDelay_balance D c
  have hh := (currentColumn D c).isLt
  constructor
  · intro hd
    have hmul := Nat.mul_le_mul_right B hd
    omega
  · intro hd
    by_contra! he
    have hmul := Nat.mul_le_mul_right B (Nat.succ_le_of_lt he)
    rw [Nat.succ_mul] at hmul
    omega

/-- Distinct output columns use distinct current columns of a sender. -/
theorem currentColumn_injective {B : ℕ} (D : ℕ) :
    Function.Injective (currentColumn (B := B) D) := by
  intro c₁ c₂ h
  have h₁ := columnDelay_balance D c₁
  rw [h, columnDelay_balance] at h₁
  have hmod := congrArg (fun k : ℕ => k % B) h₁
  apply Fin.ext
  simpa only [Nat.mul_comm _ B, Nat.mul_add_mod, Nat.mod_eq_of_lt c₁.isLt,
    Nat.mod_eq_of_lt c₂.isLt] using hmod.symm

private theorem row_lt_iff {B h j k : ℕ} (hh : h < B) :
    j * B + h < k * B ↔ j < k := by
  constructor
  · intro hlt
    by_contra! hle
    have := Nat.mul_le_mul_right B hle
    omega
  · intro hlt
    have hmul := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at hmul
    omega

/-- Changing from a long window to one retained column gives exactly the short-window
symbol. The previous and next blocks use sender columns shifted by `+r` and `-r`,
respectively, because consecutive long blocks are separated by `mB+r` symbols.
The short experiment labels the three words by `0, 1, 2`, so the identity also
holds when some of the original long message indices coincide. -/
theorem shiftedSym_interleave {X : Type*} {m d B r D_max D M : ℕ}
    (hd : d < m) (hD_max : D_max < m * B + r) (hD : D ≤ D_max)
    (hwindow : d * B ≤ D_max) (pad : X) (words : Fin M → Fin B → Fin m → X)
    (prev curr next : Fin M) (c : Fin B) (htrim : D ≤ d * B + c.val)
    (hleft : r ≤ (currentColumn D c).val) (hright : (currentColumn D c).val + r < B)
    (j : Fin (m + d)) :
    shiftedSym hD_max (fun msg => interleaveWord pad (words msg)) prev curr next D hD
        ⟨j.val * B + c.val, by
          have hj := rowIndex_lt j c
          rw [Nat.add_mul] at hj
          omega⟩ =
      shiftedSym (M := 3) hd
        (fun label =>
          if label = 0 then words prev ⟨(currentColumn D c).val + r, hright⟩
          else if label = 1 then words curr (currentColumn D c)
          else words next ⟨(currentColumn D c).val - r, by
            have := (currentColumn D c).isLt
            omega⟩)
        0 1 2 (columnDelay D c) ((columnDelay_le_iff c).2 htrim) j := by
  let h := currentColumn D c
  let e := columnDelay D c
  have he : e ≤ d := (columnDelay_le_iff c).2 htrim
  have hbalance : D + h.val = e * B + c.val := columnDelay_balance D c
  have hstart : j.val * B + c.val < D ↔ j.val < e := by
    rw [← row_lt_iff h.isLt (j := j.val)]
    omega
  have hend : j.val * B + c.val < D + (m * B + r) ↔ j.val < e + m := by
    have hmul : (e + m) * B = e * B + m * B := Nat.add_mul ..
    -- Padding may delay the next-block boundary within a row.
    constructor
    · intro ht
      by_contra! hj
      have hmul' := Nat.mul_le_mul_right B hj
      omega
    · intro hj
      have ht := (row_lt_iff h.isLt).2 hj
      omega
  unfold shiftedSym
  dsimp only
  change
    (if _ : j.val * B + c.val < D then _ else
      if _ : j.val * B + c.val < D + (m * B + r) then _ else _) =
    (if _ : j.val < e then _ else if _ : j.val < e + m then _ else _)
  by_cases hp : j.val < e
  · rw [dite_eq_left (hstart.2 hp), dite_eq_left hp]
    simp only [↓reduceIte]
    apply interleaveWord_at
    change m * B + r - D + (j.val * B + c.val) =
      (m - e + j.val) * B + (h.val + r)
    rw [Nat.add_mul, Nat.sub_mul]
    have hmul := Nat.mul_le_mul_right B (show e ≤ m by omega)
    omega
  · rw [dite_eq_right (mt hstart.1 hp), dite_eq_right hp]
    by_cases hc : j.val < e + m
    · rw [dite_eq_left (hend.2 hc), dite_eq_left hc]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]
      apply interleaveWord_at
      change j.val * B + c.val - D = (j.val - e) * B + h.val
      rw [Nat.sub_mul]
      have hmul := Nat.mul_le_mul_right B (Nat.le_of_not_gt hp)
      omega
    · rw [dite_eq_right (mt hend.1 hc), dite_eq_right hc]
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      have h21 : (2 : Fin 3) ≠ 1 := by decide
      simp only [h20, h21, ↓reduceIte]
      apply interleaveWord_at
      change j.val * B + c.val - D - (m * B + r) =
        (j.val - e - m) * B + (h.val - r)
      rw [Nat.sub_mul, Nat.sub_mul]
      have hmul := Nat.mul_le_mul_right B (Nat.le_of_not_gt hc)
      rw [Nat.add_mul] at hmul
      change r ≤ h.val at hleft
      omega

run_cmd do
  for decl in [``interleaveWord_at, ``columnDelay_balance, ``columnDelay_le_iff,
      ``currentColumn_injective, ``shiftedSym_interleave] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.PartiallyAsynchronousMac
