import InfoTheory.Core.Entropy
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The weighted Hall condition for non-alternating extension tables. -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

open Finset
open scoped BigOperators

abbrev Word (n : ℕ) := Fin n → Bool

/-- Neighboring positions have different labels. -/
def Alternating {n : ℕ} (w : Word n) : Prop :=
  ∀ (i j : Fin n), j.val = i.val + 1 → w i ≠ w j

abbrev Slots (n k : ℕ) := {I : Finset (Fin n) // I.card ≤ k}

/-- A left vertex specifies retained positions, their labels, and a side message. -/
abbrev TableInput (n k b : ℕ) := (Σ I : Slots n k, I.val → Bool) × Fin (2 ^ b)

def Extends {n k b : ℕ} (u : TableInput n k b) (w : Word n) : Prop :=
  ∀ i : u.1.1.val, w i = u.1.2 i

/-- The Hall load (L_{max}) in the manuscript, with nonnegative integer powers. -/
noncomputable def hallLoad (k b n : ℕ) : ℝ :=
  (2 : ℝ) ^ b * (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i) /
    ((2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k))

/-- The form of the Hall load in the manuscript, with the powers written as
integer exponents. -/
theorem hallLoad_eq {k b n : ℕ} (hk : k + 2 ≤ n) :
    hallLoad k b n =
      (2 : ℝ) ^ ((b : ℤ) - n) / (1 - (2 : ℝ) ^ ((((1 + k : ℕ)) : ℤ) - n)) *
        ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i := by
  have hpos : 0 < (2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k) :=
    sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
  have htwo : (2 : ℝ) ≠ 0 := by norm_num
  rw [hallLoad, zpow_natCast_sub_natCast₀ htwo, zpow_natCast_sub_natCast₀ htwo]
  have hn : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ htwo
  have hf : 1 - (2 : ℝ) ^ (1 + k) / (2 : ℝ) ^ n =
      ((2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k)) / (2 : ℝ) ^ n := by
    field_simp
  rw [hf]
  field_simp

private theorem alternating_determined {n : ℕ} (hn : 0 < n) {v w : Word n}
    (hv : Alternating v) (hw : Alternating w) (h0 : v ⟨0, hn⟩ = w ⟨0, hn⟩) : v = w := by
  funext ⟨i, hi⟩
  induction i with
  | zero => exact h0
  | succ i ih =>
    let j : Fin n := ⟨i, by omega⟩
    let j' : Fin n := ⟨i + 1, hi⟩
    have hp : v j = w j := ih j.2
    have hv' := hv j j' rfl
    have hw' := hw j j' rfl
    change v j' = w j'
    cases h_vj : v j <;> cases h_wj : w j <;> cases h_v : v j' <;> cases h_w : w j' <;>
      simp_all

open Classical in
private theorem alternating_card_le_two {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (Alternating : Word n → Prop)).card ≤ 2 := by
  rw [← Fintype.card_of_subtype (p := (Alternating : Word n → Prop)) _ (by simp)]
  have h := Fintype.card_le_of_injective
    (fun w : {w : Word n // Alternating w} => w.val ⟨0, hn⟩)
    (fun v w h => Subtype.ext (alternating_determined hn v.2 w.2 h))
  simpa using h

open Classical in
private theorem extending_card {n k b : ℕ} (u : TableInput n k b) :
    (Finset.univ.filter (Extends u)).card = 2 ^ (n - u.1.1.val.card) := by
  let I := u.1.1.val
  let equiv : {w : Word n // Extends u w} ≃ (↥(Iᶜ : Finset (Fin n)) → Bool) :=
    { toFun := fun w i => w.val i
      invFun := fun f => ⟨fun i => if hi : i ∈ I then u.1.2 ⟨i, hi⟩
        else f ⟨i, Finset.mem_compl.mpr hi⟩, fun i => by simp [I, i.2]⟩
      left_inv := fun w => Subtype.ext (by
        funext i
        by_cases hi : i ∈ I
        · simpa [hi] using (w.2 ⟨i, hi⟩).symm
        · simp [hi])
      right_inv := fun f => by
        funext i
        simp [Finset.mem_compl.mp i.2] }
  rw [← Fintype.card_of_subtype (p := Extends u) _ (by simp), Fintype.card_congr equiv]
  simp [I]

private theorem slot_weight_sum (n k : ℕ) :
    (∑ I : Slots n k, (2 : ℝ) ^ I.val.card) =
      ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * 2 ^ i := by
  classical
  let s := (Finset.univ : Finset (Finset (Fin n))).filter (fun I => I.card ≤ k)
  have hs (I : Finset (Fin n)) : I ∈ s ↔ I.card ≤ k := by simp [s]
  rw [← Finset.sum_subtype s hs (fun I : Finset (Fin n) => (2 : ℝ) ^ I.card)]
  rw [← Finset.sum_fiberwise_of_maps_to' (g := Finset.card)
    (t := Finset.range (k + 1)) (fun I hI => Finset.mem_range.mpr (Nat.lt_succ_of_le ((hs I).mp hI)))]
  apply Finset.sum_congr rfl
  intro i hi
  have hcard : s.filter (fun I => I.card = i) = (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext I
    simp only [Finset.mem_filter, hs, Finset.mem_powersetCard_univ]
    exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hi), h⟩⟩
  rw [hcard]
  simp [Finset.card_powersetCard]

open Classical in
private noncomputable def neighbors {n k b : ℕ} (u : TableInput n k b) : Finset (Word n) :=
  (univ.filter (Extends u)) \ (univ.filter Alternating)

open Classical in
private theorem mem_neighbors {n k b : ℕ} (u : TableInput n k b) (w : Word n) :
    w ∈ neighbors u ↔ Extends u w ∧ ¬ Alternating w := by simp [neighbors]

private theorem degree_bound {n k b : ℕ} (hn : 2 ≤ n) (hk : k + 2 ≤ n)
    (u : TableInput n k b) :
    (2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k) ≤ ((neighbors u).card : ℝ) * (2 : ℝ) ^ u.1.1.val.card := by
  classical
  let i := u.1.1.val.card
  have hi : i ≤ k := u.1.1.2
  have hdeg : 2 ^ (n - i) ≤ (neighbors u).card + 2 := by
    have h := Finset.card_le_card_sdiff_add_card (s := Finset.univ.filter (Extends u))
      (t := Finset.univ.filter Alternating)
    rw [extending_card] at h
    exact h.trans (Nat.add_le_add_left (alternating_card_le_two (by omega)) _)
  have hreal : (2 : ℝ) ^ (n - i) ≤ ((neighbors u).card : ℝ) + 2 := by exact_mod_cast hdeg
  have hm := mul_le_mul_of_nonneg_right hreal (by positivity : 0 ≤ (2 : ℝ) ^ i)
  rw [← pow_add, Nat.sub_add_cancel (show i ≤ n by omega)] at hm
  have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hi
  rw [pow_add, pow_one]
  change _ ≤ _ * (2 : ℝ) ^ i
  nlinarith only [hm, hpow]

open Classical in
private noncomputable def flow {n k b : ℕ} (u : TableInput n k b) (w : Word n) : ℝ :=
  if w ∈ neighbors u then 1 / ((neighbors u).card : ℝ) else 0

private theorem flow_nonneg {n k b : ℕ} (u : TableInput n k b) (w : Word n) :
    0 ≤ flow u w := by
  unfold flow
  split <;> positivity

private theorem flow_row {n k b : ℕ} (D : ℝ)
    (hD : 0 < D) (u : TableInput n k b)
    (hbound : D ≤ ((neighbors u).card : ℝ) * (2 : ℝ) ^ u.1.1.val.card) :
    ∑ w : Word n, flow u w = 1 := by
  classical
  have hpos : (neighbors u).card ≠ 0 := by
    intro he
    simp [he] at hbound
    linarith
  unfold flow
  rw [← Finset.sum_filter]
  simp [hpos, Finset.sum_const, nsmul_eq_mul]

private theorem flow_column {n k b : ℕ} (hn : 2 ≤ n) (hk : k + 2 ≤ n)
    (w : Word n) : ∑ u : TableInput n k b, flow u w ≤ hallLoad k b n := by
  classical
  let D := (2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k)
  have hD : 0 < D := sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
  have hterm (u : TableInput n k b) : flow u w ≤
      if Extends u w then ((2 : ℝ) ^ u.1.1.val.card) / D else 0 := by
    unfold flow
    split
    · next hw =>
      have he := ((mem_neighbors u w).mp hw).1
      rw [ite_eq_left he]
      have hpos : 0 < ((neighbors u).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨w, hw⟩)
      rw [div_le_div_iff₀ hpos hD, one_mul, mul_comm ((2 : ℝ) ^ u.1.1.val.card)]
      exact degree_bound hn hk u
    · split <;> positivity
  refine (Finset.sum_le_sum fun u _ => hterm u).trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  have hlabel (I : Slots n k) :
      (∑ a : I.val → Bool, ∑ j : Fin (2 ^ b),
        if Extends (⟨I, a⟩, j) w then (2 : ℝ) ^ I.val.card / D else 0) =
      (2 : ℝ) ^ b * ((2 : ℝ) ^ I.val.card / D) := by
    let a₀ : I.val → Bool := fun i => w i
    have hmatch (a : I.val → Bool) (j : Fin (2 ^ b)) : Extends (⟨I, a⟩, j) w ↔ a = a₀ :=
      ⟨fun h => funext fun i => (h i).symm, fun h i => h.symm ▸ rfl⟩
    simp_rw [hmatch]
    simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hlabel, ← Finset.mul_sum, ← Finset.sum_div, slot_weight_sum]
  unfold hallLoad
  ring

/-- Lemma 1. The non-alternating words admit an injective extension table
whenever the specified Hall load is at most one. -/
theorem nonalternating_hall_tables {n k b : ℕ} (hn : 2 ≤ n) (hk : k ≤ n - 2)
    (hload : hallLoad k b n ≤ 1) :
    ∃ τ : TableInput n k b → {w : Word n // ¬ Alternating w},
      Function.Injective τ ∧ ∀ u, Extends u (τ u).val := by
  classical
  have hkn : k + 2 ≤ n := by omega
  let D := (2 : ℝ) ^ n - (2 : ℝ) ^ (1 + k)
  have hD : 0 < D := sub_pos.mpr (pow_lt_pow_right₀ (by norm_num) (by omega))
  suffices hhall : ∀ S : Finset (TableInput n k b), S.card ≤ (S.biUnion neighbors).card by
    obtain ⟨f, hf, hmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective neighbors).mp hhall
    exact ⟨fun u => ⟨f u, ((mem_neighbors u (f u)).mp (hmem u)).2⟩,
      fun a b h => hf (congrArg Subtype.val h),
      fun u => ((mem_neighbors u (f u)).mp (hmem u)).1⟩
  intro S
  let V := S.biUnion neighbors
  have hzero (u : TableInput n k b) (hu : u ∈ S) (w : Word n) (hw : w ∉ V) :
      flow u w = 0 := by
    apply ite_eq_right
    intro hm
    exact hw (Finset.mem_biUnion.mpr ⟨u, hu, hm⟩)
  have hrow (u : TableInput n k b) (hu : u ∈ S) : (∑ w ∈ V, flow u w) = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ V)
      (fun w _ hw => hzero u hu w hw)]
    exact flow_row D hD u (degree_bound hn hkn u)
  have hcol (w : Word n) : ∑ u ∈ S, flow u w ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun u _ _ => flow_nonneg u w)).trans ((flow_column hn hkn w).trans hload)
  exact_mod_cast (show (S.card : ℝ) ≤ (V.card : ℝ) from calc
    _ = ∑ u ∈ S, (1 : ℝ) := by simp
    _ = ∑ u ∈ S, ∑ w ∈ V, flow u w := Finset.sum_congr rfl (fun u hu => (hrow u hu).symm)
    _ = ∑ w ∈ V, ∑ u ∈ S, flow u w := Finset.sum_comm
    _ ≤ ∑ _w ∈ V, (1 : ℝ) := Finset.sum_le_sum fun w _ => hcol w
    _ = _ := by simp)

open Classical in
private theorem alternating_card {n : ℕ} (hn : 0 < n) :
    Fintype.card {w : Word n // Alternating w} = 2 := by
  apply le_antisymm
  · rw [Fintype.card_subtype]
    exact alternating_card_le_two hn
  · let word : Bool → Word n := fun a i => if i.val % 2 = 0 then a else !a
    have hword (a : Bool) : Alternating (word a) := by
      intro i j hj
      have hpar : j.val % 2 = 0 ↔ i.val % 2 ≠ 0 := by omega
      by_cases hi : i.val % 2 = 0 <;> cases a <;> simp [word, hpar, hi]
    let f : Bool → {w : Word n // Alternating w} := fun a => ⟨word a, hword a⟩
    have hf : Function.Injective f := by
      intro a b h
      have he := congrArg (fun w : {w : Word n // Alternating w} => w.val ⟨0, hn⟩) h
      simpa [f, word] using he
    simpa using Fintype.card_le_of_injective f hf

open Classical in
/-- The number of allowable annotated position sets and side messages. -/
theorem table_input_card (n k b : ℕ) :
    Fintype.card (TableInput n k b) =
      2 ^ b * ∑ i ∈ Finset.range (k + 1), n.choose i * 2 ^ i := by
  have hs : (∑ I : Slots n k, (2 : ℕ) ^ I.val.card) =
      ∑ i ∈ Finset.range (k + 1), n.choose i * 2 ^ i := by
    exact_mod_cast slot_weight_sum n k
  simp [TableInput, hs, mul_comm]

/-- The finite volume inequality in Proposition 2(a) and its exact
pure side-information implication. -/
theorem hall_table_finite_volume {n k b : ℕ} (hn : 2 ≤ n)
    (τ : TableInput n k b → {w : Word n // ¬ Alternating w}) (hτ : Function.Injective τ) :
    (2 ^ b * ∑ i ∈ Finset.range (k + 1), n.choose i * 2 ^ i ≤ 2 ^ n - 2) ∧
      (k = 0 → 0 < b → b + 1 ≤ n) := by
  classical
  have h := Fintype.card_le_of_injective τ hτ
  rw [table_input_card, Fintype.card_subtype_compl, alternating_card (by omega)] at h
  have hcard : Fintype.card (Word n) = 2 ^ n := by simp
  rw [hcard] at h
  refine ⟨h, fun hk _ => ?_⟩
  subst k
  simp at h
  by_contra! hbn
  have hpow : (2 : ℕ) ^ n ≤ 2 ^ b := pow_le_pow_right₀ (by decide) (by omega)
  have htwo : (2 : ℕ) ≤ 2 ^ n := by
    calc
      _ = 2 ^ (1 : ℕ) := by simp
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by omega)
  omega

end InfoTheory.PaperProofs.SampleCompressionSideBits
