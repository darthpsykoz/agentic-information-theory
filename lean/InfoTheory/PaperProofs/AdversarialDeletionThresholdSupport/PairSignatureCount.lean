import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairSignature
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-! Counting the actual fields in the two-ended pair signatures. -/

open Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- A block stores its exceptional flag, zero count, and the cutoff and deficit digits when present. -/
abbrev PairSignatureBlock (n : ℕ) {l : ℕ} (p : Fin l → ℕ) :=
  Bool × Fin (n+1) × Option (Fin (n+1) × Option (∀ j, Fin (p j * n^2 + 1)))

/-- The majority flag, majority count, leading zeros, depth, and remainder zero count,
with one possible record per full block. -/
abbrev PairSignatureCode (n B : ℕ) {l : ℕ} (p : Fin l → ℕ) :=
  (Bool × Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1)) ×
    (Fin B → Option (PairSignatureBlock n p))

private theorem add_one_le_mul_of_two {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) :
    a + 1 ≤ n * a := (show a + 1 ≤ 2*a by omega).trans (Nat.mul_le_mul_right _ hn)

/-- The finite signature space has a polynomial number of possibilities per block slot. -/
theorem pairSignatureCode_card_le {n B l : ℕ} (p : Fin l → ℕ) (hn : 2 ≤ n)
    (hp : ∀ i, p i + 1 ≤ n) :
    Fintype.card (PairSignatureCode n B p) ≤ n ^ (9 + (3*l+8)*B) := by
  have hn₀ : 0 < n := by omega
  have hp_one (j : ℕ) : 1 ≤ n^j := Nat.succ_le_of_lt (pow_pos hn₀ _)
  have hnn : n + 1 ≤ n^2 := calc
    _ ≤ 2*n := by omega
    _ ≤ n*n := Nat.mul_le_mul_right _ hn
    _ = _ := by ring
  have hpow (i : Fin l) : p i * n^2 + 1 ≤ n^3 := calc
    _ ≤ (p i + 1) * n^2 := by nlinarith [hp_one 2]
    _ ≤ n * n^2 := Nat.mul_le_mul_right _ (hp i)
    _ = _ := by ring
  let a := ∏ i, (p i * n^2 + 1)
  have ha : a ≤ n^(3*l) := calc
    _ ≤ ∏ _ : Fin l, n^3 := Finset.prod_le_prod' fun i _ => hpow i
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hr₁ : a + 1 ≤ n^(3*l+1) := by
    rw [pow_succ, mul_comm (n^(3*l))]
    exact (Nat.add_le_add_right ha 1).trans (add_one_le_mul_of_two hn (hp_one _))
  have hr₂ : (n+1) * (a+1) + 1 ≤ n^(3*l+4) := calc
    _ ≤ n^2 * n^(3*l+1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hnn hr₁) _
    _ = n^(3*l+3) + 1 := by rw [← pow_add]; congr 2 <;> omega
    _ ≤ n * n^(3*l+3) := add_one_le_mul_of_two hn (hp_one _)
    _ = _ := by rw [pow_succ _ (3*l+3), mul_comm]
  have hr₀ : 2 * (n+1) ≤ n^3 := (Nat.mul_le_mul hn hnn).trans_eq (by ring)
  have hr₃ : 2 * (n+1) * ((n+1)*(a+1)+1) + 1 ≤ n^(3*l+8) := calc
    _ ≤ n^3 * n^(3*l+4) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hr₀ hr₂) _
    _ = n^(3*l+7) + 1 := by rw [← pow_add]; congr 2 <;> omega
    _ ≤ n * n^(3*l+7) := add_one_le_mul_of_two hn (hp_one _)
    _ = _ := by rw [pow_succ _ (3*l+7), mul_comm]
  have hglob : 2 * (n+1)^4 ≤ n^9 := calc
    _ ≤ n * (n^2)^4 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hnn _)
    _ = _ := by ring
  have hc₁ : Fintype.card (Bool × Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1)) =
      2 * (n+1)^4 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  have hc₂ : Fintype.card (Option (PairSignatureBlock n p)) =
      2*(n+1)*((n+1)*(a+1)+1)+1 := by
    simp only [PairSignatureBlock, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_pi, a]
    ring
  have hcard : Fintype.card (PairSignatureCode n B p) =
      2 * (n+1)^4 * (2*(n+1)*((n+1)*(a+1)+1)+1)^B := by
    unfold PairSignatureCode
    rw [Fintype.card_prod, Fintype.card_pi_const, hc₁, hc₂]
  rw [hcard, pow_add, pow_mul]
  exact Nat.mul_le_mul hglob (Nat.pow_le_pow_left hr₃ _)

/-- The number of full-block slots permitted by the depth formula in Proposition 3. -/
noncomputable def pairSignatureDepthSlots (l P : ℕ) (χ : ℝ) : ℕ :=
  2 ^ ((⌊2 * (l : ℝ)^5 * (2^l : ℕ) * Real.logb 2 (2 + Real.logb 2 P)⌋₊ +
    ⌊2 * (l : ℝ) / χ⌋₊ + 1) * l)

/-- The fixed exponent in the polylogarithmic bound on the number of block slots. -/
def pairSignatureSlotExponent (l : ℕ) : ℕ := 2 * l^6 * 2^l

private lemma two_rpow_logb {x : ℝ} (hx : 0 < x) : (2 : ℝ)^Real.logb 2 x = x :=
  Real.rpow_logb (by norm_num) (by norm_num) hx

/-- The exact permitted depth gives at most a fixed constant times a power of `2 + log₂(2n)` slots. -/
theorem pairSignatureDepthSlots_le (l n P : ℕ) (χ : ℝ) (hP : 1 ≤ P) (hPn : P ≤ 2*n) :
    (pairSignatureDepthSlots l P χ : ℝ) ≤
      (2 : ℝ) ^ ((⌊2 * (l : ℝ) / χ⌋₊ + 1) * l : ℕ) *
        (2 + Real.logb 2 (2*n)) ^ pairSignatureSlotExponent l := by
  let b : ℝ := 2 + Real.logb 2 P
  let D := pairSignatureSlotExponent l
  let L : ℝ := 2 * (l : ℝ)^5 * (2^l : ℕ) * Real.logb 2 b
  let H : ℕ := (⌊2 * (l : ℝ) / χ⌋₊ + 1) * l
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hPpos : (0 : ℝ) < P := zero_lt_one.trans_le hP'
  have hb : (1 : ℝ) ≤ b := by
    dsimp [b]
    linarith [Real.logb_nonneg (show (1 : ℝ) < 2 by norm_num) hP']
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hb)
  have hLmul : L * l = D * Real.logb 2 b := by
    dsimp [L, D, pairSignatureSlotExponent]
    push_cast
    ring
  have hceil : (↑((⌊L⌋₊ + ⌊2 * (l : ℝ) / χ⌋₊ + 1) * l) : ℝ) ≤ H + Real.logb 2 b * D := by
    dsimp [H]
    push_cast
    have h := mul_le_mul_of_nonneg_right (Nat.floor_le hL) (by positivity : (0 : ℝ) ≤ l)
    linarith [hLmul]
  have hbUpper : b ≤ 2 + Real.logb 2 (2*n) := by
    have h : (P : ℝ) ≤ 2*n := by exact_mod_cast hPn
    dsimp [b]
    linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hPpos h]
  calc
    _ = (2 : ℝ) ^ (↑((⌊L⌋₊ + ⌊2 * (l : ℝ) / χ⌋₊ + 1) * l) : ℝ) := by
      rw [Real.rpow_natCast]
      exact Nat.cast_pow _ _
    _ ≤ (2 : ℝ) ^ (H + Real.logb 2 b * D) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    _ = (2 : ℝ) ^ H * b^D := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
        two_rpow_logb (zero_lt_one.trans_le hb), Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hbUpper _) (by positivity)

/-- A slot count of the form in Proposition 3 gives the exact asymptotic bound on the
number of pair signatures, including the two extra powers in the exponent. -/
theorem pairSignatureCode_eventually_le {l : ℕ} (p : Fin l → ℕ) (B : ℕ → ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ᶠ n in atTop, (B n : ℝ) ≤ K * (2 + Real.logb 2 (2*n)) ^ pairSignatureSlotExponent l) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (PairSignatureCode n (B n) p) : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 n) ^ (pairSignatureSlotExponent l + 2)) := by
  let D := pairSignatureSlotExponent l
  let A := 9 + (3*(l : ℝ)+8)*K*4^D
  have ht : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hB, eventually_ge_atTop (2 : ℕ), eventually_ge_atTop ((∑ i, p i) + 1),
    (tendsto_atTop.mp ht) (max 1 A)] with n hbn hn hp hL
  let L := Real.logb 2 n
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hLA : A ≤ L := (le_max_right _ _).trans hL
  have hpl (i : Fin l) : p i + 1 ≤ n :=
    (Nat.add_le_add_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _).trans hp
  have hlog : 2 + Real.logb 2 (2*n) ≤ 4*L := by
    rw [Real.logb_mul (by norm_num) hn'.ne', Real.logb_self_eq_one (b := 2) (by norm_num)]
    dsimp [L] at hL₁ ⊢
    linarith
  have hz₀ : 0 ≤ 2 + Real.logb 2 (2*n) := by
    have h : (1 : ℝ) ≤ 2*n := by
      have h' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) h]
  have hbr : (B n : ℝ) ≤ K * (4^D * L^D) := by
    rw [← mul_pow]
    exact hbn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz₀ hlog _) hK)
  have hD₁ : (1 : ℝ) ≤ L^D := one_le_pow₀ hL₁
  have hdigit : (9 : ℝ) + (3*l+8) * (B n : ℝ) ≤ A * L^D := by
    have h₁ := mul_le_mul_of_nonneg_left hbr (show 0 ≤ 3*(l : ℝ)+8 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hD₁ (by norm_num : (0 : ℝ) ≤ 9)
    dsimp [A]
    linarith
  have hexp : (↑(9+(3*l+8)*B n) : ℝ) * L ≤ L^(D+2) := by
    push_cast
    have hL₀ : 0 ≤ L := zero_le_one.trans hL₁
    calc
      _ ≤ A * L^D * L := mul_le_mul_of_nonneg_right hdigit hL₀
      _ ≤ L * L^D * L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLA (by positivity)) hL₀
      _ = _ := by rw [pow_succ, pow_succ]; ring
  calc
    _ ≤ (n : ℝ) ^ (9+(3*l+8)*B n) := by exact_mod_cast pairSignatureCode_card_le p hn hpl
    _ = (2 : ℝ) ^ ((↑(9+(3*l+8)*B n) : ℝ) * L) := by
      rw [mul_comm (↑(9+(3*l+8)*B n) : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
      simp [L, two_rpow_logb hn']
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp

/-- The permitted pair signatures obey the paper's `2^(log₂(n)^(2*l^6*2^l+2))` bound
for all sufficiently large word lengths. -/
theorem pairSignatureCount_eventually (l : ℕ) (p : Fin l → ℕ) (χ : ℝ) (P : ℕ → ℕ)
    (hP : ∀ᶠ n : ℕ in atTop, 1 ≤ P n ∧ P n ≤ 2*n) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (PairSignatureCode n (pairSignatureDepthSlots l (P n) χ) p) : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 n) ^ (pairSignatureSlotExponent l + 2)) := by
  apply pairSignatureCode_eventually_le p _ (show 0 ≤ (2 : ℝ) ^ ((⌊2 * (l : ℝ) / χ⌋₊ + 1) * l : ℕ) by positivity)
  exact hP.mono fun n h => pairSignatureDepthSlots_le l n (P n) χ h.1 h.2

/-- One common bound on the number of slots covers all majority counts in the manuscript. -/
theorem pairSignatureDepthSlots_mono (l : ℕ) (χ : ℝ) {P Q : ℕ} (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    pairSignatureDepthSlots l P χ ≤ pairSignatureDepthSlots l Q χ := by
  let C : ℝ := 2 * (l : ℝ)^5 * (2^l : ℕ)
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpos : (0 : ℝ) < P := zero_lt_one.trans_le hP'
  have hPQ' : (P : ℝ) ≤ Q := by exact_mod_cast hPQ
  have h₁ := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hPQ'
  have hsum : 2 + Real.logb 2 (P : ℝ) ≤ 2 + Real.logb 2 (Q : ℝ) := by linarith
  have h₂ := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show 0 < 2 + Real.logb 2 (P : ℝ) by linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hP']) hsum
  have hinner := Nat.floor_mono (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ C by positivity))
  unfold pairSignatureDepthSlots
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_right l (Nat.add_le_add_right (Nat.add_le_add_right hinner _) 1)

/-- An unpadded list of records, each using the finite digit encoding. -/
abbrev PairSignatureRecords (n : ℕ) {l : ℕ} (p : Fin l → ℕ) :=
  (Bool × Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1)) × List (PairSignatureBlock n p)

/-- Padding with absent markers preserves equality of records whenever the block lists fit. -/
def encodePairSignature {n B l : ℕ} {p : Fin l → ℕ}
    (s : PairSignatureRecords n p) : PairSignatureCode n B p :=
  (s.1, fun i : Fin B => s.2[i.val]?)

theorem encodePairSignature_injOn {n B l : ℕ} {p : Fin l → ℕ} :
    Set.InjOn (encodePairSignature (n := n) (B := B) (p := p)) {s | s.2.length ≤ B} := by
  intro x hx y hy he
  change x.2.length ≤ B at hx
  change y.2.length ≤ B at hy
  apply Prod.ext
  · have h := congrArg (fun s : PairSignatureCode n B p => s.1) he
    exact h
  · apply List.ext_getElem?'
    intro i hi
    have hiB : i < B := hi.trans_le (max_le hx hy)
    exact congrFun (congrArg Prod.snd he) ⟨i, hiB⟩

/-- Lemma 8 for any set of the manuscript's signature records at the permitted depths.
The common slot bound covers every word-dependent padding length. -/
theorem pairSignatureRecordsCount_eventually (l : ℕ) (p : Fin l → ℕ) (χ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (PairSignatureRecords n p),
      (∀ s ∈ S, ∃ P : ℕ, 1 ≤ P ∧ P ≤ 2*n ∧ s.2.length ≤ pairSignatureDepthSlots l P χ) →
      (S.card : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 n) ^ (pairSignatureSlotExponent l + 2)) := by
  classical
  have hp : ∀ᶠ n : ℕ in atTop, 1 ≤ 2*n ∧ 2*n ≤ 2*n :=
    (eventually_ge_atTop (1 : ℕ)).mono fun n hn => ⟨by omega, le_rfl⟩
  filter_upwards [pairSignatureCount_eventually l p χ (fun n => 2*n) hp] with n hn S hS
  let B := pairSignatureDepthSlots l (2*n) χ
  let f : PairSignatureRecords n p → PairSignatureCode n B p := encodePairSignature
  have hf : Set.InjOn f (↑S : Set (PairSignatureRecords n p)) := by
    have hfLen (s : PairSignatureRecords n p) (hs : s ∈ S) : s.2.length ≤ B := by
      obtain ⟨P, hP, hPn, hsP⟩ := hS s hs
      exact hsP.trans (pairSignatureDepthSlots_mono l χ hP hPn)
    intro x hx y hy he
    exact encodePairSignature_injOn (hfLen x hx) (hfLen y hy) he
  have hcard : S.card ≤ Fintype.card (PairSignatureCode n B p) := by
    rw [← Finset.card_image_of_injOn hf]
    exact Finset.card_le_univ _
  exact (Nat.cast_le.mpr hcard).trans hn

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
