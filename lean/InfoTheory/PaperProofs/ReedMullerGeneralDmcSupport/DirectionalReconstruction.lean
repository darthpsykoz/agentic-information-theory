import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalSampling

/-! Exact simultaneous reconstruction by a fixed number of derivative votes. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2

private theorem weighted_bad_tuple_count {A : Type*} [Fintype A] (bad : A → Prop)
    (hBad : 8 * (by classical exact ((univ : Finset A).filter bad).card) ≤ Fintype.card A) (M K : ℕ) :
    8 ^ K * (by classical exact ((univ : Finset (Fin M → A)).filter
      (fun a => K ≤ ((univ : Finset (Fin M)).filter (fun i => bad (a i))).card)).card) ≤
        (2 * Fintype.card A) ^ M := by
  classical
  let B : Finset A := univ.filter bad
  let C : Finset (Fin M → A) := univ.filter (fun a => K ≤ (univ.filter (fun i : Fin M => bad (a i))).card)
  let w (a : A) : ℕ := if bad a then 8 else 1
  let W (a : Fin M → A) : ℕ := ∏ i, w (a i)
  have hW (a : Fin M → A) : W a = 8 ^ ((univ : Finset (Fin M)).filter (fun i => bad (a i))).card := by
    unfold W w
    rw [← prod_filter, prod_const]
  have hw : (∑ a, w a) ≤ 2 * Fintype.card A := by
    have hs (a : A) : w a = 1 + (if bad a then 7 else 0) := by unfold w; split <;> norm_num
    simp_rw [hs, sum_add_distrib, ← sum_filter, sum_const, card_univ, nsmul_eq_mul, mul_one]
    change Fintype.card A + B.card * 7 ≤ 2 * Fintype.card A
    change 8 * B.card ≤ Fintype.card A at hBad
    omega
  change 8^K * C.card ≤ _
  calc
    _ = ∑ a ∈ C, 8 ^ K := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
    _ ≤ ∑ a ∈ C, W a := by
      apply sum_le_sum
      intro a ha
      rw [hW]
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp ha).2
    _ ≤ ∑ a, W a := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = ∏ _i : Fin M, ∑ a, w a := (Fintype.prod_sum (fun _i : Fin M => w)).symm
    _ ≤ ∏ _i : Fin M, 2 * Fintype.card A := prod_le_prod' (fun _ _ => hw)
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- `4m+1` votes suffice for simultaneous reconstruction on `2^m` points
if each point has at most a one-eighth fraction of bad candidate votes. -/
theorem exists_good_votes {A X : Type*} [Fintype A] [Fintype X] [Nonempty A] {m : ℕ}
    (hX : Fintype.card X = 2 ^ m) (bad : X → A → Prop)
    (hBad : ∀ x, 8 * (by classical exact ((univ : Finset A).filter (bad x)).card) ≤ Fintype.card A) :
    ∃ a : Fin (4*m+1) → A, ∀ x : X,
      (by classical exact ((univ : Finset (Fin (4*m+1))).filter (fun i => bad x (a i))).card) ≤ 2*m := by
  classical
  let M := 4*m+1
  let K := 2*m+1
  let C (x : X) : Finset (Fin M → A) :=
    univ.filter (fun a => K ≤ (univ.filter (fun i : Fin M => bad x (a i))).card)
  by_contra! hn
  have hSub : (univ : Finset (Fin M → A)) ⊆ univ.biUnion C := by
    intro a _
    obtain ⟨x, hx⟩ := hn a
    exact mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have hCount (x : X) : 8^K * (C x).card ≤ (2 * Fintype.card A)^M := weighted_bad_tuple_count (bad x) (hBad x) M K
  let k := Fintype.card A
  have hCard : k^M ≤ ∑ x, (C x).card := by
    have h := (card_le_card hSub).trans Finset.card_biUnion_le
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, k] using h
  have hLe : 8^K * k^M ≤ 2^m * (2*k)^M := calc
    _ ≤ 8^K * ∑ x, (C x).card := Nat.mul_le_mul_left _ hCard
    _ = ∑ x, 8^K * (C x).card := mul_sum ..
    _ ≤ ∑ _x : X, (2*k)^M := sum_le_sum (fun x _ => hCount x)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ, hX, Nat.cast_id]
  have hExp : m + M < 3*K := by dsimp [M, K]; omega
  have hLt : 2^m * (2*k)^M < 8^K * k^M := by
    rw [mul_pow, ← mul_assoc, ← pow_add,
      show (8 : ℕ) = 2^3 by decide, ← pow_mul]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) hExp) (pow_pos Fintype.card_pos _)
  exact (not_le_of_gt hLt) hLe

/-- Majority of the binary votes, with threshold `2m+1` among `4m+1`. -/
noncomputable def derivativeMajority {m : ℕ} (f : Fin (4*m+1) → Word m) : Word m := by
  classical
  exact fun x => if 2*m+1 ≤ ((univ : Finset (Fin (4*m+1))).filter (fun i => f i x = 1)).card then 1 else 0

private theorem majority_eq_of_few_wrong {m : ℕ} (g : Fin (4*m+1) → Word m) (f : Word m) (x : Point m)
    (h : (by classical exact ((univ : Finset (Fin (4*m+1))).filter (fun i => g i x ≠ f x)).card) ≤ 2*m) :
    derivativeMajority g x = f x := by
  classical
  have hb (u : ZMod 2) : u = 0 ∨ u = 1 := by decide +revert
  unfold derivativeMajority
  rcases hb (f x) with hf | hf
  · rw [hf] at h ⊢
    have he (u : ZMod 2) : u ≠ 0 ↔ u = 1 := by decide +revert
    simp_rw [he] at h
    exact ite_eq_right (not_le_of_gt (Nat.lt_succ_of_le h))
  · rw [hf] at h ⊢
    have hC := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (4*m+1)))) (fun i => g i x = 1)
    rw [card_univ, Fintype.card_fin] at hC
    have hB : ((univ : Finset (Fin (4*m+1))).filter (fun i => ¬ g i x = 1)).card ≤ 2*m := by
      convert h using 1 <;> congr 1 <;> ext i <;> simp
    exact ite_eq_left (by omega)

set_option maxHeartbeats 600000 in
/-- Every sufficiently low-weight word is the pointwise majority of
`4m+1` of its directional votes. -/
theorem low_weight_derivative_majority {m t : ℕ} (f : Word m) (hM : t+3 ≤ m)
    (hW : rmWordWeight f ≤ 2 ^ (m-(t+3))) :
    ∃ L : Fin (4*m+1) → DirectionalFrame m t, derivativeMajority (fun i => sampledDerivative (L i) f) = f := by
  classical
  have hX : Fintype.card (Point m) = 2 ^ m := by rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
  obtain ⟨L, hL⟩ := exists_good_votes (A := DirectionalFrame m t) (X := Point m) (m := m) hX
    (fun x a => sampledDerivative a f x ≠ f x) (fun x => by
      convert directional_bad_frame_card_le f x hM hW using 1 <;> congr 1 <;> congr 1 <;> ext a <;> simp)
  refine ⟨L, funext fun x => ?_⟩
  apply majority_eq_of_few_wrong (fun i => sampledDerivative (L i) f) f x
  convert hL x using 1 <;> congr 1 <;> ext i <;> simp

run_cmd do
  for result in #[``exists_good_votes, ``low_weight_derivative_majority] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
