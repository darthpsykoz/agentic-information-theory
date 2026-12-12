import InfoTheory.Bridge.RelayCoding
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Embedding

/-!
# Zero-error coding for a complementary-switch relay channel

Each use sends one of two source symbols to the destination and the other to the relay.
The destination sees the switch and a deterministic function of the relay action and a
third source symbol. Sending that third symbol one use later lets both receivers' pieces
of a label be used by the destination.
-/

open scoped BigOperators
open InfoTheory.Bridge

namespace InfoTheory.Solutions.RelayChannelSupport.SwitchPipeline

variable {A B G L : Type*} [Fintype A] [Fintype B] [Fintype G]

/-- Channel destination `(E, D, G)` and relay observation `Z` from a fresh fair switch. -/
noncomputable def channel (f : B → A → G) :
    RelayChannel ((Bool → A) × B) A (Bool × A × G) A := by
  classical
  exact {
    trans := fun x y => if y.1.2 = (x.1.1 y.1.1, f x.1.2 x.2) ∧
      y.2 = x.1.1 (!y.1.1) then 1 / 2 else 0
    nonneg := fun x y => by split <;> norm_num
    sum_one := fun x => by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      simp_rw [Fintype.sum_prod_type (α₁ := Bool)]
      rw [Finset.sum_comm]
      have h (e : Bool) : (∑ z : A, ∑ d : A × G,
          if d = (x.1.1 e, f x.1.2 x.2) ∧ z = x.1.1 (!e) then (1 / 2 : ℝ) else 0) = 1 / 2 := by
        simp [ite_and]
      simp_rw [h]
      norm_num }

private theorem channel_support (f : B → A → G) (x : ((Bool → A) × B) × A)
    (y : Bool × A × G) (z : A) (h : (channel f).trans x (y, z) ≠ 0) :
    y.2 = (x.1.1 y.1, f x.1.2 x.2) ∧ z = x.1.1 (!y.1) := by
  classical
  by_contra hn
  exact h (ite_eq_right hn)

private def encode (a : L → Bool → A) (b : L → B) (a₀ : A) (b₀ : B) {n : ℕ}
    (labels : Fin n → L) (i : Fin (n + 1)) : (Bool → A) × B :=
  (if hi : i.val < n then a (labels ⟨i.val, hi⟩) else fun _ => a₀,
    if hi : 0 < i.val then b (labels ⟨i.val - 1, by omega⟩) else b₀)

private def forward (a₀ : A) {n : ℕ} (i : Fin n) (past : Fin i.val → A) : A :=
  if hi : 0 < i.val then past ⟨i.val - 1, by omega⟩ else a₀

private def recover (view : Bool → L ≃ A × G) {n : ℕ}
    (y : Fin (n + 1) → Bool × A × G) (i : Fin n) : L :=
  (view (y i.castSucc).1).symm ((y i.castSucc).2.1, (y i.succ).2.2)

/-- With one extra use, every stream of `n` labels can be communicated with zero error.
    The two inverse maps may differ because the destination sees the realized switch. -/
theorem zeroErrorCode (f : B → A → G) (a : L → Bool → A) (b : L → B)
    (view : Bool → L ≃ A × G)
    (hview : ∀ e l, view e l = (a l e, f (b l) (a l (!e))))
    (a₀ : A) (b₀ : B) (n : ℕ) :
    ∃ (enc : (Fin n → L) → Fin (n + 1) → (Bool → A) × B)
      (relay : ∀ i : Fin (n + 1), (Fin i.val → A) → A)
      (dec : (Fin (n + 1) → Bool × A × G) → Fin n → L),
      ∀ (labels : Fin n → L) (z : Fin (n + 1) → A) (y : Fin (n + 1) → Bool × A × G),
        (∏ i : Fin (n + 1), (channel f).trans
        (enc labels i, relay i (fun j => z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) (y i, z i)) ≠ 0 →
        dec y = labels := by
  refine ⟨encode a b a₀ b₀, forward a₀, recover view, ?_⟩
  intro labels z y h
  have hs (i : Fin (n + 1)) := channel_support f _ _ _
    ((Finset.prod_ne_zero_iff.mp h) i (Finset.mem_univ i))
  funext i
  have hd : (y i.castSucc).2.1 = a (labels i) (y i.castSucc).1 := by
    simpa [encode, i.isLt] using congrArg Prod.fst (hs i.castSucc).1
  have hz : z i.castSucc = a (labels i) (!(y i.castSucc).1) := by
    simpa [encode, i.isLt] using (hs i.castSucc).2
  have hg : (y i.succ).2.2 = f (b (labels i)) (z i.castSucc) := by
    have hidx (hi : i.val < n + 1) : (⟨i.val, hi⟩ : Fin (n + 1)) = i.castSucc := Fin.ext rfl
    simpa [encode, forward, Fin.val_succ, hidx] using congrArg Prod.snd (hs i.succ).1
  rw [recover, hd, hg, hz, ← hview]
  exact (view _).symm_apply_apply _

/-- All nonnegative rates below the label alphabet's logarithm are achievable with zero
    error for every sufficiently large block length, using the Core message convention. -/
theorem isRelayAchievable_of_lt [Fintype L] (f : B → A → G)
    (a : L → Bool → A) (b : L → B) (view : Bool → L ≃ A × G)
    (hview : ∀ e l, view e l = (a l e, f (b l) (a l (!e))))
    (a₀ : A) (b₀ : B) {R : ℝ} (hR : 0 ≤ R)
    (hlt : R < Real.logb 2 (Fintype.card L)) :
    IsRelayAchievable (channel f) R := by
  classical
  let C : ℝ := Real.logb 2 (Fintype.card L)
  have hgap : 0 < C - R := sub_pos.mpr hlt
  have hcard : 0 < Fintype.card L := by
    by_contra! h
    have hz : Fintype.card L = 0 := by omega
    simp [hz] at hlt
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (C / (C - R))
  refine ⟨hR, fun ε hε => ⟨N + 1, fun n hn => ?_⟩⟩
  cases n with
  | zero => omega
  | succ n =>
    dsimp only
    let M := max 1 (Nat.floor ((2 : ℝ) ^ ((n + 1 : ℕ) * R)))
    have hNn : (N : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast (show N ≤ n + 1 by omega)
    have hexp : ((n + 1 : ℕ) : ℝ) * R ≤ (n : ℝ) * C := by
      have h := (div_lt_iff₀ hgap).mp (hN.trans_le hNn)
      push_cast at h ⊢
      linarith
    have hpow : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) ≤ ((Fintype.card L : ℕ) : ℝ) ^ n := by
      calc
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * C) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = _ := by
          rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
            Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hcard)]
    have hM : M ≤ Fintype.card (Fin n → L) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact max_le (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hcard)))
        (Nat.floor_le_of_le (by exact_mod_cast hpow))
    let labels : Fin M ↪ (Fin n → L) :=
      (Fin.castLEEmb hM).trans (Fintype.equivFin (Fin n → L)).symm.toEmbedding
    have : Nonempty (Fin M) := ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
    obtain ⟨enc, relay, dec, hdec⟩ := zeroErrorCode f a b view hview a₀ b₀ n
    refine ⟨fun m => enc (labels m), relay, fun y => Function.invFun labels (dec y), ?_⟩
    apply le_trans _ hε.le
    suffices herr : ∀ (m : Fin M) (z : Fin (n + 1) → A)
        (y : Fin (n + 1) → Bool × A × G),
        (if Function.invFun labels (dec y) ≠ m then
          ∏ i : Fin (n + 1), (channel f).trans
            (enc (labels m) i, relay i (fun j => z ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
            (y i, z i) else 0) = 0 by
      simp_rw [herr, Finset.sum_const_zero, mul_zero, le_refl]
    intro m z y
    split
    · rename_i hwrong
      by_contra h
      exact hwrong (by rw [hdec (labels m) z y h]; exact Function.leftInverse_invFun labels.injective m)
    · rfl

/-- Every code's average success probability is at most `(|A| * |G|)^n / M`.
    For a fixed destination word and message, at most one relay observation word can
    have positive probability, because the destination word reveals every switch. -/
theorem averageSuccess_le (f : B → A → G) (n M : ℕ)
    (enc : Fin M → Fin n → (Bool → A) × B) (relay : ∀ i : Fin n, (Fin i.val → A) → A)
    (dec : (Fin n → Bool × A × G) → Fin M) :
    (1 / (M : ℝ)) * ∑ m : Fin M, ∑ z : Fin n → A, ∑ y : Fin n → Bool × A × G,
      (if dec y = m then relayTransSeq (channel f) n M enc relay m z y else 0) ≤
      ((Fintype.card A : ℝ) * Fintype.card G) ^ n / (M : ℝ) := by
  classical
  have hword (y : Fin n → Bool × A × G) :
      (∑ z : Fin n → A, relayTransSeq (channel f) n M enc relay (dec y) z y) ≤
        (1 / 2 : ℝ) ^ n := by
    let z₀ : Fin n → A := fun i => (enc (dec y) i).1 (!(y i).1)
    rw [Finset.sum_eq_single z₀]
    · unfold relayTransSeq
      calc
        _ ≤ ∏ _i : Fin n, (1 / 2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => (channel f).nonneg _ _) fun i _ => by
            unfold channel
            dsimp only
            split <;> norm_num
        _ = _ := by simp
    · intro z _ hne
      by_contra hn
      apply hne
      funext i
      exact (channel_support f _ _ _
        ((Finset.prod_ne_zero_iff.mp hn) i (Finset.mem_univ i))).2
    · simp
  let weight (m : Fin M) (z : Fin n → A) (y : Fin n → Bool × A × G) : ℝ :=
    if dec y = m then relayTransSeq (channel f) n M enc relay m z y else 0
  have hsum : (∑ m, ∑ z, ∑ y, weight m z y) =
      ∑ y : Fin n → Bool × A × G, ∑ z : Fin n → A,
        relayTransSeq (channel f) n M enc relay (dec y) z y := by
    calc
      _ = ∑ m, ∑ y, ∑ z, weight m z y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ y, ∑ m, ∑ z, weight m z y := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp [weight]
  change (1 / (M : ℝ)) * (∑ m, ∑ z, ∑ y, weight m z y) ≤ _
  rw [hsum]
  calc
    _ ≤ (1 / (M : ℝ)) * ∑ _y : Fin n → Bool × A × G, (1 / 2 : ℝ) ^ n := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hword y) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      rw [← mul_pow, show (2 : ℝ) * (Fintype.card A * (Fintype.card G : ℝ)) * (1 / 2) =
        (Fintype.card A : ℝ) * Fintype.card G by ring]
      ring

/-- The counting bound excludes all rates above the logarithm of the destination
    alphabet with the switch coordinate removed. -/
theorem isRelayAchievable_le [Nonempty A] [Nonempty G] (f : B → A → G) {R : ℝ}
    (hR : IsRelayAchievable (channel f) R) :
    R ≤ Real.logb 2 ((Fintype.card A : ℝ) * Fintype.card G) := by
  classical
  let K : ℝ := (Fintype.card A : ℝ) * Fintype.card G
  let C : ℝ := Real.logb 2 K
  change R ≤ C
  by_contra! hlt
  have hgap : 0 < R - C := sub_pos.mpr hlt
  have hK : 1 ≤ K := by
    dsimp only [K]
    exact one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast Fintype.card_pos (α := A)) (by exact_mod_cast Fintype.card_pos (α := G))
  obtain ⟨N, hN⟩ := hR.2 (1 / 2) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / (R - C))
  let n := max N k
  have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right N k
  have hgapn : 2 + (n : ℝ) * C < (n : ℝ) * R := by
    have h := (div_lt_iff₀ hgap).mp (hk.trans_le hkn)
    linarith
  have hcount : (2 : ℝ) ^ ((n : ℝ) * C) = K ^ n := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hK)]
  have hbig : 4 * K ^ n < (2 : ℝ) ^ ((n : ℝ) * R) := calc
    _ = (2 : ℝ) ^ (2 + (n : ℝ) * C) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), hcount]
      norm_num
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hgapn
  let M := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hM : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hMP : (0 : ℝ) < M := by exact_mod_cast hM
  have hfloor := Nat.sub_one_lt_floor ((2 : ℝ) ^ ((n : ℝ) * R))
  have hMfloor : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast le_max_right 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)))
  have hlarge : 2 * K ^ n < (M : ℝ) := by
    have : 1 ≤ K ^ n := one_le_pow₀ hK
    linarith
  obtain ⟨enc, relay, dec, herr⟩ := hN n (le_max_left _ _)
  let prob := relayTransSeq (channel f) n M enc relay
  let error : ℝ := (1 / (M : ℝ)) * ∑ m, ∑ z, ∑ y, if dec y ≠ m then prob m z y else 0
  let success : ℝ := (1 / (M : ℝ)) * ∑ m, ∑ z, ∑ y, if dec y = m then prob m z y else 0
  change error ≤ 1 / 2 at herr
  have htotal : error + success = 1 := by
    have hsplit (m : Fin M) (z : Fin n → A) (y : Fin n → Bool × A × G) :
        (if dec y ≠ m then prob m z y else 0) + (if dec y = m then prob m z y else 0) =
          prob m z y := by
      by_cases h : dec y = m <;> simp [h]
    dsimp only [error, success]
    rw [← mul_add]
    simp_rw [← Finset.sum_add_distrib, hsplit]
    simp only [prob, relayTransSeq_sum_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hMP.ne'
  have hsuccess : success ≤ K ^ n / (M : ℝ) := averageSuccess_le f n M enc relay dec
  have hhalf : K ^ n / (M : ℝ) < (1 / 2 : ℝ) := (div_lt_iff₀ hMP).2 (by linarith)
  linarith

/-- The operational capacity equals the rate approached by the zero-error pipeline whenever
    both switch views are bijective and there are at least two possible labels. -/
theorem relayCapacity_eq [Fintype L] (f : B → A → G)
    (a : L → Bool → A) (b : L → B) (view : Bool → L ≃ A × G)
    (hview : ∀ e l, view e l = (a l e, f (b l) (a l (!e))))
    (a₀ : A) (b₀ : B) (hsize : 1 < Fintype.card L) :
    relayCapacity (channel f) = Real.logb 2 ((Fintype.card A : ℝ) * Fintype.card G) := by
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty G := ⟨f b₀ a₀⟩
  have hcard : (Fintype.card L : ℝ) = (Fintype.card A : ℝ) * Fintype.card G := by
    exact_mod_cast (Fintype.card_congr (view false)).trans (Fintype.card_prod A G)
  rw [← hcard]
  have hpos : 0 < Real.logb 2 (Fintype.card L) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hsize)
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨0, isRelayAchievable_of_lt f a b view hview a₀ b₀ le_rfl hpos⟩
  · intro rate hrate
    rw [hcard]
    exact isRelayAchievable_le f hrate
  · intro w hw
    refine ⟨(max 0 w + Real.logb 2 (Fintype.card L)) / 2, ?_, ?_⟩
    · exact isRelayAchievable_of_lt f a b view hview a₀ b₀ (by positivity)
        (by linarith [max_lt hpos hw])
    · linarith [le_max_right 0 w, max_lt hpos hw]

run_cmd do
  for decl in [``channel, ``zeroErrorCode, ``isRelayAchievable_of_lt, ``averageSuccess_le,
      ``isRelayAchievable_le, ``relayCapacity_eq] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.RelayChannelSupport.SwitchPipeline
