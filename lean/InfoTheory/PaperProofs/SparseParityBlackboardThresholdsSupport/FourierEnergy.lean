import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FiniteLaw

/-! The deterministic Fourier energy and basic exact bandwidth bounds. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-- The family of allowed k-element parity secrets. -/
def secrets (n k : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard k

@[simp] theorem secrets_card (n k : ℕ) : (secrets n k).card = n.choose k := by
  simp [secrets, card_powersetCard]

theorem secrets_nonempty {n k : ℕ} (h : k ≤ n) : (secrets n k).Nonempty := by
  have hpos := Nat.choose_pos h
  rw [← secrets_card] at hpos
  exact Finset.card_pos.mp hpos

/-- The total level-k conditional energy of a finite-alphabet encoder. -/
def fourierEnergy {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ)
    (M : Example n → β) : ℝ :=
  ∑ S ∈ secrets n k, messageEnergy (nullMass n) (labeledWalsh S) M

/-- The supremum of the deterministic b-bit Fourier energies, attained
because the space of encoders is finite. -/
def F (n k b : ℕ) : ℝ :=
  sSup (Set.range (fourierEnergy k : (Example n → Fin (2^b)) → ℝ))

theorem fourierEnergy_nonneg {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β] (k : ℕ)
    (M : Example n → β) :
    0 ≤ fourierEnergy k M := by
  apply sum_nonneg
  intro S hS
  exact sum_nonneg fun a _ => mul_nonneg (messageMass_nonneg (nullMass_nonneg n) M a) (sq_nonneg _)

private theorem messageEnergy_input {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (f : Example n → ℝ) (M : Example n → β) :
    messageEnergy (nullMass n) f M =
      ∑ z, nullMass n z * messageMean (nullMass n) f M (M z) ^ 2 := by
  unfold messageEnergy messageMass
  simp_rw [sum_mul]
  calc
    _ = ∑ x, ∑ i ∈ univ.filter (fun i => M i = x),
          nullMass n i * messageMean (nullMass n) f M (M i)^2 := by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro i hi
      rw [(mem_filter.mp hi).2]
    _ = _ := sum_fiberwise_of_maps_to (g := M) (fun _ _ => mem_univ _) _

theorem messageEnergy_le_one {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset (Fin n)) (M : Example n → β) :
    messageEnergy (nullMass n) (labeledWalsh S) M ≤ 1 := by
  rw [messageEnergy_input, ← nullMass_total n]
  refine sum_le_sum fun z _ => ?_
  have hb := lpnMessage_bias_bounds S M (M z)
  have hm : messageMean (nullMass n) (labeledWalsh S) M (M z) ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (by linarith [hb.1] :
      0 ≤ 1 + messageMean (nullMass n) (labeledWalsh S) M (M z))]
  simpa using mul_le_mul_of_nonneg_left hm (nullMass_nonneg n z)

theorem fourierEnergy_le_card {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (k : ℕ) (M : Example n → β) : fourierEnergy k M ≤ n.choose k := by
  unfold fourierEnergy
  calc
    _ ≤ ∑ _S ∈ secrets n k, (1 : ℝ) := sum_le_sum fun S _ => messageEnergy_le_one S M
    _ = _ := by simp

theorem F_attained (n k b : ℕ) :
    ∃ M : Example n → Fin (2^b), fourierEnergy k M = F n k b := by
  classical
  let f : (Example n → Fin (2^b)) → ℝ := fourierEnergy k
  have hb : 0 < 2^b := Nat.pow_pos (by decide)
  let m : Example n → Fin (2^b) := fun _ => ⟨0,hb⟩
  obtain ⟨M, _, hM⟩ : ∃ M ∈ univ, ∀ v ∈ univ, f v ≤ f M :=
    Finset.exists_max_image univ f ⟨m, mem_univ m⟩
  refine ⟨M, le_antisymm (le_csSup ⟨f M, ?_⟩ ⟨M, rfl⟩) (csSup_le ⟨f M, M, rfl⟩ ?_)⟩
  · rintro _ ⟨v, rfl⟩
    exact hM v (mem_univ v)
  · rintro _ ⟨v, rfl⟩
    exact hM v (mem_univ v)

theorem fourierEnergy_le_F (n k b : ℕ) (M : Example n → Fin (2^b)) :
    fourierEnergy k M ≤ F n k b := by
  have hb : BddAbove (Set.range (fourierEnergy k : (Example n → Fin (2^b)) → ℝ)) := by
    refine ⟨n.choose k, ?_⟩
    rintro _ ⟨M', rfl⟩
    exact fourierEnergy_le_card k M'
  exact le_csSup hb ⟨M, rfl⟩

theorem F_le_card (n k b : ℕ) : F n k b ≤ n.choose k := by
  obtain ⟨M, hM⟩ := F_attained n k b
  rw [← hM]
  exact fourierEnergy_le_card k M

/-- Injective relabeling leaves the null conditional energy unchanged. -/
theorem fourierEnergy_relabel {n : ℕ} {β γ : Type*}
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (k : ℕ) (M : Example n → β) (e : β ↪ γ) :
    fourierEnergy k (e ∘ M) = fourierEnergy k M := by
  unfold fourierEnergy
  apply sum_congr rfl
  intro S _
  rw [messageEnergy_input, messageEnergy_input]
  apply sum_congr rfl
  intro z _
  simp [messageMean, messageMoment, messageMass, Function.comp_def, e.injective.eq_iff]

theorem F_mono {n k b c : ℕ} (hbc : b ≤ c) : F n k b ≤ F n k c := by
  obtain ⟨M, hM⟩ := F_attained n k b
  let e : Fin (2^b) ↪ Fin (2^c) := ⟨Fin.castLE (Nat.pow_le_pow_right (by norm_num) hbc),
    Fin.castLE_injective _⟩
  rw [← hM, ← fourierEnergy_relabel k M e]
  exact fourierEnergy_le_F n k c (e ∘ M)

/-- A parity revealed by the encoder has energy exactly one. -/
theorem messageEnergy_eq_one_of_determined {n : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset (Fin n)) (M : Example n → β) (g : β → ℝ)
    (h : ∀ z, labeledWalsh S z = g (M z)) :
    messageEnergy (nullMass n) (labeledWalsh S) M = 1 := by
  rw [messageEnergy_input, ← nullMass_total n]
  apply sum_congr rfl
  intro z hz
  have hpos : 0 < messageMass (nullMass n) M (M z) := by
    have hmass : 0 < nullMass n z := by unfold nullMass; positivity
    exact hmass.trans_le (single_le_sum (fun y _ => nullMass_nonneg n y) (by simp))
  have hmean : messageMean (nullMass n) (labeledWalsh S) M (M z) = g (M z) := by
    apply (div_eq_iff hpos.ne').2
    unfold messageMoment messageMass
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    change nullMass n x * labeledWalsh S x = _
    rw [h x, (mem_filter.mp hx).2, mul_comm]
  rw [hmean, ← h z, labeledWalsh_sq, mul_one]

private theorem sign_of_labeledWalsh {n : ℕ} (S : Finset (Fin n)) (z : Example n) :
    sign (decide (labeledWalsh S z = -1)) = labeledWalsh S z := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp ((labeledWalsh_sq S z).trans
    (by norm_num : (1 : ℝ) = 1^2))) with hp | hn
  · simp only [hp, sign]
    norm_num
  · simp only [hn, decide_true, sign, ↓reduceIte]

theorem one_le_F {n k b : ℕ} (hk : k ≤ n) (hb : 1 ≤ b) : (1 : ℝ) ≤ F n k b := by
  obtain ⟨S, hS⟩ := secrets_nonempty hk
  let M : Example n → Bool := fun z => decide (labeledWalsh S z = -1)
  have hdet (z : Example n) : labeledWalsh S z = sign (M z) := (sign_of_labeledWalsh S z).symm
  have hpow : 2 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hb
  let ef : Bool ≃ Fin 2 := Fintype.equivFinOfCardEq Fintype.card_bool
  let e : Bool ↪ Fin (2^b) := ef.toEmbedding.trans ⟨Fin.castLE hpow, Fin.castLE_injective _⟩
  have hsone : messageEnergy (nullMass n) (labeledWalsh S) M = 1 :=
    messageEnergy_eq_one_of_determined S M sign hdet
  have hnonneg (T : Finset (Fin n)) : 0 ≤ messageEnergy (nullMass n) (labeledWalsh T) M :=
    sum_nonneg fun a _ => mul_nonneg (messageMass_nonneg (nullMass_nonneg n) M a) (sq_nonneg _)
  have hsM : messageEnergy (nullMass n) (labeledWalsh S) M ≤ fourierEnergy k M :=
    single_le_sum (fun T _ => hnonneg T) hS
  rw [hsone] at hsM
  exact hsM.trans ((fourierEnergy_relabel k M e).symm.le.trans (fourierEnergy_le_F n k b (e ∘ M)))

/-- A lossless encoder attains the full number of secrets at b >= n+1. -/
theorem F_eq_card_of_lossless {n k b : ℕ} (hb : n+1 ≤ b) : F n k b = n.choose k := by
  let e : Example n ≃ Fin (2^(n+1)) := Fintype.equivFinOfCardEq (by simp [Example, pow_succ])
  let M : Example n → Fin (2^b) :=
    Fin.castLE (Nat.pow_le_pow_right (by norm_num) hb) ∘ e
  have hM : Function.Injective M := (Fin.castLE_injective _).comp e.injective
  apply le_antisymm (F_le_card n k b)
  have he (S : Finset (Fin n)) : messageEnergy (nullMass n) (labeledWalsh S) M = 1 := by
    haveI : Nonempty (Example n) := ⟨fun _ => false, false⟩
    exact messageEnergy_eq_one_of_determined S M (labeledWalsh S ∘ Function.invFun M)
      (fun z => by rw [Function.comp_apply, Function.leftInverse_invFun hM z])
  calc
    (n.choose k : ℝ) = ∑ S ∈ secrets n k, (1 : ℝ) := by simp
    _ = fourierEnergy k M := by unfold fourierEnergy; simp_rw [he]
    _ ≤ F n k b := fourierEnergy_le_F n k b M

/-- Revealing the label and the signs on any coordinate set of size d
attains the contribution of all k-subsets of that coordinate set. -/
theorem coordinate_revelation {n k b : ℕ} (D : Finset (Fin n)) (hb : D.card+1 ≤ b) :
    (D.card.choose k : ℝ) ≤ F n k b := by
  classical
  let β := (↥D → Bool) × Bool
  let M : Example n → β := fun z => (fun i => z.1 i, z.2)
  have hcard : Fintype.card β = 2^(D.card+1) := by simp [β, pow_succ]
  let e : β ↪ Fin (2^b) := (Fintype.equivFinOfCardEq hcard).toEmbedding.trans
    ⟨Fin.castLE (Nat.pow_le_pow_right (by norm_num) hb), Fin.castLE_injective _⟩
  have hsub : D.powersetCard k ⊆ secrets n k := by
    intro S hS
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hS).2⟩
  have hh (S : Finset (Fin n)) (hS : S ∈ D.powersetCard k) :
      messageEnergy (nullMass n) (labeledWalsh S) M = 1 := by
    let g : β → ℝ := fun y => sign y.2 * ∏ i ∈ S.attach,
      sign (y.1 ⟨i, (mem_powersetCard.mp hS).1 i.2⟩)
    apply messageEnergy_eq_one_of_determined S M g
    intro z
    unfold labeledWalsh walsh g M
    congr 1
    exact (Finset.prod_attach S (f := fun i => sign (z.1 i))).symm
  calc
    (D.card.choose k : ℝ) = ∑ S ∈ D.powersetCard k, (1 : ℝ) := by simp [card_powersetCard]
    _ = ∑ S ∈ D.powersetCard k, messageEnergy (nullMass n) (labeledWalsh S) M :=
      sum_congr rfl fun S hS => (hh S hS).symm
    _ ≤ fourierEnergy k M := sum_le_sum_of_subset_of_nonneg hsub
      (fun S _ _ => sum_nonneg fun a _ =>
        mul_nonneg (messageMass_nonneg (nullMass_nonneg n) M a) (sq_nonneg _))
    _ = fourierEnergy k (e ∘ M) := (fourierEnergy_relabel k M e).symm
    _ ≤ F n k b := fourierEnergy_le_F n k b (e ∘ M)

/-- Proposition 1(3), with the printed truncation at dimension n. -/
theorem coordinate_revelation_bound {n k b : ℕ} (hb : 1 ≤ b) :
    ((min (b-1) n).choose k : ℝ) ≤ F n k b := by
  have h : min (b-1) n ≤ (univ : Finset (Fin n)).card := by simp
  obtain ⟨D, _, hD⟩ := exists_subset_card_eq h
  rw [← hD]
  apply coordinate_revelation D
  rw [hD]
  omega

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
