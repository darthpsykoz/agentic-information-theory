import InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength

/-!
# Zero-error binary adder MAC: the exact optimum at blocklength three

`M(n)` is the largest product `|A|·|B|` of a uniquely decodable pair of length `n`.

* `card_mul_le_fourteen`: every uniquely decodable pair of length `3` has `|A|·|B| ≤ 14`.
  The proof reduces to three exhaustive kernel checks (`decide +kernel`) on subsets of
  `{0,…,7}`, namely that no pair of sizes `(2,8)`, `(3,5)` or `(4,4)` is uniquely decodable.
  Unique decodability passes to subsets and is symmetric in the two users, so every pair with
  `|A|·|B| ≥ 15` contains one of these.
* `exists_card_mul_eq_fourteen`: the pair `({000,111}, {0,1}³ ∖ {111})` attains `14`.
  Hence `M(3) = 14`.
* `not_attainedAt_three`: since `14^6 < 240^3`, the capacity is not attained at `n = 3`.
* `attaining_length_ge_four`: `Statement` forces attainment at some length `n ≥ 4`. This is
  unconditional.
* `attaining_length_ge_six_of_weak_bounds`: the attaining length is at least `6` if
  `M(4) ≤ 38` and `M(5) ≤ 96`. These thresholds are the largest the Lean-certified lower
  bound `log₂ 240 / 6` allows: `38^6 < 240^4 < 39^6` and `96^6 < 240^5 < 97^6`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree

open InfoTheory InfoTheory.PaperProofs.ZeroErrorMacAdderSmallLength

/-- Base-three value of the three-bit word with binary value `k` (bit `0` least significant). -/
def tern (k : ℕ) : ℕ := k % 2 + 3 * (k / 2 % 2) + 9 * (k / 4 % 2)

/-- Unique decodability for words encoded as natural numbers in `{0,…,7}`. -/
def UDn (S T : Finset ℕ) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S, ∀ t₁ ∈ T, ∀ t₂ ∈ T,
    tern s₁ + tern t₁ = tern s₂ + tern t₂ → s₁ = s₂ ∧ t₁ = t₂

instance (S T : Finset ℕ) : Decidable (UDn S T) := by unfold UDn; infer_instance

theorem UDn.mono {S T S' T' : Finset ℕ} (h : UDn S T) (hS : S' ⊆ S) (hT : T' ⊆ T) :
    UDn S' T' := fun s₁ h₁ s₂ h₂ t₁ h₃ t₂ h₄ he => h s₁ (hS h₁) s₂ (hS h₂) t₁ (hT h₃) t₂ (hT h₄) he

theorem UDn.symm {S T : Finset ℕ} (h : UDn S T) : UDn T S := by
  intro t₁ h₁ t₂ h₂ s₁ h₃ s₂ h₄ he
  have := h s₁ h₃ s₂ h₄ t₁ h₁ t₂ h₂ (by omega)
  exact ⟨this.2, this.1⟩

/-- No pair of sizes `(2, 8)` is uniquely decodable. -/
theorem core28 : ∀ S ∈ (Finset.range 8).powersetCard 2, ¬ UDn S (Finset.range 8) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- No pair of sizes `(3, 5)` is uniquely decodable (exhaustive, `56 · 56` pairs). -/
theorem core35 : ∀ S ∈ (Finset.range 8).powersetCard 3,
    ∀ T ∈ (Finset.range 8).powersetCard 5, ¬ UDn S T := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- No pair of sizes `(4, 4)` is uniquely decodable (exhaustive, `70 · 70` pairs). -/
theorem core44 : ∀ S ∈ (Finset.range 8).powersetCard 4,
    ∀ T ∈ (Finset.range 8).powersetCard 4, ¬ UDn S T := by
  decide +kernel

/-- The combinatorial bound on encoded words, assuming `|S| ≤ |T|`. -/
theorem core_le_of_card_le {S T : Finset ℕ} (hS : S ⊆ Finset.range 8)
    (hT : T ⊆ Finset.range 8) (h : UDn S T) (hle : S.card ≤ T.card) :
    S.card * T.card ≤ 14 := by
  have hT8 : T.card ≤ 8 := by simpa using Finset.card_le_card hT
  by_contra hcon
  rw [Nat.not_le] at hcon
  rcases Nat.lt_or_ge S.card 2 with h2 | h2
  · interval_cases hc : S.card <;> omega
  rcases Nat.lt_or_ge S.card 3 with h3 | h3
  · -- `|S| = 2`, so `T` is everything.
    have hc : S.card = 2 := by omega
    have hT8' : 8 ≤ T.card := by rw [hc] at hcon; omega
    have hTe : T = Finset.range 8 :=
      Finset.eq_of_subset_of_card_le hT (by simp; omega)
    subst hTe
    exact core28 S (Finset.mem_powersetCard.2 ⟨hS, hc⟩) h
  rcases Nat.lt_or_ge S.card 4 with h4 | h4
  · -- `|S| = 3`, so `|T| ≥ 5`.
    have hc : S.card = 3 := by omega
    have hT5 : 5 ≤ T.card := by rw [hc] at hcon; omega
    obtain ⟨T', hT', hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := 5) (by omega)
    exact core35 S (Finset.mem_powersetCard.2 ⟨hS, hc⟩) T'
      (Finset.mem_powersetCard.2 ⟨hT'.trans hT, hT'c⟩) (h.mono subset_rfl hT')
  · obtain ⟨S', hS', hS'c⟩ := Finset.exists_subset_card_eq (s := S) (n := 4) h4
    obtain ⟨T', hT', hT'c⟩ := Finset.exists_subset_card_eq (s := T) (n := 4) (by omega)
    exact core44 S' (Finset.mem_powersetCard.2 ⟨hS'.trans hS, hS'c⟩) T'
      (Finset.mem_powersetCard.2 ⟨hT'.trans hT, hT'c⟩) (h.mono hS' hT')

theorem core_le {S T : Finset ℕ} (hS : S ⊆ Finset.range 8) (hT : T ⊆ Finset.range 8)
    (h : UDn S T) : S.card * T.card ≤ 14 := by
  rcases le_total S.card T.card with hle | hle
  · exact core_le_of_card_le hS hT h hle
  · rw [Nat.mul_comm]; exact core_le_of_card_le hT hS h.symm hle

/-- Binary value of a three-bit word. -/
def code3 (a : Fin 3 → Fin 2) : ℕ := (a 0).val + 2 * (a 1).val + 4 * (a 2).val

theorem code3_lt (a : Fin 3 → Fin 2) : code3 a < 8 := by
  have h0 := (a 0).isLt; have h1 := (a 1).isLt; have h2 := (a 2).isLt
  unfold code3; omega

theorem tern_code3 (a : Fin 3 → Fin 2) :
    tern (code3 a) = (a 0).val + 3 * (a 1).val + 9 * (a 2).val := by
  have h0 := (a 0).isLt; have h1 := (a 1).isLt; have h2 := (a 2).isLt
  unfold tern code3; omega

theorem code3_injective : Function.Injective code3 := by
  intro a b h
  have h0 := (a 0).isLt; have h1 := (a 1).isLt; have h2 := (a 2).isLt
  have g0 := (b 0).isLt; have g1 := (b 1).isLt; have g2 := (b 2).isLt
  unfold code3 at h
  funext i
  fin_cases i <;> apply Fin.ext <;> simp <;> omega

/-- Equal base-three sums give equal coordinatewise sums: the coordinate sums are base-three
digits in `{0,1,2}`. -/
theorem coord_of_tern (a₁ a₂ b₁ b₂ : Fin 3 → Fin 2)
    (h : tern (code3 a₁) + tern (code3 b₁) = tern (code3 a₂) + tern (code3 b₂)) :
    ∀ i : Fin 3, (a₁ i).1 + (b₁ i).1 = (a₂ i).1 + (b₂ i).1 := by
  rw [tern_code3, tern_code3, tern_code3, tern_code3] at h
  have := (a₁ 0).isLt; have := (a₁ 1).isLt; have := (a₁ 2).isLt
  have := (a₂ 0).isLt; have := (a₂ 1).isLt; have := (a₂ 2).isLt
  have := (b₁ 0).isLt; have := (b₁ 1).isLt; have := (b₁ 2).isLt
  have := (b₂ 0).isLt; have := (b₂ 1).isLt; have := (b₂ 2).isLt
  intro i
  fin_cases i <;> simp <;> omega

theorem udn_of_isAdderMACCode {A B : Finset (Fin 3 → Fin 2)} (h : IsAdderMACCode 3 A B) :
    UDn (A.image code3) (B.image code3) := by
  intro s₁ h₁ s₂ h₂ t₁ h₃ t₂ h₄ he
  obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.1 h₁
  obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.1 h₂
  obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.1 h₃
  obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.1 h₄
  obtain ⟨e₁, e₂⟩ := h a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ (coord_of_tern a₁ a₂ b₁ b₂ he)
  exact ⟨congrArg code3 e₁, congrArg code3 e₂⟩

theorem image_code3_subset (A : Finset (Fin 3 → Fin 2)) : A.image code3 ⊆ Finset.range 8 := by
  intro s hs
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hs
  exact Finset.mem_range.2 (code3_lt a)

/-- **`M(3) ≤ 14`.** Every uniquely decodable pair of length `3` has `|A|·|B| ≤ 14`. -/
theorem card_mul_le_fourteen (A B : Finset (Fin 3 → Fin 2)) (h : IsAdderMACCode 3 A B) :
    A.card * B.card ≤ 14 := by
  have hb := core_le (image_code3_subset A) (image_code3_subset B) (udn_of_isAdderMACCode h)
  rwa [Finset.card_image_of_injective _ code3_injective,
    Finset.card_image_of_injective _ code3_injective] at hb

/-- **`M(3) ≥ 14`.** The pair `({000, 111}, {0,1}³ ∖ {111})` is uniquely decodable. -/
theorem exists_card_mul_eq_fourteen :
    ∃ A B : Finset (Fin 3 → Fin 2), IsAdderMACCode 3 A B ∧ A.card * B.card = 14 := by
  refine ⟨{![0, 0, 0], ![1, 1, 1]},
    {![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 1]},
    ?_, by decide⟩
  unfold IsAdderMACCode
  decide +kernel

/-- The capacity is not attained at blocklength `3` (`M(3) = 14`, `14^6 < 240^3`). -/
theorem not_attainedAt_three : ¬ AttainedAt 3 :=
  not_attainedAt_of_card_bound (by norm_num) card_mul_le_fourteen (by norm_num)

/-- **Unconditional.** `Statement` forces attainment at some blocklength `n ≥ 4`. -/
theorem attaining_length_ge_four (hS : InfoTheory.Problems.ZeroErrorMacAdder.Statement) :
    ∃ n, 4 ≤ n ∧ AttainedAt n := by
  obtain ⟨n, hn3, hAt⟩ := attaining_length_ge_three hS
  refine ⟨n, ?_, hAt⟩
  by_contra hlt
  have : n = 3 := by omega
  subst this
  exact not_attainedAt_three hAt

/-- Conditional on `M(4) ≤ 38` and `M(5) ≤ 96`, `Statement` forces attainment at some
blocklength `n ≥ 6`. These are the weakest integer hypotheses that the certified bound
`log₂ 240 / 6 ≤ C` can use. -/
theorem attaining_length_ge_six_of_weak_bounds
    (h4 : ∀ A B : Finset (Fin 4 → Fin 2), IsAdderMACCode 4 A B → A.card * B.card ≤ 38)
    (h5 : ∀ A B : Finset (Fin 5 → Fin 2), IsAdderMACCode 5 A B → A.card * B.card ≤ 96)
    (hS : InfoTheory.Problems.ZeroErrorMacAdder.Statement) :
    ∃ n, 6 ≤ n ∧ AttainedAt n := by
  obtain ⟨n, hn4, hAt⟩ := attaining_length_ge_four hS
  refine ⟨n, ?_, hAt⟩
  by_contra hlt
  interval_cases n
  · exact not_attainedAt_of_card_bound (by norm_num) h4 (by norm_num) hAt
  · exact not_attainedAt_of_card_bound (by norm_num) h5 (by norm_num) hAt

/-- The thresholds `38` and `96` cannot be raised with the bound `log₂ 240 / 6` alone. -/
theorem thresholds_sharp : 240 ^ 4 < 39 ^ 6 ∧ 240 ^ 5 < 97 ^ 6 := by norm_num

run_cmd do
  for result in [
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.core28,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.core35,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.core44,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.core_le,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.coord_of_tern,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.card_mul_le_fourteen,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.exists_card_mul_eq_fourteen,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.not_attainedAt_three,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.attaining_length_ge_four,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.attaining_length_ge_six_of_weak_bounds,
      ``InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree.thresholds_sharp] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroErrorMacAdderLengthThree
