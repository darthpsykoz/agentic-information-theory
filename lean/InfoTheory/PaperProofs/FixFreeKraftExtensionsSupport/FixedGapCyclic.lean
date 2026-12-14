import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.FixedGapExtension
import InfoTheory.PaperProofs.FixFreeKraftExtensionsSupport.CyclicThresholds

/-! The half-Kraft fixed-gap theorem instantiated with cyclic window labels. -/

namespace InfoTheory.PaperProofs.FixFreeKraftExtensions

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

private theorem cyclic_window_tests {d : ℕ} (h l : ℕ) (hl : 1 ≤ l) (hdl : d + l ≤ h)
    (t : ℚ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∃ T : Finset (Word α h), t ≤ density T ∧
      density T ≤ t + (h : ℚ) / (Fintype.card α : ℚ) ^ l ∧
      density T - density (jointWindowTests d T) ≤ ((d + l - 1 : ℕ) : ℚ) / h := by
  rcases ht.eq_or_lt with ht₀ | ht₀
  · subst t
    have h₀ : density (∅ : Finset (Word α h)) = 0 := by simp [density]
    refine ⟨∅, by rw [h₀], ?_, ?_⟩
    · rw [h₀, zero_add]
      positivity
    · rw [h₀]
      have hnonneg := density_nonneg (jointWindowTests d (∅ : Finset (Word α h)))
      exact (sub_nonpos.mpr hnonneg).trans (by positivity)
  · letI : NeZero h := ⟨by omega⟩
    let label := cyclicWordLabel (α := α) (h := h) l
    obtain ⟨z, hLower, hUpper⟩ := exists_windowThreshold label ht₀ ht₁
      (density_cyclicWordLabel_atom (α := α) (h := h) (l := l) (by omega))
    exact ⟨windowThreshold label z, hLower, hUpper,
      cyclic_threshold_deficit (α := α) (h := h) (d := d) (l := l) hl hdl z⟩

/-- Proposition 1's exact shifted-window shadow bound with the manuscript's loss term. -/
theorem cyclic_shifted_window_bound {C : List (List α)} {m k d h l r : ℕ}
    (hC : IsBifix C) (hCm : ∀ c ∈ C, c.length ≤ m)
    (hl : 1 ≤ l) (hdl : d + l ≤ h) (hfit : 2 * m + 2 * d + h ≤ k)
    (hr : (r : ℚ) / (Fintype.card α : ℚ)^k ≤ (1 - kraft C)^2) :
    let A := allowedLeft C m
    let B := allowedRight C m
    let u := 1 - kraft C
    let a := (r : ℚ) / (Fintype.card α : ℚ)^k
    let Δ := (u - density (transitionPair d A)) * (u - density (transitionPair d B))
    ∃ D : Finset (Word α k), D ⊆ endBlocks (by omega : m ≤ k) (by omega : m ≤ k) A B ∧
      D.card = r ∧
      density (endBlocks (by omega : m ≤ k + d) (by omega : m ≤ k + d) A B \
        residual (by omega : m ≤ k) (by omega : k ≤ k + d) A B D) ≤
        a - Δ * a / u ^ 2 + u ^ 2 *
          ((h : ℚ) / (Fintype.card α : ℚ)^l + ((d + l - 1 : ℕ) : ℚ) / h) := by
  let u := 1 - kraft C
  let a := (r : ℚ) / (Fintype.card α : ℚ)^k
  have hA : density (allowedLeft C m) = u := density_allowedLeft hC hCm
  have hu₀ : 0 ≤ u := by rw [← hA]; exact density_nonneg _
  by_cases hu : 0 < u
  · have ha : 0 ≤ a := by dsimp [a]; positivity
    have hFit : a / u ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hu)).mpr hr
    obtain ⟨T,hT₀,hT₁,hT₂⟩ := cyclic_window_tests (α := α) (d := d) h l hl hdl
      (a / u ^ 2) (div_nonneg ha (sq_nonneg u)) hFit
    exact exists_selection_of_windowTrial hC hCm hfit hu T _ _ (by positivity) (by positivity)
      ⟨hT₀,hT₁⟩ hT₂
  · have huz : u = 0 := le_antisymm (le_of_not_gt hu) hu₀
    change a ≤ u ^ 2 at hr
    have hr₀ : r = 0 := by
      rw [huz, zero_pow (by decide)] at hr
      change (r : ℚ) / (Fintype.card α : ℚ)^k ≤ 0 at hr
      rw [div_le_iff₀ (by positivity)] at hr
      norm_num at hr
      omega
    subst r
    dsimp only
    refine ⟨∅, empty_subset _, card_empty, ?_⟩
    have hres :
        residual (by omega : m ≤ k) (by omega : k ≤ k+d) (allowedLeft C m) (allowedRight C m)
          (∅ : Finset (Word α k)) =
        endBlocks (by omega : m ≤ k+d) (by omega : m ≤ k+d) (allowedLeft C m) (allowedRight C m) := by
      ext w
      simp [mem_residual]
    rw [hres, sdiff_self]
    simp [density, show 1 - kraft C = 0 from huz]

/-- Theorem 4(a), with a threshold uniform over all codes of the stated lengths. -/
theorem extendsBy_fixedGap_offCritical {m d : ℕ} (hq : 2 ≤ Fintype.card α)
    (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∃ k₀ : ℕ, ∀ C : List (List α), IsBifix C → (∀ w ∈ C, w.length ≤ m) →
      kraft C ≠ 1 / 2 →
      ∀ k ≥ k₀, ∀ r s : ℕ, kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
        (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4 →
        ExtendsBy C k (k + d) r s :=
  extendsBy_fixedGap_offCritical_of_windowTests hq hm hd (cyclic_window_tests (α := α))

/-- On odd alphabets the fixed-gap result is unconditional. -/
theorem extendsBy_fixedGap_of_odd_card {m d : ℕ} (hq : 2 ≤ Fintype.card α)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hOdd : Odd (Fintype.card α)) :
    ∃ k₀ : ℕ, ∀ C : List (List α), IsBifix C → (∀ w ∈ C, w.length ≤ m) →
      ∀ k ≥ k₀, ∀ r s : ℕ, kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
        (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4 →
        ExtendsBy C k (k + d) r s := by
  obtain ⟨k₀, h⟩ := extendsBy_fixedGap_offCritical hq hm hd
  exact ⟨k₀, fun C hC hCm => h C hC hCm (kraft_ne_half_of_odd_card hC hCm hOdd)⟩

/-- At a fixed alphabet size, old maximum length and gap, the half-Kraft favorable-end
construction has a uniform lower threshold on the first new length. -/
theorem extendsBy_fixedGap_of_half_kraft {m d : ℕ} (hq : 2 ≤ Fintype.card α)
    (hm : 1 ≤ m) (hd : 1 ≤ d) :
    ∃ k₀ : ℕ, ∀ C : List (List α), IsBifix C → (∀ w ∈ C, w.length ≤ m) →
      kraft C = 1 / 2 →
      (∃ x ∈ allowedLeft C m, ∃ y ∈ allowedRight C m,
        (allowedPrepends d (allowedLeft C m) x).card +
          (allowedAppends d (allowedRight C m) y).card ≤ Fintype.card α ^ d) →
      ∀ k ≥ k₀, ∀ r s : ℕ, kraft C + (r : ℚ) / (Fintype.card α : ℚ) ^ k +
        (s : ℚ) / (Fintype.card α : ℚ) ^ (k + d) ≤ 3 / 4 →
        ExtendsBy C k (k + d) r s := by
  apply extendsBy_fixedGap_of_windowTests hq hm hd
  exact fun h l hl hdl t ht ht₁ => cyclic_window_tests (α := α) h l hl hdl t ht.le ht₁

open Lean Elab Command in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for result in [``extendsBy_fixedGap_of_half_kraft, ``cyclic_shifted_window_bound,
      ``extendsBy_fixedGap_offCritical, ``extendsBy_fixedGap_of_odd_card] do
    for dependency in ← collectAxioms result do
      unless allowed.contains dependency do
        throwError "{result} depends on nonstandard axiom {dependency}"

end InfoTheory.PaperProofs.FixFreeKraftExtensions
