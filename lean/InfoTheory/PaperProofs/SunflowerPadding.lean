import Mathlib

/-!
# Sunflowers: the uniform bound implies the bound for sets of size at most `k`

The sunflower conjecture is often stated, and was claimed in Lean (OpenAI, `openai/math`,
`ComparatorChallenges/Sunflower.lean`, theorem `OAI.Combinatorics.Sunflower.erdosRadoSunflower`),
in its *uniform* form: there is a base `C` such that any family of more than `C ^ k`
distinct `k`-element sets contains an `r`-sunflower.  The Erdős–Rado formulation bounds
`f(k, r)`, the least size forcing an `r`-sunflower among distinct sets of size *at most* `k`.

This file proves, with no axioms beyond the standard three, the padding reduction that turns
the first into the second:

* `UniformSunflowerBound r` is the conclusion of the OpenAI challenge theorem, spelled out
  verbatim for one petal count `r` (same quantifier order, `open scoped Classical`).
* `AtMostSunflowerBound r` says `f(k, r) ≤ C ^ k` for every `k ≥ 1`: every family of at least
  `C ^ k` distinct sets of size at most `k` contains an `r`-sunflower.
* `atMost_of_uniform` : `UniformSunflowerBound r → AtMostSunflowerBound r`, with base `C + 1`.
* `atMost_of_uniform_all` : the same for all `r ≥ 3` simultaneously, i.e. the OpenAI challenge
  statement implies the Erdős–Rado sunflower conjecture in the `f(k, r) ≤ C_r ^ k` form.

Padding: a set `A` with `|A| ≤ k` becomes `inl '' A ∪ {inr (A, i) : i < k - |A|}` in the
ground type `α ⊕ (Finset α × ℕ)`.  Padding is injective, has size exactly `k`, and
`inl a ∈ pad A ↔ a ∈ A`, which is all that is needed to pull a sunflower back.
-/

open scoped Classical

namespace InfoTheory.PaperProofs.SunflowerPadding

open Finset

universe u

/-- `F` contains an `r`-sunflower: `r` distinct members with a common pairwise intersection. -/
def HasSunflower {α : Type u} (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-- The uniform bound, verbatim the conclusion of the OpenAI challenge theorem for `r`. -/
def UniformSunflowerBound (r : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ) (α : Type u) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card = k) → C ^ k < F.card →
    ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset α, ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K

/-- The Erdős–Rado form `f(k, r) ≤ C ^ k` (`k ≥ 1`), for sets of size at most `k`. -/
def AtMostSunflowerBound (r : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (α : Type u) (F : Finset (Finset α)),
    (∀ A ∈ F, A.card ≤ k) → C ^ k ≤ F.card → HasSunflower r F

/-- Padding of `A` to `k` elements with points private to `A`. -/
noncomputable def pad {α : Type u} (k : ℕ) (A : Finset α) : Finset (α ⊕ (Finset α × ℕ)) :=
  A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (range (k - A.card)).map ⟨fun i => Sum.inr (A, i), fun i j h => by
      simpa using h⟩

theorem inl_mem_pad {α : Type u} (k : ℕ) (A : Finset α) (a : α) :
    (Sum.inl a : α ⊕ (Finset α × ℕ)) ∈ pad k A ↔ a ∈ A := by
  simp [pad]

theorem pad_injective {α : Type u} (k : ℕ) : Function.Injective (pad (α := α) k) := by
  intro A B h
  ext a
  rw [← inl_mem_pad k A a, ← inl_mem_pad k B a, h]

theorem card_pad {α : Type u} {k : ℕ} {A : Finset α} (hA : A.card ≤ k) :
    (pad k A).card = k := by
  unfold pad
  rw [card_union_of_disjoint]
  · simp only [card_map, card_range]
    omega
  · rw [disjoint_left]
    intro x hx hx'
    simp only [mem_map, Function.Embedding.coeFn_mk, mem_range] at hx hx'
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨i, -, hi⟩ := hx'
    cases hi

/-- Pulling a sunflower of the padded family back to the original family. -/
theorem hasSunflower_of_pad {α : Type u} (r k : ℕ) (F : Finset (Finset α))
    (h : ∃ G ⊆ F.image (pad k), G.card = r ∧ ∃ K : Finset (α ⊕ (Finset α × ℕ)),
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) :
    HasSunflower r F := by
  obtain ⟨G', hG'F, hG'card, K', hK'⟩ := h
  refine ⟨F.filter (fun A => pad k A ∈ G'), filter_subset _ _, ?_,
    K'.preimage Sum.inl Sum.inl_injective.injOn, ?_⟩
  · have himage : (F.filter (fun A => pad k A ∈ G')).image (pad k) = G' := by
      ext X
      simp only [mem_image, mem_filter]
      constructor
      · rintro ⟨A, ⟨-, hA⟩, rfl⟩
        exact hA
      · intro hX
        obtain ⟨A, hAF, rfl⟩ := mem_image.mp (hG'F hX)
        exact ⟨A, ⟨hAF, hX⟩, rfl⟩
    rw [← hG'card]
    conv_rhs => rw [← himage]
    rw [card_image_of_injective _ (pad_injective k)]
  · intro A hA B hB hAB
    rw [mem_filter] at hA hB
    have hpad : pad k A ∩ pad k B = K' :=
      hK' _ hA.2 _ hB.2 (fun h => hAB (pad_injective k h))
    ext a
    rw [mem_preimage, ← hpad, mem_inter, mem_inter, inl_mem_pad, inl_mem_pad]

/-- The uniform bound with base `C` gives `f(k, r) ≤ (C + 1) ^ k` for all `k ≥ 1`. -/
theorem atMost_of_uniform (r : ℕ) (h : UniformSunflowerBound.{u} r) :
    AtMostSunflowerBound.{u} r := by
  obtain ⟨C, hC, hunif⟩ := h
  refine ⟨C + 1, by omega, fun k hk α F hF hcard => ?_⟩
  have hunifF : ∀ X ∈ F.image (pad k), X.card = k := by
    intro X hX
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    exact card_pad (hF A hA)
  have hcardF : C ^ k < (F.image (pad k)).card := by
    rw [card_image_of_injective _ (pad_injective k)]
    have hlt : C ^ k < (C + 1) ^ k :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self C) (by omega)
    omega
  obtain ⟨G, hG, hGc, K, hK⟩ := hunif k (α ⊕ (Finset α × ℕ)) (F.image (pad k)) hunifF hcardF
  refine hasSunflower_of_pad r k F ⟨G, hG, hGc, K, fun A hA B hB hAB => ?_⟩
  convert hK A hA B hB hAB

/-- The uniform statement for every `r ≥ 3` (the shape of the OpenAI challenge theorem)
implies the Erdős–Rado sunflower conjecture in the form `f(k, r) ≤ C_r ^ k`, `k ≥ 1`. -/
theorem atMost_of_uniform_all (h : ∀ r : ℕ, 3 ≤ r → UniformSunflowerBound.{u} r) :
    ∀ r : ℕ, 3 ≤ r → AtMostSunflowerBound.{u} r :=
  fun r hr => atMost_of_uniform r (h r hr)

end InfoTheory.PaperProofs.SunflowerPadding

run_cmd do
  for result in #[``InfoTheory.PaperProofs.SunflowerPadding.inl_mem_pad,
      ``InfoTheory.PaperProofs.SunflowerPadding.pad_injective,
      ``InfoTheory.PaperProofs.SunflowerPadding.card_pad,
      ``InfoTheory.PaperProofs.SunflowerPadding.hasSunflower_of_pad,
      ``InfoTheory.PaperProofs.SunflowerPadding.atMost_of_uniform,
      ``InfoTheory.PaperProofs.SunflowerPadding.atMost_of_uniform_all] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
