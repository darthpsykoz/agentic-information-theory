import InfoTheory.PaperProofs.RenewalCtwRedundancySupport.CountCode

/-! Histogram fibres for words over the countable alphabet. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.EnvelopeUniversalRedundancy

/-- The number of occurrences of a letter in the original fixed-length word. -/
def envelopeWordCounts {n : ℕ} (x : Fin n → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i => x i = j).card

theorem envelopeWordCounts_ne_zero {n : ℕ} (x : Fin n → ℕ) (i : Fin n) :
    envelopeWordCounts x (x i) ≠ 0 := by
  unfold envelopeWordCounts
  exact Finset.card_ne_zero.mpr ⟨i, by simp⟩

/-- A fixed-length histogram over the countable alphabet has the exact
multinomial fibre size on any finite set containing its support. -/
theorem envelopeCountFiber_card {n : ℕ} (A : Finset ℕ) (y : ℕ → ℕ)
    (hA : ∀ j ∉ A, y j = 0) (hN : ∑ j ∈ A, y j = n) :
    Nat.card {x : Fin n → ℕ // envelopeWordCounts x = y} = Nat.multinomial A y := by
  classical
  let α := ↥A
  have hle (i : α) : y i ≤ n := by
    rw [← hN]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) i.property
  let k (i : α) : Fin (n+1) := ⟨y i, Nat.lt_succ_of_le (hle i)⟩
  have hsum : ∑ i : α, (k i : ℕ) = n := by
    change (∑ i : α, y i) = n
    rwa [Finset.sum_coe_sort]
  let univFiber := (Finset.univ.filter fun x : Fin n → α =>
    RenewalCtwRedundancy.histogram x = k)
  let lift (x : {x : Fin n → ℕ // envelopeWordCounts x = y}) (i : Fin n) : α :=
    ⟨x.val i, by
      by_contra h
      apply envelopeWordCounts_ne_zero x.val i
      rw [x.property, hA _ h]⟩
  have hlift (x : {x : Fin n → ℕ // envelopeWordCounts x = y}) :
      RenewalCtwRedundancy.histogram (lift x) = k := by
    funext a
    apply Fin.ext
    change (Finset.univ.filter fun i => lift x i = a).card = y a
    have hx := congrFun x.property a
    unfold envelopeWordCounts at hx
    convert hx using 2
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Subtype.ext_iff
  have hforget (x : Fin n → α) (hx : RenewalCtwRedundancy.histogram x = k) :
      envelopeWordCounts (fun i => (x i : ℕ)) = y := by
    funext j
    by_cases hj : j ∈ A
    · have h := congrArg Fin.val (congrFun hx (⟨j,hj⟩ : α))
      change (Finset.univ.filter fun i => x i = (⟨j,hj⟩ : α)).card = y j at h
      unfold envelopeWordCounts
      convert h using 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    · rw [hA j hj, envelopeWordCounts, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      exact fun he => hj (he ▸ (x i).property)
  let e : {x : Fin n → ℕ // envelopeWordCounts x = y} ≃ ↥univFiber :=
    { toFun := fun x => ⟨lift x, by simp [univFiber, hlift x]⟩
      invFun := fun x => ⟨fun i => x.val i, hforget _ (Finset.mem_filter.mp x.property).2⟩
      left_inv := fun x => by apply Subtype.ext; rfl
      right_inv := fun x => by apply Subtype.ext; funext i; apply Subtype.ext; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [show univFiber = (Finset.univ.filter fun x : Fin n → α =>
    RenewalCtwRedundancy.histogram x = k) from rfl, RenewalCtwRedundancy.histogram_fiber_card k hsum]
  unfold Nat.multinomial
  change (∑ i : α, y i).factorial / (∏ i : α, (y i).factorial) =
    (∑ i ∈ A, y i).factorial / (∏ i ∈ A, (y i).factorial)
  rw [Finset.sum_coe_sort A y, Finset.prod_coe_sort A (fun i => (y i).factorial)]

/-- Group a word product by its actual finite histogram. -/
theorem envelopeWordCounts_prod {R : Type*} [CommMonoid R] {n : ℕ}
    (x : Fin n → ℕ) (A : Finset ℕ) (hA : ∀ i, x i ∈ A) (p : ℕ → R) :
    (∏ j ∈ A, p j ^ envelopeWordCounts x j) = ∏ i, p (x i) := by
  simp only [envelopeWordCounts, ← Finset.prod_const]
  exact Finset.prod_fiberwise_of_maps_to' (fun i _ => hA i) p

/-- Equal histograms give equal product masses, even on the countable alphabet. -/
theorem wordProd_eq_of_envelopeWordCounts_eq {R : Type*} [CommMonoid R] {n : ℕ}
    {x y : Fin n → ℕ} (h : envelopeWordCounts x = envelopeWordCounts y) (p : ℕ → R) :
    (∏ i, p (x i)) = ∏ i, p (y i) := by
  let A := Finset.univ.image x ∪ Finset.univ.image y
  have hx (i : Fin n) : x i ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hy (i : Fin n) : y i ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [← envelopeWordCounts_prod x A hx, ← envelopeWordCounts_prod y A hy, h]

open Lean in
run_cmd do
  for result in #[``envelopeWordCounts, ``envelopeWordCounts_ne_zero, ``envelopeCountFiber_card,
      ``envelopeWordCounts_prod, ``wordProd_eq_of_envelopeWordCounts_eq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EnvelopeUniversalRedundancy
