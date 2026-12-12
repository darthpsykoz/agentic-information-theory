import InfoTheory.Known.Certificates.IndexCodingSingleLetter

/-!
# MAIS lower bound and directed-cycle value for the index coding broadcast rate

Companion to
`attempts/index-coding-single-letter/2026-12-12-claude-opus-5-5-colocated-bottleneck-reduction.md`.

All statements are about the exact Core quantity `indexCodingBroadcastRate`.

* `card_le_beta_of_acyclic` — the maximum-acyclic-induced-subgraph (MAIS) bound of
  Bar-Yossef–Birk–Jayram–Kol: if `S` admits a ranking such that every side-information arc
  inside `S` goes to a vertex of strictly smaller rank (i.e. `G[S]` is acyclic), then
  `|S| ≤ β(G)`.
* `beta_eq_n_of_acyclic` — acyclic side-information graphs have `β = n`.
* `beta_cycle` — the directed cycle `i → i+1 (mod m+2)` has `β = m+1 = n-1`
  (a non-perfect, non-trivial regression value).
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.IndexCodingMAIS

open InfoTheory InfoTheory.Known.Certificates.IndexCodingSingleLetter

/-- Extend an assignment on `S` by `false` outside `S`. -/
def extend {n t : ℕ} (S : Finset (Fin n)) (y : S → Fin t → Bool) : Fin n → Fin t → Bool :=
  fun j => if h : j ∈ S then y ⟨j, h⟩ else fun _ => false

/-- **MAIS bound.** If `G[S]` is acyclic (witnessed by a rank function decreasing along arcs),
then `|S| ≤ β(G)`. -/
theorem card_le_beta_of_acyclic {n : ℕ} (inst : IndexCodingInstance n) (S : Finset (Fin n))
    (rank : Fin n → ℕ)
    (hrank : ∀ i ∈ S, ∀ j ∈ S, inst.sideInfo i j → rank j < rank i) :
    (S.card : ℝ) ≤ indexCodingBroadcastRate inst := by
  refine le_csInf (betaSet_nonempty inst) ?_
  rintro r ⟨t, M, ht, hM, enc, dec, hside, hdec, rfl⟩
  let φ : (S → Fin t → Bool) → Fin M := fun y => enc (extend S y)
  have hφ : Function.Injective φ := by
    intro y y' hyy
    by_contra hne
    -- the difference set inside `S`
    let D : Finset (Fin n) := S.filter fun j => extend S y j ≠ extend S y' j
    have hD : D.Nonempty := by
      by_contra hDe
      rw [Finset.not_nonempty_iff_eq_empty] at hDe
      apply hne
      funext ⟨j, hj⟩
      have : extend S y j = extend S y' j := by
        by_contra hjne
        have : j ∈ D := Finset.mem_filter.mpr ⟨hj, hjne⟩
        rw [hDe] at this; simp at this
      simpa [extend, hj] using this
    obtain ⟨v, hvD, hvmin⟩ := D.exists_min_image rank hD
    have hvS : v ∈ S := (Finset.mem_filter.mp hvD).1
    have hvne : extend S y v ≠ extend S y' v := (Finset.mem_filter.mp hvD).2
    -- `v` is a sink of `G[D]`: its side information agrees
    have hagree : ∀ j, inst.sideInfo v j → extend S y j = extend S y' j := by
      intro j hj
      by_cases hjS : j ∈ S
      · by_contra hjne
        have hjD : j ∈ D := Finset.mem_filter.mpr ⟨hjS, hjne⟩
        have h1 := hvmin j hjD
        have h2 := hrank v hvS j hjS hj
        omega
      · simp [extend, hjS]
    apply hvne
    have e1 := hdec (extend S y) v
    have e2 := hdec (extend S y') v
    rw [← e1, ← e2]
    change dec v (φ y) _ = dec v (φ y') _
    rw [hyy]
    exact hside v _ _ _ hagree
  have hcard := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at hcard
  have hcardR : (2 : ℝ) ^ (t * S.card) ≤ (M : ℝ) := by
    rw [pow_mul]; exact_mod_cast hcard
  have hlog := log2_le_log2 (by positivity) hcardR
  rw [log2_two_pow] at hlog
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  rw [le_div_iff₀ htpos]; push_cast at hlog; linarith

/-- Acyclic side-information graphs have `β(G) = n`. -/
theorem beta_eq_n_of_acyclic {n : ℕ} (inst : IndexCodingInstance n) (rank : Fin n → ℕ)
    (hrank : ∀ i j, inst.sideInfo i j → rank j < rank i) :
    indexCodingBroadcastRate inst = n := by
  refine le_antisymm (beta_le_n inst) ?_
  have := card_le_beta_of_acyclic inst Finset.univ rank (fun i _ j _ h => hrank i j h)
  simpa using this

/-! ### The directed cycle on `m + 2` vertices -/

/-- Directed cycle: receiver `i` knows the message of `i + 1 (mod m+2)`. -/
def cycleInst (m : ℕ) : IndexCodingInstance (m + 2) :=
  ⟨fun i j => j.val = (i.val + 1) % (m + 2), by
    intro i h
    have hi := i.isLt
    by_cases hlast : i.val + 1 = m + 2
    · rw [hlast, Nat.mod_self] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega⟩

/-- Lower bound: deleting the last vertex leaves a directed path, so `m + 1 ≤ β`. -/
theorem cycle_lower (m : ℕ) : ((m + 1 : ℕ) : ℝ) ≤ indexCodingBroadcastRate (cycleInst m) := by
  have h := card_le_beta_of_acyclic (cycleInst m) (Finset.univ.erase (Fin.last (m + 1)))
    (fun i => m + 2 - i.val) ?_
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at h
    simpa using h
  · intro i hi j _ hij
    have hil : i.val ≠ m + 1 := by
      intro h'; apply (Finset.mem_erase.mp hi).1; ext; simpa using h'
    change j.val = (i.val + 1) % (m + 2) at hij
    have hi2 := i.isLt
    rw [Nat.mod_eq_of_lt (by omega)] at hij
    omega

/-- Telescoping in characteristic two. -/
theorem telescope (a : ℕ → ZMod 2) (k : ℕ) :
    ∑ l ∈ Finset.range k, (a l + a (l + 1)) = a 0 + a k := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    generalize a 0 = z
    fin_cases z <;> decide
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    generalize a 0 = z0
    generalize a k = zk
    generalize a (k + 1) = zk1
    fin_cases z0 <;> fin_cases zk <;> fin_cases zk1 <;> decide

/-- The bit-sequence of a scalar (`t = 1`) message tuple, extended by `0`. -/
def bits {m : ℕ} (x : Fin (m + 2) → Fin 1 → Bool) (k : ℕ) : ZMod 2 :=
  if h : k < m + 2 then b2z (x ⟨k, h⟩ 0) else 0

/-- Upper bound: broadcast the `m + 1` parities `x_k ⊕ x_{k+1}`, `k ≤ m`. -/
theorem cycle_upper (m : ℕ) : indexCodingBroadcastRate (cycleInst m) ≤ ((m + 1 : ℕ) : ℝ) := by
  have key := beta_le_of_code (cycleInst m) 1 one_pos (Fin (m + 1) → ZMod 2)
    (fun x k => bits x k.val + bits x (k.val + 1))
    (fun i c x _ =>
      if h : i.val ≤ m then
        decide (c ⟨i.val, by omega⟩ - bits x (i.val + 1) = 1)
      else
        decide (bits x 0 + ∑ k, c k = 1)) ?_ ?_
  · simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at key
    push_cast at key
    rw [log2_two_pow] at key
    simpa using key
  · -- decoders only read side information
    intro i c x y hxy
    funext z
    have hz : z = 0 := Subsingleton.elim _ _
    subst hz
    by_cases h : i.val ≤ m
    · simp only [h, ↓reduceDIte]
      have hj : (⟨i.val + 1, by omega⟩ : Fin (m + 2)).val = (i.val + 1) % (m + 2) := by
        simp only; rw [Nat.mod_eq_of_lt (by omega)]
      have := hxy _ hj
      simp only [bits, show i.val + 1 < m + 2 by omega, ↓reduceDIte, this]
    · simp only [h, ↓reduceDIte]
      have hi2 := i.isLt
      have hj : (⟨0, by omega⟩ : Fin (m + 2)).val = (i.val + 1) % (m + 2) := by
        simp only; rw [show i.val + 1 = m + 2 by omega, Nat.mod_self]
      have := hxy _ hj
      simp only [bits, show 0 < m + 2 by omega, ↓reduceDIte, this]
  · -- correctness
    intro x i
    funext z
    have hz : z = 0 := Subsingleton.elim _ _
    subst hz
    have hbi : bits x i.val = b2z (x i 0) := by simp [bits, i.isLt]
    by_cases h : i.val ≤ m
    · simp only [h, ↓reduceDIte, add_sub_cancel_right, hbi, b2z_decide]
    · simp only [h, ↓reduceDIte]
      have hi : i.val = m + 1 := by have := i.isLt; omega
      have hsum : ∑ k : Fin (m + 1), (bits x k.val + bits x (k.val + 1))
          = bits x 0 + bits x (m + 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun l => bits x l + bits x (l + 1)), telescope]
      rw [hsum, ← hi, hbi]
      have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
      rw [← add_assoc, h2, zero_add, b2z_decide]

/-- **Directed cycle value**: `β(C⃗_{m+2}) = m + 1`. -/
theorem beta_cycle (m : ℕ) : indexCodingBroadcastRate (cycleInst m) = ((m + 1 : ℕ) : ℝ) :=
  le_antisymm (cycle_upper m) (cycle_lower m)

run_cmd do
  for result in #[``card_le_beta_of_acyclic, ``beta_eq_n_of_acyclic, ``cycle_lower,
      ``cycle_upper, ``beta_cycle] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.IndexCodingMAIS
