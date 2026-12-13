import InfoTheory.Problems.QuantumLdpcRateDistance
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis

/-!
# A sharp check-weight/rate bound for CSS LDPC codes of distance at least two

Support for `quantum-ldpc-rate-distance`. Stated against the frozen predicate
`ExistsQLDPCCSSCode` (row and column weights `≤ w`; only the row bound is used here).

* `cover_bound`: if a set `s` of binary vectors of weight `≤ w` spans a space containing the
  unit vectors `e_i` (`i ∈ A`), and every coordinate of `C` (disjoint from `A`) is nonzero in
  some member of `s`, then `finrank (span s) = |A| + r` with `|C| ≤ w * r`.
* `rank_sum_bound`: for a CSS code with distance `≥ 2`, there are `a, b, c, rX', rZ'` with
  `rank Hz = a + rZ'`, `rank Hx = b + rX'`, `n ≤ a + b + c`, `c ≤ w * rX'`, `c ≤ w * rZ'`.
* `mul_k_add_two_mul_le`: `2 ≤ d → 2 ≤ w → w * k + 2 * n ≤ w * n`, i.e. `k/n ≤ 1 - 2/w`.
  This is sharp: direct sums of the `[[w, w - 2, 2]]` code (`w` even) attain it.
* `k_eq_zero_of_weight_le_one`: `2 ≤ d → w ≤ 1 → k = 0`.
* `weight_lower_bound`: any constant weight `w` admissible in the frozen `Statement` at
  parameters `(δ, ε)` with `ε < 1 - 2h(δ)` satisfies `2 ≤ w * (2 h(δ) + ε)`.
* `statement_weight_lower_bound`: `Statement` implies, for every such `(δ, ε)`, a witness
  weight `w` with `2 ≤ w * (2 h(δ) + ε)`; in particular the weight in the Statement cannot
  be chosen uniformly in `δ`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.QuantumLdpcWeightRateBound

open InfoTheory InfoTheory.Problems.QuantumLdpcRateDistance

/-- Covering lemma: a spanning family of weight-`≤ w` vectors that touches every coordinate
of `C` needs at least `|C| / w` members beyond the unit vectors on a disjoint set `A`. -/
theorem cover_bound {n w : ℕ} (s : Set (Fin n → ZMod 2))
    (hs : ∀ v ∈ s, binWeight v ≤ w) (A C : Finset (Fin n)) (hAC : Disjoint A C)
    (hA : ∀ i ∈ A, (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) ∈ Submodule.span (ZMod 2) s)
    (hC : ∀ t ∈ C, ∃ v ∈ s, v t ≠ 0) :
    ∃ r : ℕ, Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) = A.card + r ∧
      C.card ≤ w * r := by
  classical
  let f : Fin n → (Fin n → ZMod 2) := fun i => Pi.single i 1
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have := congrFun hij i
    simp [f, hne] at this
  let E : Set (Fin n → ZMod 2) := f '' (A : Set (Fin n))
  have hE_li : LinearIndepOn (ZMod 2) id E := by
    have h1 : LinearIndependent (ZMod 2) f := by
      have hfb : f = ⇑(Pi.basisFun (ZMod 2) (Fin n)) := by
        funext i; simp [f]
      rw [hfb]; exact (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent
    exact LinearIndepOn.id_image (h1.linearIndepOn _)
  obtain ⟨b, hbt, hEb, htb, hb_li⟩ :=
    exists_linearIndepOn_id_extension hE_li (Set.subset_union_right (s := s))
  have hEspan : E ⊆ Submodule.span (ZMod 2) s := by
    rintro _ ⟨i, hi, rfl⟩
    exact hA i hi
  have hspan : Submodule.span (ZMod 2) b = Submodule.span (ZMod 2) s := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro x hx
      rcases hbt hx with hx | hx
      · exact Submodule.subset_span hx
      · exact hEspan hx
    · rw [Submodule.span_le]
      intro x hx
      exact htb (Or.inl hx)
  let _ : Fintype b := Fintype.ofFinite b
  have hrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) = b.toFinset.card := by
    rw [← hspan]; exact finrank_span_set_eq_card hb_li
  let Ef : Finset (Fin n → ZMod 2) := A.image f
  have hEf : (Ef : Set (Fin n → ZMod 2)) = E := by simp [Ef, E]
  have hEf_sub : Ef ⊆ b.toFinset := by
    intro x hx
    have : x ∈ E := by rw [← hEf]; exact hx
    simpa using hEb this
  have hEf_card : Ef.card = A.card := Finset.card_image_of_injective _ hf_inj
  let R := b.toFinset \ Ef
  refine ⟨R.card, ?_, ?_⟩
  · rw [hrank, ← hEf_card, Finset.card_sdiff_of_subset hEf_sub]
    have := Finset.card_le_card hEf_sub
    omega
  · -- every `t ∈ C` lies in the support of some member of `R`
    have hcov : C ⊆ R.biUnion (fun u => Finset.univ.filter fun t => u t ≠ 0) := by
      intro t ht
      by_contra hnot
      have hzero : ∀ u ∈ b, u t = 0 := by
        intro u hu
        by_cases huE : u ∈ Ef
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huE
          have hit : i ≠ t := by
            rintro rfl
            exact Finset.disjoint_left.mp hAC hi ht
          simp [f, hit.symm]
        · by_contra hut
          exact hnot (Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr
            ⟨by simpa using hu, huE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hut⟩⟩)
      obtain ⟨v, hv, hvt⟩ := hC t ht
      have hvb : v ∈ Submodule.span (ZMod 2) b := by
        rw [hspan]; exact Submodule.subset_span hv
      have hker : Submodule.span (ZMod 2) b ≤
          LinearMap.ker (LinearMap.proj t : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2) := by
        rw [Submodule.span_le]
        intro u hu
        simpa using hzero u hu
      exact hvt (by simpa using hker hvb)
    refine (Finset.card_le_card hcov).trans ((Finset.card_biUnion_le).trans ?_)
    calc ∑ u ∈ R, (Finset.univ.filter fun t => u t ≠ 0).card
        ≤ ∑ _u ∈ R, w := by
          apply Finset.sum_le_sum
          intro u hu
          have hub : u ∈ b := by simpa using (Finset.mem_sdiff.mp hu).1
          have huE : u ∉ Ef := (Finset.mem_sdiff.mp hu).2
          rcases hbt hub with hus | huE'
          · exact hs u hus
          · exact absurd (by rw [← hEf] at huE'; exact huE') huE
      _ = w * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- A weight-one vector `e_i`. -/
theorem binWeight_single {n : ℕ} (i : Fin n) :
    binWeight (Pi.single i (1 : ZMod 2) : Fin n → ZMod 2) = 1 := by
  classical
  unfold binWeight
  rw [Finset.card_eq_one]
  refine ⟨i, ?_⟩
  ext t
  by_cases ht : t = i
  · subst ht; simp
  · simp [Pi.single_apply, ht]

/-- Rank decomposition for a CSS code of distance at least two. -/
theorem rank_sum_bound {n k d w : ℕ} (h : ExistsQLDPCCSSCode n k d w) (hd : 2 ≤ d) :
    ∃ a b c rX' rZ' : ℕ, k + (b + rX') + (a + rZ') ≤ n ∧ n ≤ a + b + c ∧
      c ≤ w * rX' ∧ c ≤ w * rZ' := by
  classical
  obtain ⟨mX, mZ, Hx, Hz, -, hrX, -, hrZ, -, hk, hZ, hX⟩ := h
  -- zero columns of `Hx` and of `Hz`
  let A : Finset (Fin n) := Finset.univ.filter fun t => ∀ i, Hx i t = 0
  let B : Finset (Fin n) := Finset.univ.filter fun t => ∀ j, Hz j t = 0
  let C : Finset (Fin n) := Finset.univ \ (A ∪ B)
  have hsum_single : ∀ {m : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) (i : Fin m) (t : Fin n),
      ∑ u : Fin n, H i u * (Pi.single t (1 : ZMod 2) : Fin n → ZMod 2) u = H i t := by
    intro m H i t
    simp [Pi.single_apply]
  -- unit vectors on `A` are `Z`-stabilizers, on `B` are `X`-stabilizers
  have hAZ : ∀ t ∈ A, (Pi.single t (1 : ZMod 2) : Fin n → ZMod 2) ∈ rowSpace Hz := by
    intro t ht
    by_contra hnot
    have := hZ _ (fun i => by
      rw [hsum_single]; exact (Finset.mem_filter.mp ht).2 i) hnot
    rw [binWeight_single] at this
    omega
  have hBX : ∀ t ∈ B, (Pi.single t (1 : ZMod 2) : Fin n → ZMod 2) ∈ rowSpace Hx := by
    intro t ht
    by_contra hnot
    have := hX _ (fun j => by
      rw [hsum_single]; exact (Finset.mem_filter.mp ht).2 j) hnot
    rw [binWeight_single] at this
    omega
  have hAC : Disjoint A C := by
    rw [Finset.disjoint_left]; intro t htA htC
    exact (Finset.mem_sdiff.mp htC).2 (Finset.mem_union_left _ htA)
  have hBC : Disjoint B C := by
    rw [Finset.disjoint_left]; intro t htB htC
    exact (Finset.mem_sdiff.mp htC).2 (Finset.mem_union_right _ htB)
  obtain ⟨rZ', hZeq, hCZ⟩ := cover_bound
    { r : Fin n → ZMod 2 | ∃ j : Fin mZ, r = fun t : Fin n => Hz j t }
    (by rintro v ⟨j, rfl⟩; exact hrZ j) A C hAC hAZ (by
      intro t ht
      have htB : t ∉ B := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right _ h)
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at htB
      obtain ⟨j, hj⟩ := htB
      exact ⟨_, ⟨j, rfl⟩, hj⟩)
  obtain ⟨rX', hXeq, hCX⟩ := cover_bound
    { r : Fin n → ZMod 2 | ∃ i : Fin mX, r = fun t : Fin n => Hx i t }
    (by rintro v ⟨i, rfl⟩; exact hrX i) B C hBC hBX (by
      intro t ht
      have htA : t ∉ A := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ h)
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at htA
      obtain ⟨i, hi⟩ := htA
      exact ⟨_, ⟨i, rfl⟩, hi⟩)
  have hZeq' : Module.finrank (ZMod 2) (rowSpace Hz) = A.card + rZ' := hZeq
  have hXeq' : Module.finrank (ZMod 2) (rowSpace Hx) = B.card + rX' := hXeq
  refine ⟨A.card, B.card, C.card, rX', rZ', by omega, ?_, hCX, hCZ⟩
  have h1 : C.card + (A ∪ B).card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A ∪ B))
    simpa [C] using this
  have h2 := Finset.card_union_le A B
  omega

/-- **Sharp rate bound.** A `w`-LDPC CSS code (`w ≥ 2`) of distance at least two has
`w * k + 2 * n ≤ w * n`, i.e. rate at most `1 - 2/w`. -/
theorem mul_k_add_two_mul_le {n k d w : ℕ} (h : ExistsQLDPCCSSCode n k d w) (hd : 2 ≤ d)
    (hw : 2 ≤ w) : w * k + 2 * n ≤ w * n := by
  obtain ⟨a, b, c, rX', rZ', hk, hn, hcX, hcZ⟩ := rank_sum_bound h hd
  have e1 : w * k + w * (b + rX') + w * (a + rZ') ≤ w * n := by
    have := Nat.mul_le_mul_left w hk
    simpa [Nat.mul_add] using this
  have e2 : 2 * a ≤ w * a := Nat.mul_le_mul_right a hw
  have e3 : 2 * b ≤ w * b := Nat.mul_le_mul_right b hw
  have e4 : 2 * n ≤ 2 * a + 2 * b + 2 * c := by omega
  have e5 : 2 * c ≤ w * rX' + w * rZ' := by omega
  linarith [e1, e2, e3, e4, e5]

/-- With check weight at most one, distance two forces `k = 0`. -/
theorem k_eq_zero_of_weight_le_one {n k d w : ℕ} (h : ExistsQLDPCCSSCode n k d w)
    (hd : 2 ≤ d) (hw : w ≤ 1) : k = 0 := by
  obtain ⟨a, b, c, rX', rZ', hk, hn, hcX, hcZ⟩ := rank_sum_bound h hd
  interval_cases w <;> omega

/-- **Necessary check weight in the frozen Statement.** If a constant weight `w` admits, above
every length cutoff, codes with `k ≥ (1 - 2h(δ) - ε) n` and `d ≥ δ n`, and the target rate is
positive, then `2 ≤ w * (2 h(δ) + ε)`. -/
theorem weight_lower_bound {δ ε : ℝ} {w : ℕ} (hδ : 0 < δ)
    (hgap : 0 < 1 - 2 * binaryEntropy δ - ε)
    (hw : ∀ N : ℕ, ∃ n k d : ℕ, N ≤ n ∧ 0 < n ∧
      (1 - 2 * binaryEntropy δ - ε) * (n : ℝ) ≤ (k : ℝ) ∧ δ * (n : ℝ) ≤ (d : ℝ) ∧
      ExistsQLDPCCSSCode n k d w) :
    2 ≤ (w : ℝ) * (2 * binaryEntropy δ + ε) := by
  obtain ⟨n, k, d, hN, hn, hk, hd, hcode⟩ := hw ⌈2 / δ⌉₊
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd2 : 2 ≤ d := by
    have h1 : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h2 : (2 : ℝ) ≤ δ * n := by
      rw [div_le_iff₀ hδ] at h1; linarith
    have : (2 : ℝ) ≤ d := h2.trans hd
    exact_mod_cast this
  have hkpos : (0 : ℝ) < k := lt_of_lt_of_le (mul_pos hgap hnR) hk
  have hw2 : 2 ≤ w := by
    by_contra hlt
    have := k_eq_zero_of_weight_le_one hcode hd2 (by omega)
    rw [this] at hkpos; simp at hkpos
  have hmain := mul_k_add_two_mul_le hcode hd2 hw2
  have hmainR : (w : ℝ) * k + 2 * n ≤ (w : ℝ) * n := by exact_mod_cast hmain
  have hwR : (0 : ℝ) ≤ w := by positivity
  have h3 : (w : ℝ) * ((1 - 2 * binaryEntropy δ - ε) * n) ≤ (w : ℝ) * k :=
    mul_le_mul_of_nonneg_left hk hwR
  -- divide `2 n ≤ w n (2h + ε)` by `n > 0`
  have h4 : 2 * (n : ℝ) ≤ ((w : ℝ) * (2 * binaryEntropy δ + ε)) * n := by nlinarith
  exact le_of_mul_le_mul_right (by linarith) hnR

/-- Consequence for the frozen `Statement`: every witness weight `w(δ, ε)` at a positive target
rate obeys `w(δ, ε) ≥ 2 / (2 h(δ) + ε)`. -/
theorem statement_weight_lower_bound (hS : Statement) {δ ε : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (hε : 0 < ε) (hgap : 0 < 1 - 2 * binaryEntropy δ - ε) :
    ∃ w : ℕ, 2 ≤ (w : ℝ) * (2 * binaryEntropy δ + ε) ∧
      ∀ N : ℕ, ∃ (n k d : ℕ), N ≤ n ∧ 0 < n ∧
        (1 - 2 * binaryEntropy δ - ε) * (n : ℝ) ≤ (k : ℝ) ∧
        δ * (n : ℝ) ≤ (d : ℝ) ∧ ExistsQLDPCCSSCode n k d w := by
  obtain ⟨w, hw⟩ := hS δ ε hδ0 hδ1 (by linarith) hε
  exact ⟨w, weight_lower_bound hδ0 hgap hw, hw⟩

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.QuantumLdpcWeightRateBound
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The weight/rate bound axiom guard found no theorems."
  logInfo m!"weight/rate bound axiom guard passed for {checked} public theorems."

end InfoTheory.PaperProofs.QuantumLdpcWeightRateBound
