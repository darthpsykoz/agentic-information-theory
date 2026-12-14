import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div

/-! Local dual checks and their rank bound for all-symbol availability two. -/

open Finset BigOperators Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The coefficient of a linear functional at a standard coordinate vector. -/
noncomputable def checkCoeff (h : Module.Dual F (ι → F)) (i : ι) : F :=
  h (Pi.basisFun F ι i)

@[simp] private theorem checkCoeff_add (h g : Module.Dual F (ι → F)) (i : ι) :
    checkCoeff (h + g) i = checkCoeff h i + checkCoeff g i := rfl

@[simp] private theorem checkCoeff_smul (c : F) (h : Module.Dual F (ι → F)) (i : ι) :
    checkCoeff (c • h) i = c * checkCoeff h i := rfl

/-- The support of a dual check in the standard coordinates of the code. -/
noncomputable def checkSupport (h : Module.Dual F (ι → F)) : Finset ι :=
  open scoped Classical in univ.filter (fun i => checkCoeff h i ≠ 0)

@[simp] theorem mem_checkSupport (h : Module.Dual F (ι → F)) (i : ι) :
    i ∈ checkSupport h ↔ checkCoeff h i ≠ 0 := by
  classical
  simp [checkSupport]

/-- A parity check of weight at most `r + 1`. -/
def shortChecks (C : Submodule F (ι → F)) (r : ℕ) : Set (Module.Dual F (ι → F)) :=
  {h | h ∈ C.dualAnnihilator ∧ (checkSupport h).card ≤ r + 1}

/-- All-symbol locality `r` and availability two, expressed by the two dual checks.
The two supports contain the requested coordinate and meet only at that coordinate. -/
def HasTwoRepairs (C : Submodule F (ι → F)) (r : ℕ) : Prop :=
  ∀ i : ι, ∃ h g, h ∈ shortChecks C r ∧ g ∈ shortChecks C r ∧
    i ∈ checkSupport h ∧ i ∈ checkSupport g ∧
    ∀ j ∈ checkSupport h, j ∈ checkSupport g → j = i

/-- The span of all checks of weight at most `r + 1`. -/
def localCheckSpan (C : Submodule F (ι → F)) (r : ℕ) :
    Submodule F (Module.Dual F (ι → F)) :=
  Submodule.span F (shortChecks C r)

open scoped Classical in
private theorem card_le_row_bound {ρ : Type*} [Fintype ρ] (a : ρ → ι → F)
    (r : ℕ)
    (hrow : ∀ x, (univ.filter (fun i => a x i ≠ 0)).card ≤ r + 1)
    (hcover : ∀ i, ∃ x, a x i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ∀ c : F, ∃ x, a x i ≠ c * a x j) :
    2 * Fintype.card ι ≤ (r + 2) * Fintype.card ρ := by
  classical
  let col (i : ι) := univ.filter (fun x => a x i ≠ 0)
  let singles : Finset ι := univ.filter (fun i => (col i).card = 1)
  have hone (i : singles) : ∃ x : ρ, col i = {x} :=
    Finset.card_eq_one.mp (Finset.mem_filter.mp i.property).2
  let row (i : singles) : ρ := (hone i).choose
  have hsingle (i : singles) : col i = {row i} := (hone i).choose_spec
  have hinj : Function.Injective row := by
    intro i j heq
    by_contra hij
    have hi : (i : ι) ≠ (j : ι) := fun eq => hij (Subtype.ext eq)
    have hnonzero : a (row i) j ≠ 0 := by
      have : row i ∈ col j := by rw [hsingle, heq]; simp
      exact (Finset.mem_filter.mp this).2
    obtain ⟨x, hx⟩ := hsep i j hi (a (row i) i / a (row i) j)
    apply hx
    by_cases h : x = row i
    · subst x
      exact (div_mul_cancel₀ _ hnonzero).symm
    · have hz (v : singles) (hv : x ≠ row v) : a x v = 0 := by
        by_contra hne
        have hmem : x ∈ col v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hsingle] at hmem
        exact hv (Finset.mem_singleton.mp hmem)
      rw [hz i h, hz j (heq ▸ h), mul_zero]
  have hsingles : singles.card ≤ Fintype.card ρ := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective row hinj
  have hcol (i : ι) : 0 < (col i).card := by
    obtain ⟨x, hx⟩ := hcover i
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have htotal : (∑ i, (col i).card) = ∑ x, (univ.filter (fun i => a x i ≠ 0)).card := by
    calc
      _ = ∑ i, ∑ x : ρ, (if a x i ≠ 0 then 1 else 0 : ℕ) := by
        exact Finset.sum_congr rfl (fun i _ => (Finset.sum_boole
          (fun x : ρ => a x i ≠ 0) univ).symm)
      _ = ∑ x : ρ, ∑ i, (if a x i ≠ 0 then 1 else 0 : ℕ) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun x _ => Finset.sum_boole
        (fun i => a x i ≠ 0) univ)
  have hcount : 2 * Fintype.card ι ≤ (∑ i, (col i).card) + singles.card := calc
    2 * Fintype.card ι = ∑ _i : ι, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ i : ι, ((col i).card + if (col i).card = 1 then 1 else 0) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hp := hcol i
      split <;> omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_boole]; rfl
  calc
    2 * Fintype.card ι ≤ (∑ i, (col i).card) + singles.card := hcount
    _ ≤ Fintype.card ρ * (r + 1) + Fintype.card ρ := by
      rw [htotal]
      apply Nat.add_le_add _ hsingles
      simpa using (Finset.sum_le_sum (s := univ) (fun x _ => hrow x))
    _ = (r + 2) * Fintype.card ρ := by
      rw [Nat.mul_comm (Fintype.card ρ), ← Nat.succ_mul]

/-- The whole-code form of Proposition 1(a): twice the blocklength is at most
`(r + 2)` times the rank of the span of the local dual checks. -/
theorem twice_length_le_local_check_rank (C : Submodule F (ι → F)) (r : ℕ)
    (hC : HasTwoRepairs C r) :
    2 * Fintype.card ι ≤ (r + 2) * Module.finrank F (localCheckSpan C r) := by
  classical
  let he := linearIndepOn_empty F (id : Module.Dual F (ι → F) → Module.Dual F (ι → F))
  let checks := he.extend (Set.empty_subset (shortChecks C r))
  let b := Module.Basis.span (he.linearIndepOn_extend
    (Set.empty_subset (shortChecks C r))).linearIndependent_restrict
  let : Finite checks := Module.Finite.finite_basis b
  let : Fintype checks := Fintype.ofFinite checks
  have hspan : Submodule.span F checks = localCheckSpan C r :=
    he.span_extend_eq_span (Set.empty_subset (shortChecks C r))
  have hrange : Set.range (fun x : checks => x.val) = checks := Subtype.range_coe
  have hdim : Module.finrank F (localCheckSpan C r) = Fintype.card checks := by
    calc
      _ = Module.finrank F (Submodule.span F (Set.range (fun x : checks => x.val))) :=
        congrArg (fun S : Submodule F (Module.Dual F (ι → F)) => Module.finrank F S)
          (hspan.symm.trans (congrArg (Submodule.span F) hrange.symm))
      _ = _ := Module.finrank_eq_card_basis b
  let a (x : checks) (i : ι) := checkCoeff x.val i
  have hshort (x : checks) : x.val ∈ shortChecks C r :=
    he.extend_subset (Set.empty_subset (shortChecks C r)) x.property
  have hmem {h : Module.Dual F (ι → F)} (hh : h ∈ shortChecks C r) :
      h ∈ Submodule.span F checks := by
    rw [hspan]
    exact Submodule.subset_span hh
  rw [hdim]
  apply card_le_row_bound a r (fun x => (hshort x).2)
  · intro i
    obtain ⟨h, _, hh, _, hi, _, _⟩ := hC i
    by_contra hnone
    push Not at hnone
    have hz : checkCoeff h i = 0 := by
      refine Submodule.span_induction (p := fun g _ => checkCoeff g i = 0)
        (fun g hg => hnone ⟨g, hg⟩) rfl ?_ ?_ (hmem hh)
      · intro g l _ _ hg hl
        simp [hg, hl]
      · intro c g _ hg
        simp [hg]
    exact (mem_checkSupport h i).mp hi hz
  · intro i j hij c
    obtain ⟨h, g, hh, hg, hhi, hgi, hdisj⟩ := hC i
    have hw : ∃ w, w ∈ shortChecks C r ∧ checkCoeff w i ≠ 0 ∧ checkCoeff w j = 0 := by
      by_cases hj : j ∈ checkSupport h
      · have hn : j ∉ checkSupport g := fun hgj => hij (hdisj j hj hgj).symm
        exact ⟨g, hg, (mem_checkSupport g i).mp hgi, by simpa using hn⟩
      · exact ⟨h, hh, (mem_checkSupport h i).mp hhi, by simpa using hj⟩
    obtain ⟨w, hw, hwi, hwj⟩ := hw
    by_contra hnone
    push Not at hnone
    have heq : checkCoeff w i = c * checkCoeff w j := by
      refine Submodule.span_induction (p := fun g _ => checkCoeff g i = c * checkCoeff g j)
        (fun g hg => hnone ⟨g, hg⟩) (by simp [checkCoeff]) ?_ ?_ (hmem hw)
      · intro g l _ _ hg hl
        simp [hg, hl, mul_add]
      · intro d g _ hg
        simp [hg, mul_left_comm]
    exact hwi (by simpa [hwj] using heq)

/-- Proposition 1(b), for the full span of local checks of a code with two repairs
per coordinate. -/
theorem dimension_le_local_check_rank (C : Submodule F (ι → F)) {r : ℕ}
    (hr : 2 ≤ r) (hC : HasTwoRepairs C r) :
    Module.finrank F C ≤ (r - 1) * Module.finrank F (localCheckSpan C r) := by
  have hcount := twice_length_le_local_check_rank C r hC
  have hspan : localCheckSpan C r ≤ C.dualAnnihilator :=
    Submodule.span_le.mpr (fun _ h => h.1)
  have hrank := Submodule.finrank_mono hspan
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq C
  rw [Module.finrank_pi] at hdim
  let m := Module.finrank F (localCheckSpan C r)
  have h2 : 2 * Fintype.card ι ≤ 2 * ((r - 1) * m) + 2 * m := calc
    _ ≤ (r + 2) * m := hcount
    _ ≤ (2 * (r - 1) + 2) * m := Nat.mul_le_mul_right m (by omega)
    _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]
  change m ≤ _ at hrank
  change _ ≤ (r - 1) * m
  omega

/-- The integer threshold in Proposition 1(b) is at most the local check rank. -/
theorem j_le_local_check_rank (C : Submodule F (ι → F)) {r : ℕ}
    (hr : 2 ≤ r) (hC : HasTwoRepairs C r) :
    (Module.finrank F C - 1) ⌈/⌉ (r - 1) ≤ Module.finrank F (localCheckSpan C r) := by
  rw [ceilDiv_le_iff_le_mul (by omega : 0 < r - 1)]
  exact (Nat.sub_le _ _).trans (dimension_le_local_check_rank C hr hC)

/-- The universal dimension ceiling in Theorem 4, valid over every field. -/
theorem twice_dimension_le_length (C : Submodule F (ι → F)) (hC : HasTwoRepairs C 2) :
    2 * Module.finrank F C ≤ Fintype.card ι := by
  have hcount := twice_length_le_local_check_rank C 2 hC
  have hspan : localCheckSpan C 2 ≤ C.dualAnnihilator :=
    Submodule.span_le.mpr (fun _ h => h.1)
  have hrank := Submodule.finrank_mono hspan
  have hdim := Subspace.finrank_add_finrank_dualAnnihilator_eq C
  rw [Module.finrank_pi] at hdim
  omega

private theorem sum_checkCoeff (w : Module.Dual F (ι → F)) (x : ι → F) :
    (∑ j, checkCoeff w j * x j) = w x := by
  have h := congrArg w ((Pi.basisFun F ι).sum_repr x)
  simpa [checkCoeff, mul_comm] using h

/-- The set of nonzero coordinates of a word. -/
noncomputable def wordSupport (x : ι → F) : Finset ι :=
  open scoped Classical in univ.filter (fun i => x i ≠ 0)

@[simp] theorem mem_wordSupport (x : ι → F) (i : ι) :
    i ∈ wordSupport x ↔ x i ≠ 0 := by
  classical
  simp [wordSupport]

/-- Every nonzero codeword has weight at least three when each coordinate has
two disjoint repairs. Both repairs must use a nonzero helper symbol. -/
theorem three_le_weight_of_nonzero (C : Submodule F (ι → F)) {r : ℕ}
    (hC : HasTwoRepairs C r) {x : ι → F} (hx : x ∈ C) (hne : x ≠ 0) :
    3 ≤ (wordSupport x).card := by
  classical
  have hcoord : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hcoord
  have helper (w : Module.Dual F (ι → F)) (hw : w ∈ C.dualAnnihilator)
      (hwi : i ∈ checkSupport w) : ∃ j ∈ checkSupport w, j ≠ i ∧ x j ≠ 0 := by
    by_contra h
    have hzero := (Submodule.mem_dualAnnihilator w).mp hw x hx
    rw [← sum_checkCoeff, Finset.sum_eq_single i] at hzero
    · exact mul_ne_zero ((mem_checkSupport w i).mp hwi) hi hzero
    · intro j _ hji
      by_cases hj : j ∈ checkSupport w
      · have hxj : x j = 0 := by
          by_contra hne
          exact h ⟨j, hj, hji, hne⟩
        rw [hxj, mul_zero]
      · have hcoeff : checkCoeff w j = 0 := by simpa using hj
        rw [hcoeff, zero_mul]
    · simp
  obtain ⟨h, g, hh, hg, hhi, hgi, hdisj⟩ := hC i
  obtain ⟨j, hj, hji, hxj⟩ := helper h hh.1 hhi
  obtain ⟨k, hk, hki, hxk⟩ := helper g hg.1 hgi
  have hjk : j ≠ k := fun eq => hji (hdisj j hj (eq ▸ hk))
  have hsub : ({i, j, k} : Finset ι) ⊆ wordSupport x := by
    intro q hq
    rcases (by simpa using hq : q = i ∨ q = j ∨ q = k) with rfl | rfl | rfl
    · exact (mem_wordSupport x _).mpr hi
    · exact (mem_wordSupport x _).mpr hxj
    · exact (mem_wordSupport x _).mpr hxk
  have hcard := Finset.card_le_card hsub
  simpa [Ne.symm hji, Ne.symm hki, hjk] using hcard

/-- The zero-dimensional case of Theorem 4. -/
theorem dimension_eq_zero_of_length_le_two (C : Submodule F (ι → F)) {r : ℕ}
    (hC : HasTwoRepairs C r) (hn : Fintype.card ι ≤ 2) : Module.finrank F C = 0 := by
  classical
  suffices C = ⊥ by simp [this]
  apply (C.eq_bot_iff).mpr
  intro x hx
  by_contra hne
  have hweight := three_le_weight_of_nonzero C hC hx hne
  have hn' : (wordSupport x).card ≤ Fintype.card ι := Finset.card_le_univ _
  omega

/-- The zero code has two empty repair sets at every coordinate. -/
theorem hasTwoRepairs_bot (r : ℕ) : HasTwoRepairs (⊥ : Submodule F (ι → F)) r := by
  classical
  intro i
  let h : Module.Dual F (ι → F) := LinearMap.proj i
  have hs : checkSupport h = {i} := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [checkCoeff, h]
    · simp [checkCoeff, h, hj, Ne.symm hj]
  have hshort : h ∈ shortChecks (⊥ : Submodule F (ι → F)) r :=
    ⟨by simp, by simp [hs]⟩
  refine ⟨h, h, hshort, hshort, by simp [hs], by simp [hs], ?_⟩
  intro j hj _
  simpa [hs] using hj

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
