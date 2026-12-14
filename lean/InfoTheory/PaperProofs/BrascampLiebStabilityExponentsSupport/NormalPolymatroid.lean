import InfoTheory.Core.Entropy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! Normal polymatroid domination for the commuting Brascamp–Lieb bound.

The conditional-polymatroid recursion is from Lemma 3.13 of Abo Khamis,
Kolaitis, Ngo, and Suciu, *Bag Query Containment and Information Theory*,
ACM TODS (2021). The proof uses nonnegative weights of coverage atoms
directly. -/

open Finset BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents

variable {r : ℕ}

abbrev BlockSet (r : ℕ) := Finset (Fin r)

/-- The coverage atom of a subset of blocks. -/
noncomputable def hit (S T : BlockSet r) : ℝ :=
  if (S ∩ T).Nonempty then 1 else 0

@[simp] theorem hit_empty (S : BlockSet r) : hit S ∅ = 0 := by simp [hit]

@[simp] theorem hit_singleton (S : BlockSet r) (i : Fin r) :
    hit S {i} = if i ∈ S then 1 else 0 := by
  unfold hit
  congr 1
  simp [Finset.Nonempty]

@[simp] theorem hit_univ {S : BlockSet r} (hS : S.Nonempty) : hit S univ = 1 := by
  simp [hit, hS]

private theorem hit_nonneg (S T : BlockSet r) : 0 ≤ hit S T := by
  unfold hit
  split <;> norm_num

/-- A finite normal polymatroid specified by its nonnegative coverage weights.
Only atoms supported on the ground set may have nonzero weights. -/
structure CoverageOn (s : BlockSet r) where
  weight : BlockSet r → ℝ
  nonneg : ∀ S, 0 ≤ weight S
  supported : ∀ S, ¬ S ⊆ s → weight S = 0

noncomputable def CoverageOn.eval {s : BlockSet r} (g : CoverageOn s) (T : BlockSet r) : ℝ :=
  ∑ S : BlockSet r, g.weight S * hit S T

@[simp] theorem CoverageOn.eval_empty {s : BlockSet r} (g : CoverageOn s) : g.eval ∅ = 0 := by
  simp [CoverageOn.eval]

theorem CoverageOn.eval_nonneg {s : BlockSet r} (g : CoverageOn s) (T : BlockSet r) :
    0 ≤ g.eval T :=
  Finset.sum_nonneg fun S _ => mul_nonneg (g.nonneg _) (hit_nonneg _ _)

private def CoverageOn.zero (s : BlockSet r) : CoverageOn s :=
  ⟨fun _ => 0, fun _ => le_rfl, fun _ _ => rfl⟩

private def CoverageOn.extend {s t : BlockSet r} (g : CoverageOn s) (hst : s ⊆ t) :
    CoverageOn t :=
  ⟨g.weight, g.nonneg, fun S hS => g.supported S (fun h => hS (h.trans hst))⟩

private def CoverageOn.add {s : BlockSet r} (g k : CoverageOn s) : CoverageOn s where
  weight := fun S => g.weight S + k.weight S
  nonneg := fun S => add_nonneg (g.nonneg S) (k.nonneg S)
  supported := fun S hS => by rw [g.supported S hS, k.supported S hS, zero_add]

@[simp] private theorem eval_add {s : BlockSet r} (g k : CoverageOn s) (T : BlockSet r) :
    (g.add k).eval T = g.eval T + k.eval T := by
  simp only [CoverageOn.eval, CoverageOn.add, add_mul, Finset.sum_add_distrib]

private def CoverageOn.atom (s : BlockSet r) {d : ℝ} (hd : 0 ≤ d) : CoverageOn s where
  weight := fun S => if S = s then d else 0
  nonneg := fun S => by split <;> linarith
  supported := by
    intro S hS
    have hne : S ≠ s := fun e => hS (e ▸ Finset.Subset.rfl)
    simp [hne]

@[simp] private theorem atom_eval (s T : BlockSet r) {d : ℝ} (hd : 0 ≤ d) :
    (CoverageOn.atom s hd).eval T = d * hit s T := by
  classical
  simp [CoverageOn.atom, CoverageOn.eval, ite_mul]

private theorem cover_eval_insert_of_not_mem {s : BlockSet r} (g : CoverageOn s)
    {i : Fin r} (hi : i ∉ s) (T : BlockSet r) :
    g.eval (insert i T) = g.eval T := by
  unfold CoverageOn.eval
  apply Finset.sum_congr rfl
  intro S _
  by_cases hS : S ⊆ s
  · have hSi : i ∉ S := fun h => hi (hS h)
    have hinter : S ∩ insert i T = S ∩ T := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_insert]
      grind
    simp [hit, hinter]
  · simp [g.supported S hS]

private theorem exists_cover_max (s : BlockSet r) (d : Fin r → ℝ) (hd : ∀ i ∈ s, 0 ≤ d i) :
    ∃ g : CoverageOn s,
      (∀ T i, i ∈ s ∩ T → d i ≤ g.eval T) ∧
      (∀ T b, 0 ≤ b → (∀ i ∈ s ∩ T, d i ≤ b) → g.eval T ≤ b) := by
  classical
  revert d
  refine s.strongInductionOn ?_
  intro S ih d hd
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image S d hS
    obtain ⟨k, hkl, hku⟩ := ih (S.erase a) (Finset.erase_ssubset ha)
      (fun i => d i - d a) (fun i hi => sub_nonneg.mpr (hmin i (Finset.mem_of_mem_erase hi)))
    let g := (k.extend (Finset.erase_subset a S)).add (CoverageOn.atom S (hd a ha))
    have he (T : BlockSet r) : g.eval T = k.eval T + d a * hit S T := by
      unfold g
      rw [eval_add, atom_eval]
      rfl
    refine ⟨g, ?_, ?_⟩
    · intro T i hi
      rw [he, show hit S T = 1 from if_pos ⟨i, hi⟩, mul_one]
      by_cases hia : i = a
      · rw [hia]
        linarith [k.eval_nonneg T]
      · have hi' : i ∈ S.erase a ∩ T :=
          Finset.mem_inter.mpr
            ⟨Finset.mem_erase.mpr ⟨hia, (Finset.mem_inter.mp hi).1⟩, (Finset.mem_inter.mp hi).2⟩
        linarith [hkl T i hi']
    · intro T b hb hbd
      rw [he]
      by_cases hST : (S ∩ T).Nonempty
      · obtain ⟨i, hi⟩ := hST
        have hab : d a ≤ b := (hmin i (Finset.mem_inter.mp hi).1).trans (hbd i hi)
        have hk := hku T (b - d a) (sub_nonneg.mpr hab) fun i hi => by
          have hi' : i ∈ S ∩ T :=
            Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hi).1,
              (Finset.mem_inter.mp hi).2⟩
          linarith [hbd i hi']
        rw [show hit S T = 1 from if_pos ⟨i, hi⟩, mul_one]
        linarith
      · have hk := hku T b hb fun i hi => (hST ⟨i, Finset.mem_inter.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hi).1, (Finset.mem_inter.mp hi).2⟩⟩).elim
        simpa [hit, hST] using hk
  · have he := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    exact ⟨CoverageOn.zero ∅, by simp, fun T b hb _ => by simpa [CoverageOn.zero, CoverageOn.eval]⟩

/-- A polymatroid admits a normal minorant with its singleton values and its
value on the whole ground set preserved. The recursion works on any subset
of the ambient ground set. -/
theorem exists_normal_polymatroid_minorant (s : BlockSet r)
    (h : BlockSet r → ℝ) (hh : IsPolymatroid r h) :
    ∃ g : CoverageOn s,
      (∀ T ⊆ s, g.eval T ≤ h T) ∧ (∀ i ∈ s, g.eval {i} = h {i}) ∧ g.eval s = h s := by
  classical
  induction s using Finset.induction_on generalizing h with
  | empty =>
    refine ⟨CoverageOn.zero ∅, ?_, by simp, ?_⟩
    · intro T hT
      have he : T = ∅ := Finset.subset_empty.mp hT
      simp [he, hh.1]
    · simp [hh.1]
  | @insert a S ha ih =>
    let hₐ (T : BlockSet r) := h (insert a T) - h {a}
    have hcond : IsPolymatroid r hₐ := by
      refine ⟨by simp [hₐ], ?_, ?_⟩
      · intro T T' hsub
        exact sub_le_sub_right (hh.2.1 _ _ (Finset.insert_subset_insert a hsub)) _
      · intro T T'
        have hU : insert a T ∪ insert a T' = insert a (T ∪ T') := by ext i; simp <;> grind
        have hI : insert a T ∩ insert a T' = insert a (T ∩ T') := by ext i; simp <;> grind
        have hs := hh.2.2 (insert a T) (insert a T')
        rw [hU, hI] at hs
        dsimp [hₐ]
        linarith
    obtain ⟨g, hg, hgSing, hgFull⟩ := ih hₐ hcond
    let d (i : Fin r) := h {i} - hₐ {i}
    have hd (i : Fin r) : 0 ≤ d i := by
      by_cases hi : i = a
      · subst i
        have hnonneg := hh.2.1 ∅ {a} (Finset.empty_subset _)
        simpa [d, hₐ, hh.1] using hnonneg
      · have hI : ({i} : BlockSet r) ∩ {a} = ∅ := by ext j; simp <;> grind
        have hU : ({i} : BlockSet r) ∪ {a} = insert a {i} := by ext j; simp; tauto
        have hsub := hh.2.2 {i} {a}
        rw [hI, hU, hh.1] at hsub
        dsimp [d, hₐ]
        linarith
    obtain ⟨k, hkL, hkU⟩ := exists_cover_max (insert a S) d (fun i _ => hd i)
    let w := (g.extend (Finset.subset_insert a S)).add k
    have hw (T : BlockSet r) : w.eval T = g.eval T + k.eval T := by
      unfold w
      rw [eval_add]
      rfl
    have hdA : d a = h {a} := by simp [d, hₐ]
    have hdi (i : Fin r) : d i ≤ h {a} := by
      have hm := hh.2.1 {i} (insert a {i}) (Finset.subset_insert _ _)
      dsimp [d, hₐ]
      linarith
    have hkA {T : BlockSet r} (hTa : a ∈ T) : k.eval T = h {a} := by
      apply le_antisymm
      · exact hkU T _ (hdA ▸ hd a) (fun i _ => hdi i)
      · simpa only [hdA] using hkL T a
          (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hTa⟩)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro T hT
      rw [hw]
      by_cases hTa : a ∈ T
      · rw [hkA hTa, ← Finset.insert_erase hTa, cover_eval_insert_of_not_mem g ha]
        have hT' : T.erase a ⊆ S := by
          intro i hi
          exact (Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase hi))).resolve_left
            (Finset.ne_of_mem_erase hi)
        have hle := hg _ hT'
        dsimp [hₐ] at hle
        linarith
      · have hTS : T ⊆ S := fun i hi =>
          (Finset.mem_insert.mp (hT hi)).resolve_left (fun e => hTa (e ▸ hi))
        have hg' := hg T hTS
        have hsub := hh.2.2 T {a}
        have hI : T ∩ ({a} : BlockSet r) = ∅ := by ext j; simp <;> grind
        have hU : T ∪ ({a} : BlockSet r) = insert a T := by ext j; simp
        rw [hI, hU, hh.1] at hsub
        have hk' := hkU T (h T - hₐ T) (by dsimp [hₐ]; linarith) fun i hi => by
          have hiT := (Finset.mem_inter.mp hi).2
          have hsub' := hh.2.2 T (insert a {i})
          have hUT : T ∪ insert a {i} = insert a T := by ext j; simp <;> grind
          have hIT : T ∩ insert a {i} = {i} := by ext j; simp <;> grind
          rw [hUT, hIT] at hsub'
          dsimp [d, hₐ]
          linarith
        linarith
    · intro i hi
      rw [hw]
      have hkS : k.eval {i} = d i := by
        refine le_antisymm (hkU {i} _ (hd i) (fun j hj => ?_)) (hkL {i} i ?_)
        · have e := Finset.mem_singleton.mp (Finset.mem_inter.mp hj).2
          simp [e]
        · exact Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self _⟩
      rw [hkS]
      rcases Finset.mem_insert.mp hi with he | hi
      · subst i
        rw [show ({a} : BlockSet r) = insert a ∅ by simp,
          cover_eval_insert_of_not_mem g ha, CoverageOn.eval_empty, zero_add, hdA]
        simp
      · rw [hgSing i hi]
        dsimp [d]
        linarith
    · rw [hw, hkA (Finset.mem_insert_self a S), cover_eval_insert_of_not_mem g ha, hgFull]
      dsimp [hₐ]
      linarith

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
