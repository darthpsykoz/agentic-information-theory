import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FiniteLaw

/-! Exact transcript fibers and the per-party communication bound for a
deterministic adaptive blackboard tree with public randomness fixed. -/

open Finset

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

/-- Each internal node selects a speaker and queries a bit of that party's
input. Its two subtrees can have different subsequent schedulers. -/
inductive Blackboard (ι α : Type*) where
  | halt
  | ask (j : ι) (question : α → Bool) (zero one : Blackboard ι α)

/-- The actual adaptive transcript. -/
def Blackboard.trace {ι α : Type*} (z : ι → α) : Blackboard ι α → List Bool
  | .halt => []
  | .ask j q zero one =>
    if q (z j) then true :: one.trace z else false :: zero.trace z

/-- The largest number of bits sent by a given party on a tree path. -/
def Blackboard.speakerDepth {ι α : Type*} [DecidableEq ι] (j : ι) : Blackboard ι α → ℕ
  | .halt => 0
  | .ask i _ zero one =>
    (if i = j then 1 else 0) + max (zero.speakerDepth j) (one.speakerDepth j)

/-- The local constraints on the transcript. A syntactically invalid trace
has an empty fiber. -/
def Blackboard.compatible {ι α : Type*} [DecidableEq ι]
    (i : ι) (x : α) : Blackboard ι α → List Bool → Prop
  | .halt, [] => True
  | .ask j q zero one, b :: bs =>
    (i = j → q x = b) ∧ (if b then one else zero).compatible i x bs
  | _, _ => False

/-- For an inhabited speaker set, every terminal transcript fiber is exactly
a product of local constraint sets. -/
theorem Blackboard.trace_eq_iff_compatible {ι α : Type*} [DecidableEq ι] [Nonempty ι]
    (tree : Blackboard ι α) (z : ι → α) (π : List Bool) :
    tree.trace z = π ↔ ∀ i, tree.compatible i (z i) π := by
  induction tree generalizing π with
  | halt =>
    cases π with
    | nil => simp [Blackboard.trace, Blackboard.compatible]
    | cons b bs => simp [Blackboard.trace, Blackboard.compatible]
  | ask j q zero one ihz iho =>
    cases π with
    | nil => cases hz : q (z j) <;> simp [Blackboard.trace, Blackboard.compatible, hz]
    | cons b bs =>
      cases b <;> cases hz : q (z j)
      · simp only [Blackboard.trace, hz, Bool.false_eq_true, ↓reduceIte, List.cons.injEq,
          true_and, Blackboard.compatible]
        rw [ihz]
        exact ⟨fun h i => ⟨fun he => he.symm ▸ hz, h i⟩, fun h i => (h i).2⟩
      · constructor
        · simp [Blackboard.trace, hz]
        · intro h
          have hh := (h j).1 rfl
          simp [hz] at hh
      · constructor
        · simp [Blackboard.trace, hz]
        · intro h
          have hh := (h j).1 rfl
          simp [hz] at hh
      · simp only [Blackboard.trace, hz, ↓reduceIte, List.cons.injEq, true_and, Blackboard.compatible]
        rw [iho]
        exact ⟨fun h i => ⟨fun he => he.symm ▸ hz, h i⟩, fun h i => (h i).2⟩

/-- With all inputs except i fixed, the fiber of a reachable transcript
is exactly the i-th local constraint set from the full rectangle. -/
theorem Blackboard.slice_fiber {ι α : Type*} [DecidableEq ι] [Nonempty ι]
    (tree : Blackboard ι α) (z : ι → α) (i : ι) (x : α) :
    tree.trace (Function.update z i x) = tree.trace z ↔ tree.compatible i x (tree.trace z) := by
  rw [tree.trace_eq_iff_compatible]
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases hj : j = i
    · subst j
      simpa using h
    · rw [Function.update_of_ne hj]
      exact (tree.trace_eq_iff_compatible z (tree.trace z)).mp rfl j

private def Blackboard.sliceLeaves {ι α : Type*} [DecidableEq ι] (z : ι → α) (i : ι) :
    Blackboard ι α → List (List Bool)
  | .halt => [[]]
  | .ask j q zero one =>
    if j = i then
      (zero.sliceLeaves z i).map (false :: ·) ++ (one.sliceLeaves z i).map (true :: ·)
    else if q (z j) then (one.sliceLeaves z i).map (true :: ·)
    else (zero.sliceLeaves z i).map (false :: ·)

private theorem Blackboard.sliceLeaves_length {ι α : Type*} [DecidableEq ι]
    (z : ι → α) (i : ι) (tree : Blackboard ι α) :
    (tree.sliceLeaves z i).length ≤ 2^(tree.speakerDepth i) := by
  induction tree with
  | halt => simp [Blackboard.sliceLeaves, Blackboard.speakerDepth]
  | ask j q zero one ihz iho =>
    by_cases hji : j = i
    · simp only [Blackboard.sliceLeaves, Blackboard.speakerDepth, hji, ↓reduceIte,
        List.length_append, List.length_map, pow_add, pow_one]
      have hz := ihz.trans (Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (le_max_left (zero.speakerDepth i) (one.speakerDepth i)))
      have ho := iho.trans (Nat.pow_le_pow_right (by norm_num : 0 < 2)
        (le_max_right (zero.speakerDepth i) (one.speakerDepth i)))
      omega
    · simp only [Blackboard.sliceLeaves, Blackboard.speakerDepth, hji, ↓reduceIte, zero_add]
      split
      · rw [List.length_map]
        exact iho.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
      · rw [List.length_map]
        exact ihz.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))

private theorem Blackboard.trace_mem_sliceLeaves {ι α : Type*} [DecidableEq ι]
    (z : ι → α) (i : ι) (x : α) (tree : Blackboard ι α) :
    tree.trace (Function.update z i x) ∈ tree.sliceLeaves z i := by
  induction tree with
  | halt => simp [Blackboard.trace, Blackboard.sliceLeaves]
  | ask j q zero one ihz iho =>
    by_cases hji : j = i
    · simp only [Blackboard.trace, Blackboard.sliceLeaves, hji, ↓reduceIte,
        List.mem_append]
      split
      · exact Or.inr (List.mem_map.mpr ⟨_, iho, rfl⟩)
      · exact Or.inl (List.mem_map.mpr ⟨_, ihz, rfl⟩)
    · simp only [Blackboard.trace, Blackboard.sliceLeaves, hji, ↓reduceIte,
        Function.update_of_ne hji]
      split
      · exact List.mem_map.mpr ⟨_, iho, rfl⟩
      · exact List.mem_map.mpr ⟨_, ihz, rfl⟩

/-- The exact per-party leaf count in the adaptive reverse-KL proof.
The trace produced by changing only one local input factors through a
message of at most 2^b values. -/
theorem Blackboard.slice_message {ι α : Type*} [DecidableEq ι]
    (tree : Blackboard ι α) (z : ι → α) (i : ι) {b : ℕ} (hb : tree.speakerDepth i ≤ b) :
    ∃ (M : α → Fin (2^b)) (decode : Fin (2^b) → List Bool),
      ∀ x, decode (M x) = tree.trace (Function.update z i x) := by
  classical
  let leaves := tree.sliceLeaves z i
  have hl : leaves.length ≤ 2^b :=
    (tree.sliceLeaves_length z i).trans (Nat.pow_le_pow_right (by norm_num) hb)
  have hex (x : α) : ∃ k : Fin leaves.length, leaves.get k = tree.trace (Function.update z i x) :=
    List.mem_iff_get.mp (tree.trace_mem_sliceLeaves z i x)
  refine ⟨fun x => Fin.castLE hl (Classical.choose (hex x)),
    fun k => leaves[k.val]?.getD [], ?_⟩
  intro x
  simp only [Fin.val_castLE]
  rw [List.getElem?_eq_getElem (Classical.choose (hex x)).isLt, Option.getD_some]
  exact Classical.choose_spec (hex x)

section TranscriptLaw

variable {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [Nonempty ι]

/-- A fixed transcript's mass under a product law for the input parties. -/
noncomputable def Blackboard.traceMass (tree : Blackboard ι α) (q : ι → α → ℝ)
    (π : List Bool) : ℝ := by
  classical
  exact ∑ z : ι → α, if tree.trace z = π then ∏ i, q i (z i) else 0

/-- One local side of the transcript rectangle, measured under the party law. -/
noncomputable def Blackboard.localMass (tree : Blackboard ι α) (q : ι → α → ℝ)
    (i : ι) (π : List Bool) : ℝ := by
  classical
  exact ∑ x : α, if tree.compatible i x π then q i x else 0

/-- The adaptive transcript law factors over the local constraints. -/
theorem Blackboard.traceMass_eq_prod (tree : Blackboard ι α) (q : ι → α → ℝ)
    (π : List Bool) : tree.traceMass q π = ∏ i, tree.localMass q i π := by
  classical
  unfold Blackboard.traceMass Blackboard.localMass
  simp only [tree.trace_eq_iff_compatible]
  simp_rw [← Fintype.prod_ite_zero]
  simpa using (Finset.sum_prod_piFinset (univ : Finset α)
    (fun i x => if tree.compatible i x π then q i x else 0))

private theorem Blackboard.localMass_lpn (n : ℕ) (S : Finset (Fin n)) (η : ℝ)
    (tree : Blackboard ι (Example n)) (i : ι) (π : List Bool) :
    tree.localMass (fun _ => lpnMass S η) i π =
      tree.localMass (fun _ => nullMass n) i π + (1-2*η) *
        tree.localMass (fun _ x => nullMass n x*labeledWalsh S x) i π := by
  classical
  unfold Blackboard.localMass
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  split <;> simp_all [lpnMass_eq_density] <;> ring

/-- The adaptive likelihood factors over parties with precisely the
conditional Walsh means on the sides of the transcript rectangle. -/
theorem Blackboard.lpnTrace_factorization (n : ℕ) (S : Finset (Fin n)) (η : ℝ)
    (tree : Blackboard ι (Example n)) (π : List Bool)
    (hπ : 0 < tree.traceMass (fun _ => nullMass n) π) :
    tree.traceMass (fun _ => lpnMass S η) π =
      tree.traceMass (fun _ => nullMass n) π *
        ∏ i, (1 + (1-2*η) *
          (tree.localMass (fun _ x => nullMass n x*labeledWalsh S x) i π /
           tree.localMass (fun _ => nullMass n) i π)) := by
  classical
  rw [tree.traceMass_eq_prod] at hπ
  rw [tree.traceMass_eq_prod, tree.traceMass_eq_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hq : tree.localMass (fun _ => nullMass n) i π ≠ 0 := by
    intro h
    have hzero : ∏ j, tree.localMass (fun _ => nullMass n) j π = 0 :=
      prod_eq_zero hi h
    linarith
  rw [tree.localMass_lpn]
  field_simp
  <;> ring

end TranscriptLaw

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
