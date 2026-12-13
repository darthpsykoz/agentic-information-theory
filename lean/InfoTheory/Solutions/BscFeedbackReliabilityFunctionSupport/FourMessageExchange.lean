import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! The four-message exchange for capped mismatch counts. -/

namespace InfoTheory.Solutions.BscFeedbackReliabilityFunction.FourMessage

open scoped BigOperators

abbrev Label := Fin 4
abbrev Question := Label → Bool

/-- A list of size `k` is encoded by the index `k - 1`. -/
abbrev ListSize := Fin 3

/-- A mismatch adds one to a score. -/
def update {S : Type*} [AddMonoidWithOne S]
    (d : Label → S) (q : Question) (b : Bool) : Label → S :=
  fun i => d i + if q i = b then 0 else 1

private def flip (q : Question) : Question := fun i => !(q i)

private def ordered {S : Type*} [LE S] (d : Label → S) : Prop :=
  d 0 ≤ d 1 ∧ d 1 ≤ d 2 ∧ d 2 ≤ d 3

private instance {S : Type*} [LE S] [DecidableLE S] (d : Label → S) :
    Decidable (ordered d) := by
  unfold ordered
  infer_instance

/-- For list sizes one and three, separate the first pair and the last pair.
For list size two, separate the extremes and the middle pair. These conditions
include both orientations of each allowed balanced split. -/
def rankSplit (j : ListSize) (q : Question) : Prop :=
  if j = 1 then q 0 ≠ q 3 ∧ q 1 ≠ q 2 else q 0 ≠ q 1 ∧ q 2 ≠ q 3

instance (j : ListSize) (q : Question) : Decidable (rankSplit j q) := by
  unfold rankSplit
  infer_instance

/-- Admissibility allows any score-compatible ordering of ties. -/
def Admissible {S : Type*} [LE S] (j : ListSize) (d : Label → S) (q : Question) : Prop :=
  ∃ e : Equiv.Perm Label, ordered (d ∘ e) ∧ rankSplit j (q ∘ e)

private instance {S : Type*} [LE S] [DecidableLE S]
    (j : ListSize) (d : Label → S) (q : Question) : Decidable (Admissible j d q) :=
  @Fintype.decidableExistsFintype _ (fun e : Equiv.Perm Label =>
    ordered (d ∘ e) ∧ rankSplit j (q ∘ e)) (fun _ => inferInstance) (fintypePerm)

private theorem admissible_mono {S T : Type*} [LE S] [LE T]
    {j : ListSize} {d : Label → S} {c : Label → T} {q : Question}
    (h : ∀ i k, d i ≤ d k → c i ≤ c k) (ha : Admissible j d q) :
    Admissible j c q := by
  obtain ⟨e, ⟨h01, h12, h23⟩, he⟩ := ha
  exact ⟨e, ⟨h _ _ h01, h _ _ h12, h _ _ h23⟩, he⟩

private theorem update_reindex {S : Type*} [AddMonoidWithOne S]
    (d : Label → S) (q : Question) (b : Bool) (e : Equiv.Perm Label) :
    update (d ∘ e) (q ∘ e) b = update d q b ∘ e := rfl

private def gapRepresentative (x y z : Fin 3) : Label → ℤ :=
  ![0, x.val, (x.val : ℤ) + y.val, (x.val : ℤ) + y.val + z.val]

/-- Clipping adjacent score gaps at two preserves every child comparison. -/
private theorem representative_preserves
    (d : Label → ℤ) (hd : ordered d) :
    ∃ x y z : Fin 3, ∀ (i k : Label) (u v : ℤ),
      0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
      (gapRepresentative x y z i + u ≤ gapRepresentative x y z k + v ↔
        d i + u ≤ d k + v) := by
  obtain ⟨h01, h12, h23⟩ := hd
  let a := min 2 (d 1 - d 0)
  let b := min 2 (d 2 - d 1)
  let c := min 2 (d 3 - d 2)
  have ha : 0 ≤ a ∧ a < 3 := by dsimp [a]; omega
  have hb : 0 ≤ b ∧ b < 3 := by dsimp [b]; omega
  have hc : 0 ≤ c ∧ c < 3 := by dsimp [c]; omega
  refine ⟨⟨a.toNat, by omega⟩, ⟨b.toNat, by omega⟩, ⟨c.toNat, by omega⟩, ?_⟩
  intro i k u v hu hu' hv hv'
  fin_cases i <;> fin_cases k <;>
    dsimp [gapRepresentative] <;>
    (try simp only [Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1,
      Int.toNat_of_nonneg hc.1]) <;>
    (try dsimp [a, b, c]) <;> omega

/-- Test the two admissible rank splits against each other on the 27 gap patterns. -/
private theorem ranked_exchange_check :
    ∀ (x y z : Fin 3) (j : ListSize) (a q : Question),
      rankSplit j a → rankSplit j q →
      q = a ∨ q = flip a ∨ ∀ b, Admissible j (update (gapRepresentative x y z) a b) q := by
  decide

/-- Every first question can be exchanged for an admissible rank split. -/
private theorem any_exchange_check :
    ∀ (x y z : Fin 3) (j : ListSize) (a : Question),
      ∃ q : Question, rankSplit j q ∧
        (q = a ∨ q = flip a ∨ ∀ b, Admissible j (update (gapRepresentative x y z) a b) q) := by
  decide

private theorem move_admissible (d : Label → ℤ) (hd : ordered d) :
    ∃ x y z : Fin 3, ∀ (j : ListSize) (a q : Question) (b : Bool),
      Admissible j (update (gapRepresentative x y z) a b) q →
      Admissible j (update d a b) q := by
  obtain ⟨x, y, z, h⟩ := representative_preserves d hd
  refine ⟨x, y, z, fun j a q b => admissible_mono (fun i k => ?_)⟩
  exact (h i k _ _ (by split <;> omega) (by split <;> omega)
    (by split <;> omega) (by split <;> omega)).mp

/-- Terminal number of eligible labels, capped at `j.val + 1`. -/
def cappedCount {S : Type*} [LinearOrder S] (j : ListSize) (t : S) (d : Label → S) : ℕ :=
  min (j.val + 1) (∑ i, if d i ≤ t then 1 else 0)

private def boundaryRepresentative (d : Label → Fin 3) : Label → ℤ :=
  fun i => ((d i).val : ℤ) - 1

/-- A one-step cutoff distinguishes only negative, zero, and positive scores. -/
private theorem oneStep_check :
    ∀ (d : Label → Fin 3) (j : ListSize) (a q : Question),
      ordered (boundaryRepresentative d) → rankSplit j q →
      cappedCount j (0 : ℤ) (update (boundaryRepresentative d) a false) +
          cappedCount j (0 : ℤ) (update (boundaryRepresentative d) a true) ≤
        cappedCount j (0 : ℤ) (update (boundaryRepresentative d) q false) +
          cappedCount j (0 : ℤ) (update (boundaryRepresentative d) q true) := by
  decide

private theorem oneStep_le (d : Label → ℤ) (hd : ordered d)
    (j : ListSize) (a q : Question) (hq : rankSplit j q) :
    cappedCount j (0 : ℤ) (update d a false) + cappedCount j (0 : ℤ) (update d a true) ≤
      cappedCount j (0 : ℤ) (update d q false) + cappedCount j (0 : ℤ) (update d q true) := by
  let c : Label → Fin 3 := fun i => if d i < 0 then 0 else if d i = 0 then 1 else 2
  obtain ⟨h01, h12, h23⟩ := hd
  have horder (i k : Label) (h : d i ≤ d k) :
      boundaryRepresentative c i ≤ boundaryRepresentative c k := by
    dsimp [boundaryRepresentative, c]
    split_ifs <;> omega
  have hcount (q : Question) (b : Bool) :
      cappedCount j (0 : ℤ) (update (boundaryRepresentative c) q b) =
        cappedCount j (0 : ℤ) (update d q b) := by
    unfold cappedCount
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have h : update (boundaryRepresentative c) q b i ≤ 0 ↔ update d q b i ≤ 0 := by
      dsimp [update, boundaryRepresentative, c]
      split_ifs <;> omega
    simp only [h]
  simpa only [hcount] using oneStep_check c j a q
    ⟨horder _ _ h01, horder _ _ h12, horder _ _ h23⟩ hq

private theorem update_comm {S : Type*} [AddCommMonoidWithOne S]
    (d : Label → S) (a q : Question) (b c : Bool) :
    update (update d a b) q c = update (update d q c) a b := by
  funext i
  simp only [update, add_right_comm]

private theorem update_flip {S : Type*} [AddMonoidWithOne S]
    (d : Label → S) (q : Question) (b : Bool) :
    update d (flip q) b = update d q (!b) := by
  funext i
  cases h : q i <;> cases b <;> simp [update, flip, h]

private def actionValue {S : Type*} [AddMonoidWithOne S]
    (v : (Label → S) → ℕ) (d : Label → S) (q : Question) : ℕ :=
  v (update d q false) + v (update d q true)

private theorem actionValue_flip {S : Type*} [AddMonoidWithOne S]
    (v : (Label → S) → ℕ) (d : Label → S) (q : Question) :
    actionValue v d (flip q) = actionValue v d q := by
  simp [actionValue, update_flip, add_comm]

/-- Optimal sum of capped counts over all output words, given integer scores
and cutoff zero. Each node can choose an arbitrary binary question. -/
def optimum (j : ListSize) : ℕ → (Label → ℤ) → ℕ
  | 0, d => cappedCount j 0 d
  | n + 1, d => Finset.univ.sup' Finset.univ_nonempty (actionValue (optimum j n) d)

private theorem action_le_optimum (j : ListSize) (n : ℕ) (d : Label → ℤ) (q : Question) :
    actionValue (optimum j n) d q ≤ optimum j (n + 1) d := by
  rw [optimum]
  exact Finset.le_sup' _ (Finset.mem_univ q)

private theorem optimum_reindex (j : ListSize) (n : ℕ)
    (d : Label → ℤ) (e : Equiv.Perm Label) :
    optimum j n (d ∘ e) = optimum j n d := by
  induction n generalizing d with
  | zero =>
    unfold optimum cappedCount
    congr 1
    exact Equiv.sum_comp e (fun i => if d i ≤ 0 then 1 else 0)
  | succ n ih =>
    have hv (a : Question) :
        actionValue (optimum j n) (d ∘ e) (a ∘ e) = actionValue (optimum j n) d a := by
      simp only [actionValue, update_reindex, ih]
    apply le_antisymm
    · rw [optimum]
      refine Finset.sup'_le _ _ fun a _ => ?_
      have ha : (a ∘ e.symm) ∘ e = a := by funext i; simp
      rw [← ha, hv]
      exact action_le_optimum j n d (a ∘ e.symm)
    · conv_lhs => rw [optimum]
      refine Finset.sup'_le _ _ fun a _ => ?_
      rw [← hv a]
      exact action_le_optimum j n (d ∘ e) (a ∘ e)

private theorem swap_le {j : ListSize} {n : ℕ}
    (ih : ∀ d q, Admissible j d q →
      optimum j (n + 1) d = actionValue (optimum j n) d q)
    (d : Label → ℤ) (a q : Question)
    (h : q = a ∨ q = flip a ∨ ∀ b, Admissible j (update d a b) q) :
    actionValue (optimum j (n + 1)) d a ≤ actionValue (optimum j (n + 1)) d q := by
  rcases h with rfl | rfl | h
  · exact le_rfl
  · rw [actionValue_flip]
  have h₀ := action_le_optimum j n (update d q false) a
  have h₁ := action_le_optimum j n (update d q true) a
  unfold actionValue at *
  rw [ih _ q (h false), ih _ q (h true)]
  simp only [update_comm d a q]
  omega

/-- Every admissible split attains the Bellman maximum for every horizon. -/
theorem optimum_of_admissible (j : ListSize) (n : ℕ) (d : Label → ℤ)
    (q : Question) (hq : Admissible j d q) :
    optimum j (n + 1) d =
      optimum j n (update d q false) + optimum j n (update d q true) := by
  change optimum j (n + 1) d = actionValue (optimum j n) d q
  induction n generalizing d q with
  | zero =>
    obtain ⟨e, hd, he⟩ := hq
    rw [← optimum_reindex j 1 d e]
    have hv : actionValue (optimum j 0) (d ∘ e) (q ∘ e) =
        actionValue (optimum j 0) d q := by
      simp only [actionValue, update_reindex, optimum_reindex]
    rw [← hv]
    refine le_antisymm ?_ (action_le_optimum j 0 _ _)
    rw [optimum]
    exact Finset.sup'_le _ _ fun a _ => oneStep_le (d ∘ e) hd j a (q ∘ e) he
  | succ n ih =>
    obtain ⟨e, hd, he⟩ := hq
    rw [← optimum_reindex j (n + 2) d e]
    have hv : actionValue (optimum j (n + 1)) (d ∘ e) (q ∘ e) =
        actionValue (optimum j (n + 1)) d q := by
      simp only [actionValue, update_reindex, optimum_reindex]
    rw [← hv]
    refine le_antisymm ?_ (action_le_optimum j (n + 1) _ _)
    rw [optimum]
    refine Finset.sup'_le _ _ fun a _ => ?_
    obtain ⟨x, y, z, hmove⟩ := move_admissible (d ∘ e) hd
    obtain ⟨r, hr, har⟩ := any_exchange_check x y z j a
    have hrq := ranked_exchange_check x y z j r (q ∘ e) hr he
    have lift (a q : Question)
        (h : q = a ∨ q = flip a ∨
          ∀ b, Admissible j (update (gapRepresentative x y z) a b) q) :
        q = a ∨ q = flip a ∨ ∀ b, Admissible j (update (d ∘ e) a b) q := by
      exact h.imp_right (fun h => h.imp_right (fun h b => hmove j a q b (h b)))
    exact (swap_le ih _ a r (lift a r har)).trans
      (swap_le ih _ r (q ∘ e) (lift r (q ∘ e) hrq))

/-- A depth-indexed causal encoder: the next question depends on the last output. -/
inductive Tree : ℕ → Type
  | leaf : Tree 0
  | ask {n : ℕ} (q : Question) (next : Bool → Tree n) : Tree (n + 1)

/-- Sum over all leaves, each with unit weight. -/
def Tree.value {S : Type*} [LinearOrder S] [AddMonoidWithOne S] (j : ListSize) (t : S) :
    {n : ℕ} → Tree n → (Label → S) → ℕ
  | _, .leaf, d => cappedCount j t d
  | _, .ask q next, d =>
    value j t (next false) (update d q false) + value j t (next true) (update d q true)

/-- The question at each node is admissible in the current score order. -/
def Tree.greedy {S : Type*} [LE S] [AddMonoidWithOne S] (j : ListSize) :
    {n : ℕ} → Tree n → (Label → S) → Prop
  | _, .leaf, _ => True
  | _, .ask q next, d => Admissible j d q ∧ ∀ b, greedy j (next b) (update d q b)

/-- Ranks one and three are assigned one input and ranks two and four the other. -/
def alternating : Question := fun i => decide (i = 0 ∨ i = 2)

private theorem alternating_is_rankSplit : ∀ j, rankSplit j alternating := by
  decide

/-- The alternating split is available at every state for all three list sizes. -/
theorem alternating_admissible {S : Type*} [LinearOrder S] (j : ListSize) (d : Label → S)
    (e : Equiv.Perm Label) (he : Monotone (d ∘ e)) :
    Admissible j d (alternating ∘ e.symm) := by
  refine ⟨e, ⟨he (by decide), he (by decide), he (by decide)⟩, ?_⟩
  have h : (alternating ∘ e.symm) ∘ e = alternating := by funext i; simp
  rw [h]
  exact alternating_is_rankSplit j

/-- The tree that uses the alternating split after sorting the current scores. -/
noncomputable def Tree.alternatingTree : (n : ℕ) → (Label → ℝ) → Tree n
  | 0, _ => .leaf
  | n + 1, d =>
    let q := alternating ∘ (Tuple.sort d).symm
    .ask q (fun b => alternatingTree n (update d q b))

/-- A single alternating tree is admissible for every list size. -/
theorem Tree.alternatingTree_greedy (j : ListSize) (n : ℕ) (d : Label → ℝ) :
    (alternatingTree n d).greedy j d := by
  induction n generalizing d with
  | zero => trivial
  | succ n ih =>
    exact ⟨alternating_admissible j d (Tuple.sort d) (Tuple.monotone_sort d), fun _ => ih _⟩

private theorem Tree.value_le_optimum {n : ℕ} (T : Tree n) (j : ListSize) (d : Label → ℤ) :
    T.value j 0 d ≤ optimum j n d := by
  induction T generalizing d with
  | leaf => rfl
  | ask q next ih =>
    exact (add_le_add (ih false _) (ih true _)).trans (action_le_optimum _ _ _ _)

private theorem Tree.value_eq_optimum {n : ℕ} (T : Tree n) (j : ListSize) (d : Label → ℤ)
    (hg : T.greedy j d) : T.value j 0 d = optimum j n d := by
  induction T generalizing d with
  | leaf => rfl
  | ask q next ih =>
    obtain ⟨hq, hnext⟩ := hg
    rw [value, optimum_of_admissible j _ d q hq, ih false _ (hnext false), ih true _ (hnext true)]

private noncomputable def roundScores (t : ℝ) (d : Label → ℝ) : Label → ℤ :=
  fun i => ⌈d i - t⌉

private theorem round_update (t : ℝ) (d : Label → ℝ) (a : Question) (b : Bool) :
    roundScores t (update d a b) = update (roundScores t d) a b := by
  funext i
  simp only [roundScores, update]
  rw [add_sub_right_comm]
  split_ifs <;> simp [Int.ceil_add_one]

private theorem Tree.greedy_round {n : ℕ} (T : Tree n) (j : ListSize) (t : ℝ) (d : Label → ℝ)
    (h : T.greedy j d) : T.greedy j (roundScores t d) := by
  induction T generalizing d with
  | leaf => trivial
  | ask q next ih =>
    obtain ⟨hq, hnext⟩ := h
    refine ⟨admissible_mono (fun i k hik => Int.ceil_mono (sub_le_sub_right hik t)) hq, ?_⟩
    intro b
    rw [← round_update]
    exact ih b _ (hnext b)

private theorem Tree.cutoff_round {n : ℕ} (T : Tree n) (j : ListSize) (t : ℝ) (d : Label → ℝ) :
    T.value j t d = T.value j 0 (roundScores t d) := by
  induction T generalizing d with
  | leaf =>
    simp only [value, cappedCount, roundScores, Int.ceil_nonpos, sub_nonpos]
  | ask q next ih =>
    simp only [value, ← round_update, ih]

/-- At any real cutoff an admissible policy maximizes the sum of the capped
counts over all output words. The same policy works at every cutoff. -/
theorem fourMessage_threshold_optimal {n : ℕ} {d : Label → ℝ} (j : ListSize)
    (G T : Tree n) (hG : G.greedy j d) (t : ℝ) :
    T.value j t d ≤ G.value j t d := by
  rw [T.cutoff_round, G.cutoff_round, G.value_eq_optimum j _ (G.greedy_round j t d hG)]
  exact T.value_le_optimum j _

run_cmd do
  for decl in [``optimum_of_admissible, ``alternating_admissible, ``Tree.alternatingTree_greedy,
      ``fourMessage_threshold_optimal] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.BscFeedbackReliabilityFunction.FourMessage
