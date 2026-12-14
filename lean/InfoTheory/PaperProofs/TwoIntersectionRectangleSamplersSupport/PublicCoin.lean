import InfoTheory.PaperProofs.TwoIntersectionRectangleSamplersSupport.RectangleLaws

/-! Public-coin small bounded-error protocols, with both parties reading the
decision at a leaf. -/

namespace InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers

open Finset
open scoped BigOperators

/-- A deterministic binary protocol with depth (c). A protocol that halts
early may fill the remaining levels with fixed, ignored bits. -/
inductive Protocol (X : Type*) (Y : Type*) : ℕ → Type _
  | done : Bool → Protocol X Y 0
  | alice {c : ℕ} : (X → Bool) → (Bool → Protocol X Y c) → Protocol X Y (c + 1)
  | bob {c : ℕ} : (Y → Bool) → (Bool → Protocol X Y c) → Protocol X Y (c + 1)

/-- On finite input sets the bounded-depth deterministic trees are finite.
Thus public randomness only needs the probabilities of finitely many trees. -/
theorem finite_protocols (X Y : Type*) [Finite X] [Finite Y] (c : ℕ) :
    Finite (Protocol X Y c) := by
  induction c with
  | zero =>
    apply Finite.of_injective (f := fun p : Protocol X Y 0 => match p with | .done b => b)
    intro p q h
    cases p
    cases q
    cases h
    rfl
  | succ c ih =>
    let f (p : Protocol X Y (c + 1)) : ((X → Bool) ⊕ (Y → Bool)) × (Bool → Protocol X Y c) :=
      match p with
      | .alice a next => (Sum.inl a, next)
      | .bob b next => (Sum.inr b, next)
    apply Finite.of_injective f
    intro p q h
    cases p <;> cases q <;> simp_all [f]

def Protocol.transcript {X Y : Type*} {c : ℕ} (p : Protocol X Y c) (x : X) (y : Y) :
    Fin c → Bool :=
  match p with
  | .done _ => Fin.elim0
  | .alice bit next => Fin.cons (bit x) ((next (bit x)).transcript x y)
  | .bob bit next => Fin.cons (bit y) ((next (bit y)).transcript x y)

def Protocol.leaf {X Y : Type*} {c : ℕ} (p : Protocol X Y c) (t : Fin c → Bool) : Bool :=
  match p with
  | .done out => out
  | .alice _ next => (next (t 0)).leaf (Fin.tail t)
  | .bob _ next => (next (t 0)).leaf (Fin.tail t)

def Protocol.accepts {X Y : Type*} {c : ℕ} (p : Protocol X Y c) (x : X) (y : Y) : Prop :=
  p.leaf (p.transcript x y) = true

private def Protocol.acceptRectangle {X Y : Type*} [Fintype X] [Fintype Y]
    {c : ℕ} (p : Protocol X Y c) (t : Fin c → Bool) : Rectangle X Y :=
  match p with
  | .done out => if out then (Finset.univ, Finset.univ) else (∅, ∅)
  | .alice bit next =>
      let R := (next (t 0)).acceptRectangle (Fin.tail t)
      (R.1.filter (fun x => bit x = t 0), R.2)
  | .bob bit next =>
      let R := (next (t 0)).acceptRectangle (Fin.tail t)
      (R.1, R.2.filter (fun y => bit y = t 0))

private theorem eq_cons_iff {c : ℕ} (t : Fin (c + 1) → Bool) (b : Bool) (u : Fin c → Bool) :
    t = Fin.cons b u ↔ t 0 = b ∧ Fin.tail t = u := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₁, h₂⟩
    rw [← h₁, ← h₂, Fin.cons_self_tail]

private theorem Protocol.mem_acceptRectangle {X Y : Type*} [Fintype X] [Fintype Y]
    {c : ℕ} (p : Protocol X Y c) (t : Fin c → Bool) (x : X) (y : Y) :
    Contains (p.acceptRectangle t) x y ↔ t = p.transcript x y ∧ p.leaf t = true := by
  induction p with
  | done out =>
    have h : t = (Protocol.done out : Protocol X Y 0).transcript x y := Subsingleton.elim _ _
    cases out <;> simp [Protocol.acceptRectangle, Protocol.leaf, Contains, h]
  | alice bit next ih =>
    have h : Contains ((Protocol.alice bit next).acceptRectangle t) x y ↔
        Contains ((next (t 0)).acceptRectangle (Fin.tail t)) x y ∧ t 0 = bit x := by
      simp only [Contains, Protocol.acceptRectangle, Finset.mem_filter, eq_comm]
      tauto
    rw [h, ih, Protocol.transcript, Protocol.leaf, eq_cons_iff]
    by_cases he : t 0 = bit x <;> simp [he, and_comm]
  | bob bit next ih =>
    have h : Contains ((Protocol.bob bit next).acceptRectangle t) x y ↔
        Contains ((next (t 0)).acceptRectangle (Fin.tail t)) x y ∧ t 0 = bit y := by
      simp only [Contains, Protocol.acceptRectangle, Finset.mem_filter, eq_comm]
      tauto
    rw [h, ih, Protocol.transcript, Protocol.leaf, eq_cons_iff]
    by_cases he : t 0 = bit y <;> simp [he, and_comm]

open Classical in
private theorem acceptance_uniform_transcript {X Y : Type*} [Fintype X] [Fintype Y]
    {c : ℕ} (p : Protocol X Y c) (x : X) (y : Y) :
    eventProb (ProbDist.uniform : ProbDist (Fin c → Bool))
      (fun t => Contains (p.acceptRectangle t) x y) =
        (if p.accepts x y then (1 : ℝ) / 2 ^ c else 0) := by
  rw [eventProb_congr _ (p.mem_acceptRectangle · x y)]
  by_cases h : p.accepts x y
  · have hpred (t : Fin c → Bool) :
        (t = p.transcript x y ∧ p.leaf t = true) ↔ t = p.transcript x y :=
      ⟨And.left, fun he => ⟨he, he.symm ▸ h⟩⟩
    rw [eventProb_congr _ hpred, eventProb_uniform]
    have hs : Finset.univ.filter (fun t => t = p.transcript x y) = {p.transcript x y} := by
      ext t
      simp
    rw [hs, Finset.card_singleton, Nat.cast_one, ite_eq_left h]
    simp
  · have hpred (t : Fin c → Bool) :
        (t = p.transcript x y ∧ p.leaf t = true) ↔ False := by
      simp only [iff_false]
      rintro ⟨rfl, ht⟩
      exact h ht
    rw [eventProb_congr _ hpred, ite_eq_right h]
    simp [eventProb]

/-- A public law on depth-(c) deterministic protocols. -/
def IsSBP {X Y : Type*} {c n : ℕ} (yes no : X → Y → Prop)
    (P : ProbDist (Fin n)) (p : Fin n → Protocol X Y c) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 ∧
    (∀ x y, yes x y → α ≤ eventProb P (fun i => (p i).accepts x y)) ∧
    (∀ x y, no x y → eventProb P (fun i => (p i).accepts x y) ≤ α / 2)

noncomputable def sbpCost {X Y : Type*} (yes no : X → Y → Prop) : ℝ :=
  sInf {z | ∃ (c n : ℕ) (P : ProbDist (Fin n)) (p : Fin n → Protocol X Y c) (α : ℝ),
    IsSBP yes no P p α ∧ z = (c : ℝ) + log2 (1 / α)}

private noncomputable def protocolToLaw {X Y : Type*} [Fintype X] [Fintype Y] {c n : ℕ}
    (P : ProbDist (Fin n)) (p : Fin n → Protocol X Y c) : ProbDist (Rectangle X Y) :=
  (P.prod (ProbDist.uniform : ProbDist (Fin c → Bool))).map
    (fun it => (p it.1).acceptRectangle it.2)

private theorem protocolToLaw_acceptance {X Y : Type*} [Fintype X] [Fintype Y] {c n : ℕ}
    (P : ProbDist (Fin n)) (p : Fin n → Protocol X Y c) (x : X) (y : Y) :
    acceptance (protocolToLaw P p) x y = eventProb P (fun i => (p i).accepts x y) / (2 : ℝ) ^ c := by
  classical
  unfold acceptance protocolToLaw
  rw [eventProb_map]
  calc
    _ = ∑ i : Fin n, P.pmf i * eventProb
        (ProbDist.uniform : ProbDist (Fin c → Bool)) (fun t => Contains ((p i).acceptRectangle t) x y) := by
      unfold eventProb
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [ProbDist.prod, Prod.fst, Prod.snd, mul_assoc]
    _ = _ := by
      simp_rw [acceptance_uniform_transcript]
      unfold eventProb
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (p i).accepts x y <;> simp [hi, div_eq_mul_inv]

open Classical in
private noncomputable def rectangleProtocol {X Y : Type*} (R : Rectangle X Y) : Protocol X Y 2 :=
  .alice (fun x => decide (x ∈ R.1)) fun a =>
    .bob (fun y => decide (y ∈ R.2)) fun b => .done (a && b)

private theorem rectangleProtocol_accepts {X Y : Type*} (R : Rectangle X Y) (x : X) (y : Y) :
    (rectangleProtocol R).accepts x y ↔ Contains R x y := by
  classical
  simp [Protocol.accepts, Protocol.transcript, Protocol.leaf, rectangleProtocol, Contains]

private theorem lawToProtocol {X Y : Type*} [Fintype X] [Fintype Y]
    {yes no : X → Y → Prop} {P : ProbDist (Rectangle X Y)} {α : ℝ}
    (h : IsSampler yes no P α) :
    ∃ (n : ℕ) (Q : ProbDist (Fin n)) (p : Fin n → Protocol X Y 2), IsSBP yes no Q p α := by
  classical
  let e := Fintype.equivFin (Rectangle X Y)
  have hacc (x : X) (y : Y) :
      eventProb (P.map e) (fun i => (rectangleProtocol (e.symm i)).accepts x y) =
        acceptance P x y := by
    unfold acceptance
    rw [eventProb_map]
    apply eventProb_congr
    intro R
    simp only [e.symm_apply_apply]
    exact rectangleProtocol_accepts R x y
  refine ⟨_, P.map e, fun i => rectangleProtocol (e.symm i), h.1, h.2.1, ?_, ?_⟩
  · intro x y hxy
    rw [hacc]
    exact h.2.2.1 _ _ hxy
  · intro x y hxy
    rw [hacc]
    exact h.2.2.2 _ _ hxy

/-- Proposition 1's two additive inequalities for public-coin SBP. -/
theorem rectangle_sbp_equivalence {X Y : Type*} [Fintype X] [Fintype Y]
    (yes no : X → Y → Prop) (hne : ∃ x y, yes x y)
    (hdisj : ∀ x y, yes x y → ¬ no x y) :
    sbpCost yes no - 1 ≤ rectangleCost yes no ∧ rectangleCost yes no ≤ sbpCost yes no + 1 := by
  have hrect := sampler_of_disjoint yes no hne hdisj
  have hsbp : ∃ (c n : ℕ) (P : ProbDist (Fin n)) (p : Fin n → Protocol X Y c) (α : ℝ),
      IsSBP yes no P p α := by
    obtain ⟨P, α, h⟩ := hrect
    obtain ⟨n, Q, p, ht⟩ := lawToProtocol h
    exact ⟨2, n, Q, p, α, ht⟩
  have hsbb : BddBelow {z : ℝ | ∃ (c n : ℕ) (P : ProbDist (Fin n))
      (p : Fin n → Protocol X Y c) (α : ℝ),
      IsSBP yes no P p α ∧ z = (c : ℝ) + log2 (1 / α)} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨c, _, _, _, α, h, rfl⟩
    have ht := thresholdCost_ge_one h.1 h.2.1
    unfold thresholdCost at ht
    linarith [Nat.cast_nonneg (α := ℝ) c]
  constructor
  · unfold rectangleCost
    apply le_csInf
    · obtain ⟨P, α, h⟩ := hrect
      exact ⟨thresholdCost α, P, α, h, rfl⟩
    · rintro _ ⟨P, α, h, rfl⟩
      obtain ⟨n, Q, p, hs⟩ := lawToProtocol h
      have hl : sbpCost yes no ≤ 2 + log2 (1 / α) :=
        csInf_le hsbb ⟨2, n, Q, p, α, hs, rfl⟩
      unfold thresholdCost
      linarith
  · apply sub_le_iff_le_add.mp
    unfold sbpCost
    apply le_csInf
    · obtain ⟨c, n, P, p, α, hs⟩ := hsbp
      exact ⟨(c : ℝ) + log2 (1 / α), c, n, P, p, α, hs, rfl⟩
    · rintro _ ⟨c, n, P, p, α, hs, rfl⟩
      let D := (2 : ℝ) ^ c
      have hD : 0 < D := by dsimp [D]; positivity
      have hD1 : 1 ≤ D := by dsimp [D]; exact one_le_pow₀ (by norm_num)
      have hr : IsSampler yes no (protocolToLaw P p) (α / D) := by
        refine ⟨div_pos hs.1 hD, (div_le_one hD).mpr (hs.2.1.trans hD1), ?_, ?_⟩
        · intro x y hy
          rw [protocolToLaw_acceptance]
          exact div_le_div_of_nonneg_right (hs.2.2.1 _ _ hy) hD.le
        · intro x y hn
          rw [protocolToLaw_acceptance]
          have ht := div_le_div_of_nonneg_right (hs.2.2.2 x y hn) hD.le
          simpa only [div_right_comm α 2 D] using ht
      have hc := rectangleCost_le hr
      unfold thresholdCost at hc
      unfold log2 at hc ⊢
      have hα : 0 < α := hs.1
      have hlog : Real.log (1 / (α / D)) = (c : ℝ) * Real.log 2 + Real.log (1 / α) := by
        rw [show (1 : ℝ) / (α / D) = D * (1 / α) by field_simp,
          Real.log_mul hD.ne' (by positivity : (1 / α) ≠ 0)]
        simp [D, Real.log_pow]
      rw [hlog, add_div, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : 1 < (2 : ℝ))).ne'] at hc
      linarith

end InfoTheory.PaperProofs.TwoIntersectionRectangleSamplers
