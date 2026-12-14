import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.RestrictionMarginal

/-! Conditional expectation on the finite joint Reed–Muller word and output law. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport (jointRestrictionMass_mul)
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2

/-- The ambient states of the joint process before removing zero-mass atoms. -/
abbrev JointState (m r k : ℕ) := reedMullerCode m r × (Point m → Fin k)

/-- The actual uniform-codeword and memoryless observation law. -/
noncomputable def jointAtom {m r k : ℕ} (W : DMC Bool (Fin k)) (a : JointState m r k) : ℝ := by
  classical
  exact (1 / (Nat.card (reedMullerCode m r) : ℝ)) *
    ∏ x, W.trans (decide (a.1.val x = 1)) (a.2 x)

/-- Agreement of both words and both observations on a given coordinate set. -/
def jointAgree {m r k : ℕ} (S : Set (Point m)) (a b : JointState m r k) : Prop :=
  ∀ x ∈ S, a.1.val x = b.1.val x ∧ a.2 x = b.2 x

/-- Reversing the order of two agreeing joint states preserves agreement. -/
theorem jointAgree_symm {m r k : ℕ} {S : Set (Point m)} {a b : JointState m r k}
    (h : jointAgree S a b) : jointAgree S b a :=
  fun x hx => ⟨(h x hx).1.symm, (h x hx).2.symm⟩

private theorem jointAgree_trans {m r k : ℕ} {S : Set (Point m)} {a b c : JointState m r k}
    (h₁ : jointAgree S a b) (h₂ : jointAgree S b c) : jointAgree S a c :=
  fun x hx => ⟨(h₁ x hx).1.trans (h₂ x hx).1, (h₁ x hx).2.trans (h₂ x hx).2⟩

/-- Joint atoms have nonnegative weights. -/
theorem jointAtom_nonneg {m r k : ℕ} (W : DMC Bool (Fin k)) (a : JointState m r k) :
    0 ≤ jointAtom W a := by
  classical
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => W.nonneg _ _)

/-- The mass of a joint restriction atom, summed over its ambient states. -/
noncomputable def jointAtomMass {m r k : ℕ} (W : DMC Bool (Fin k)) (S : Set (Point m))
    (a : JointState m r k) : ℝ := by
  classical
  exact ∑ b, if jointAgree S a b then jointAtom W b else 0

/-- A restriction probability sums the mass of all joint states realizing it. -/
theorem sum_jointAtom_agree {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (f : Point m → ZMod 2) (y : Point m → Fin k) :
    (by classical exact ∑ b : JointState m r k,
      if (∀ x ∈ S, b.1.val x = f x ∧ b.2 x = y x) then jointAtom W b else 0) =
      jointRestrictionProbability (r := r) W S f y := by
  classical
  rw [Fintype.sum_prod_type]
  unfold jointRestrictionProbability
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  by_cases hf : ∀ x ∈ S, b.val x = f x
  · rw [ite_eq_left hf, mul_sum]
    apply sum_congr rfl
    intro z _
    have he : (∀ x ∈ S, b.val x = f x ∧ z x = y x) ↔ ∀ x ∈ S, z x = y x :=
      ⟨fun h x hx => (h x hx).2, fun h x hx => ⟨hf x hx, h x hx⟩⟩
    rw [if_congr he rfl rfl]
    split <;> simp [jointAtom]
  · rw [ite_eq_right hf, mul_zero]
    apply sum_eq_zero
    intro z _
    exact ite_eq_right fun h => hf (fun x hx => (h x hx).1)

/-- The restriction mass used by conditional averaging is exactly the
restriction probability of the paper's joint process. -/
theorem jointAtomMass_eq_probability {m r k : ℕ} (W : DMC Bool (Fin k)) (S : Set (Point m))
    (a : JointState m r k) :
    jointAtomMass W S a = jointRestrictionProbability (r := r) W S a.1.val a.2 := by
  classical
  rw [← sum_jointAtom_agree]
  unfold jointAtomMass
  apply sum_congr rfl
  intro b _
  by_cases h : jointAgree S a b
  · rw [ite_eq_left h]
    exact (ite_eq_left (show ∀ x ∈ S, b.1.val x = a.1.val x ∧ b.2 x = a.2 x from
      jointAgree_symm h)).symm
  · rw [ite_eq_right h]
    exact (ite_eq_right (show ¬ (∀ x ∈ S, b.1.val x = a.1.val x ∧ b.2 x = a.2 x) from
      fun h' => h (jointAgree_symm h'))).symm

private theorem jointAtomMass_ne_zero {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) {a : JointState m r k} (ha : 0 < jointAtom W a) :
    jointAtomMass W S a ≠ 0 := by
  classical
  have h :
      (if jointAgree S a a then jointAtom W a else 0) ≤ jointAtomMass W S a :=
    single_le_sum (f := fun b => if jointAgree S a b then jointAtom W b else 0)
      (fun b _ => by split <;> first | exact jointAtom_nonneg W b | exact le_rfl) (mem_univ a)
  have hRefl : jointAgree S a a := fun _ _ => ⟨rfl, rfl⟩
  rw [ite_eq_left hRefl] at h
  exact (ha.trans_le h).ne'

/-- Agreement on the same atom gives the same total atom mass. -/
theorem jointAtomMass_congr {m r k : ℕ} (W : DMC Bool (Fin k))
    {S : Set (Point m)} {a b : JointState m r k} (hab : jointAgree S a b) :
    jointAtomMass W S a = jointAtomMass W S b := by
  classical
  apply sum_congr rfl
  intro c _
  rw [if_congr ⟨jointAgree_trans (jointAgree_symm hab), jointAgree_trans hab⟩ rfl rfl]

/-- The conditional average of a real observable given the indicated joint
restriction. Values on zero-mass conditioning atoms are set to zero. -/
noncomputable def jointProjection {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (f : JointState m r k → ℝ) (a : JointState m r k) : ℝ := by
  classical
  exact (∑ b, if jointAgree S a b then jointAtom W b * f b else 0) / jointAtomMass W S a

/-- Conditional averages take the same value on every state in a
restriction fiber. -/
theorem jointProjection_state_congr {m r k : ℕ} (W : DMC Bool (Fin k))
    (S : Set (Point m)) (f : JointState m r k → ℝ) {a b : JointState m r k}
    (hab : jointAgree S a b) : jointProjection W S f a = jointProjection W S f b := by
  classical
  unfold jointProjection
  rw [jointAtomMass_congr W hab]
  congr 1
  apply sum_congr rfl
  intro c _
  rw [if_congr ⟨jointAgree_trans (jointAgree_symm hab), jointAgree_trans hab⟩ rfl rfl]

private noncomputable def pairMass {m r k : ℕ} (W : DMC Bool (Fin k))
    (U V : Submodule (ZMod 2) (Point m)) (a b : JointState m r k) : ℝ := by
  classical
  exact ∑ c, if jointAgree (↑U : Set _) a c ∧ jointAgree (↑V : Set _) b c then jointAtom W c else 0

private theorem pairMass_eq_zero_of_incompatible {m r k : ℕ} (W : DMC Bool (Fin k))
    (U V : Submodule (ZMod 2) (Point m)) {a b : JointState m r k}
    (hab : ¬ jointAgree ((↑U : Set _) ∩ ↑V) a b) : pairMass W U V a b = 0 := by
  classical
  apply sum_eq_zero
  intro c _
  apply ite_eq_right
  intro h
  exact hab (fun x hx => ⟨(h.1 x hx.1).1.trans (h.2 x hx.2).1.symm,
    (h.1 x hx.1).2.trans (h.2 x hx.2).2.symm⟩)

private theorem pairMass_mul_of_compatible {m r k : ℕ} (W : DMC Bool (Fin k))
    (U V : Submodule (ZMod 2) (Point m)) {a b : JointState m r k}
    (hab : jointAgree ((↑U : Set _) ∩ ↑V) a b) :
    pairMass W U V a b * jointAtomMass W ((↑U : Set _) ∩ ↑V) a =
      jointAtomMass W (↑U : Set _) a * jointAtomMass W (↑V : Set _) b := by
  classical
  let f (x : Point m) := if x ∈ U then a.1.val x else b.1.val x
  let y (x : Point m) := if x ∈ U then a.2 x else b.2 x
  have hU (x : Point m) (hx : x ∈ U) : f x = a.1.val x ∧ y x = a.2 x := by simp [f, y, hx]
  have hV (x : Point m) (hx : x ∈ V) : f x = b.1.val x ∧ y x = b.2 x := by
    by_cases hu : x ∈ U
    · simpa [f, y, hu] using hab x ⟨hu, hx⟩
    · simp [f, y, hu]
  have hMarg (S : Set (Point m)) (c : JointState m r k)
      (hS : ∀ x ∈ S, f x = c.1.val x ∧ y x = c.2 x) :
      jointAtomMass W S c = jointRestrictionProbability (r := r) W S f y := by
    rw [← sum_jointAtom_agree]
    unfold jointAtomMass
    apply sum_congr rfl
    intro d _
    have he : jointAgree S c d ↔ ∀ x ∈ S, d.1.val x = f x ∧ d.2 x = y x := by
      constructor
      · intro h x hx
        exact ⟨(h x hx).1.symm.trans (hS x hx).1.symm, (h x hx).2.symm.trans (hS x hx).2.symm⟩
      · intro h x hx
        exact ⟨(hS x hx).1.symm.trans (h x hx).1.symm, (hS x hx).2.symm.trans (h x hx).2.symm⟩
    rw [if_congr he rfl rfl]
  have hj : pairMass W U V a b = jointRestrictionProbability (r := r) W ((↑U : Set _) ∪ ↑V) f y := by
    rw [← sum_jointAtom_agree]
    unfold pairMass
    apply sum_congr rfl
    intro c _
    have he : (jointAgree (↑U : Set _) a c ∧ jointAgree (↑V : Set _) b c) ↔
        ∀ x ∈ (↑U : Set _) ∪ ↑V, c.1.val x = f x ∧ c.2 x = y x := by
      constructor
      · intro h x hx
        rcases hx with hx | hx
        · exact ⟨(h.1 x hx).1.symm.trans (hU x hx).1.symm, (h.1 x hx).2.symm.trans (hU x hx).2.symm⟩
        · exact ⟨(h.2 x hx).1.symm.trans (hV x hx).1.symm, (h.2 x hx).2.symm.trans (hV x hx).2.symm⟩
      · intro h
        exact ⟨fun x hx => ⟨(hU x hx).1.symm.trans (h x (Or.inl hx)).1.symm,
          (hU x hx).2.symm.trans (h x (Or.inl hx)).2.symm⟩,
          fun x hx => ⟨(hV x hx).1.symm.trans (h x (Or.inr hx)).1.symm,
          (hV x hx).2.symm.trans (h x (Or.inr hx)).2.symm⟩⟩
    rw [if_congr he rfl rfl]
    split <;> simp_all
  rw [hj, hMarg ((↑U : Set _) ∩ ↑V) a (fun x hx => hU x hx.1),
    hMarg (↑U : Set _) a hU, hMarg (↑V : Set _) b hV]
  simp only [jointRestrictionProbability_eq_mass]
  exact (jointRestrictionMass_mul W U V f y).symm

private theorem jointProjection_comp_sum {m r k : ℕ} (W : DMC Bool (Fin k))
    (U V : Submodule (ZMod 2) (Point m)) (f : JointState m r k → ℝ) (a : JointState m r k) :
    jointProjection W (↑U : Set _) (jointProjection W (↑V : Set _) f) a =
      (by classical exact
        (∑ c, (pairMass W U V a c / jointAtomMass W (↑V : Set _) c) * (jointAtom W c * f c)) /
          jointAtomMass W (↑U : Set _) a) := by
  classical
  unfold jointProjection pairMass
  congr 1
  calc
    _ = ∑ b : JointState m r k, ∑ c : JointState m r k,
          if jointAgree (↑U : Set _) a b ∧ jointAgree (↑V : Set _) c b then
            jointAtom W b / jointAtomMass W (↑V : Set _) c * (jointAtom W c * f c)
          else 0 := by
        apply sum_congr rfl
        intro b _
        by_cases hu : jointAgree (↑U : Set _) a b
        · rw [ite_eq_left hu, sum_div, mul_sum]
          apply sum_congr rfl
          intro c _
          by_cases h : jointAgree (↑V : Set _) c b
          · rw [ite_eq_left (jointAgree_symm h),
              ite_eq_left (show jointAgree (↑U : Set _) a b ∧ jointAgree (↑V : Set _) c b from ⟨hu, h⟩),
              jointAtomMass_congr W (jointAgree_symm h)]
            ring
          · have h' : ¬jointAgree (↑V : Set _) b c := fun h' => h (jointAgree_symm h')
            rw [ite_eq_right h', zero_div, mul_zero,
              ite_eq_right (show ¬ (jointAgree (↑U : Set _) a b ∧ jointAgree (↑V : Set _) c b) from
                fun hab => h hab.2)]
        · rw [ite_eq_right hu]
          exact (sum_eq_zero fun c _ => ite_eq_right fun h => hu h.1).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c _
      rw [sum_div, sum_mul]
      apply sum_congr rfl
      intro b _
      split <;> simp_all

/-- Lemma 1(3). The conditional-expectation projections commute pointwise on
the positive support of the original joint Reed–Muller and DMC law. -/
theorem jointProjection_comp {m r k : ℕ} (W : DMC Bool (Fin k))
    (U V : Submodule (ZMod 2) (Point m)) (f : JointState m r k → ℝ)
    (a : JointState m r k) (ha : 0 < jointAtom W a) :
    jointProjection W (↑U : Set _) (jointProjection W (↑V : Set _) f) a =
      jointProjection W ((↑U : Set _) ∩ ↑V) f a := by
  classical
  rw [jointProjection_comp_sum]
  unfold jointProjection
  rw [sum_div, sum_div]
  apply sum_congr rfl
  intro c _
  by_cases h : jointAgree ((↑U : Set _) ∩ ↑V) a c
  · rw [ite_eq_left h]
    by_cases hc : jointAtom W c = 0
    · simp [hc]
    · have hcpos := lt_of_le_of_ne (jointAtom_nonneg W c) (Ne.symm hc)
      have hU := jointAtomMass_ne_zero W (↑U : Set _) ha
      have hV := jointAtomMass_ne_zero W (↑V : Set _) hcpos
      have hI := jointAtomMass_ne_zero W ((↑U : Set _) ∩ ↑V) ha
      have hMul := pairMass_mul_of_compatible W U V h
      have hRat : pairMass W U V a c /
            (jointAtomMass W (↑V : Set _) c * jointAtomMass W (↑U : Set _) a) =
          1 / jointAtomMass W ((↑U : Set _) ∩ ↑V) a := by
        field_simp [hV, hU, hI]
        simpa only [mul_comm (jointAtomMass W (↑V : Set _) c)] using hMul
      rw [mul_div_right_comm, div_div, hRat, one_div, inv_mul_eq_div]
  · rw [ite_eq_right h, pairMass_eq_zero_of_incompatible W U V h]
    simp

run_cmd do
  for result in #[``jointAtom, ``jointAtomMass_eq_probability, ``sum_jointAtom_agree, ``jointProjection_state_congr, ``jointProjection_comp] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
