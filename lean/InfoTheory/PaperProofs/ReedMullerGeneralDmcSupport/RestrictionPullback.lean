import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ExtrinsicOrigin

/-! Transport of joint expectations and conditional projections along a linear restriction. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open scoped BigOperators
open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Subspace (m : ℕ) := Submodule (ZMod 2) (Point m)

/-- The joint restriction along a linear isomorphism onto the subspace. -/
noncomputable def restrictJointState {m d r k : ℕ} {U : Subspace m} (e : Point d ≃ₗ[ZMod 2] U)
    (a : JointState m r k) : JointState d r k := (restrictCodeword e a.1, fun x => a.2 (e x))

private theorem jointAgree_univ_iff {m r k : ℕ} (a b : JointState m r k) :
    jointAgree Set.univ a b ↔ a = b := by
  constructor
  · intro h
    exact Prod.ext (Subtype.ext (funext fun x => (h x (Set.mem_univ x)).1))
      (funext fun x => (h x (Set.mem_univ x)).2)
  · rintro rfl x _
    exact ⟨rfl, rfl⟩

/-- The probability of every restricted joint atom equals its atom under
the actual lower-dimensional Reed–Muller law. -/
theorem sum_jointAtom_restrict {m d r k : ℕ} (W : DMC Bool (Fin k)) {U : Subspace m}
    (e : Point d ≃ₗ[ZMod 2] U) (b : JointState d r k) :
    (by classical exact ∑ a : JointState m r k, if restrictJointState e a = b then jointAtom W a else 0) =
      jointAtom W b := by
  classical
  let f (x : Point m) := if h : x ∈ U then b.1.val (e.symm ⟨x, h⟩) else 0
  let y (x : Point m) := if h : x ∈ U then b.2 (e.symm ⟨x, h⟩) else b.2 0
  have hf (x : Point d) : f (e x) = b.1.val x := by simp [f, (e x).property]
  have hy (x : Point d) : y (e x) = b.2 x := by simp [y, (e x).property]
  have hAgree (a : JointState m r k) : restrictJointState e a = b ↔
      ∀ x ∈ U, a.1.val x = f x ∧ a.2 x = y x := by
    constructor
    · intro h x hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      rw [← show (e i : Point m) = x from congrArg Subtype.val hi, hf, hy]
      exact ⟨congrFun (congrArg (fun a : JointState d r k => a.1.val) h) i, congrFun (congrArg Prod.snd h) i⟩
    · intro h
      apply Prod.ext
      · apply Subtype.ext
        funext i
        change a.1.val (e i) = b.1.val i
        exact ((h (e i) (e i).property).1).trans (hf i)
      · funext i
        change a.2 (e i) = b.2 i
        exact ((h (e i) (e i).property).2).trans (hy i)
  calc
    _ = jointRestrictionProbability (r := r) W (↑U : Set (Point m)) f y := by
      rw [← sum_jointAtom_agree W (↑U : Set (Point m)) f y]
      exact sum_congr rfl fun a _ => if_congr (hAgree a) rfl rfl
    _ = jointRestrictionProbability (r := r) W (Set.univ : Set (Point d)) b.1.val b.2 := by
      rw [jointRestrictionProbability_eq_lowerDimension W e f y, show (fun x => f (e x)) = b.1.val from funext hf,
        show (fun x => y (e x)) = b.2 from funext hy]
    _ = _ := by
      rw [← jointAtomMass_eq_probability]
      unfold jointAtomMass
      simp only [jointAgree_univ_iff, sum_ite_eq, ite_eq_left (mem_univ _)]

/-- Restriction sends every positive ambient atom to a positive atom of the
actual lower-dimensional law. -/
noncomputable def restrictJointSupport {m d r k : ℕ} (W : DMC Bool (Fin k)) {U : Subspace m}
    (e : Point d ≃ₗ[ZMod 2] U) (a : JointSupport (m := m) (r := r) W) :
    JointSupport (m := d) (r := r) W := by
  classical
  refine ⟨restrictJointState e a.val, ?_⟩
  rw [← sum_jointAtom_restrict W e]
  have hw := single_le_sum (f := fun a' : JointState m r k =>
    if restrictJointState e a' = restrictJointState e a.val then jointAtom W a' else 0)
    (fun a' _ => by split <;> first | exact jointAtom_nonneg W a' | exact le_rfl) (mem_univ a.val)
  rw [ite_eq_left rfl] at hw
  exact a.property.trans_le hw

/-- Pulling an arbitrary observable back along a linear restriction preserves its expectation. -/
theorem jointExpectation_restrict_state {m d r k : ℕ} (W : DMC Bool (Fin k)) {U : Subspace m}
    (e : Point d ≃ₗ[ZMod 2] U) (f : JointState d r k → ℝ) :
    (by classical exact ∑ a : JointState m r k, jointAtom W a * f (restrictJointState e a)) =
      (by classical exact ∑ b : JointState d r k, jointAtom W b * f b) := by
  classical
  calc
    _ = ∑ a : JointState m r k, ∑ b : JointState d r k,
        (if restrictJointState e a = b then jointAtom W a else 0) * f b := by
      apply sum_congr rfl
      intro a _
      simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left (mem_univ _)]
    _ = ∑ b : JointState d r k, (∑ a : JointState m r k,
        if restrictJointState e a = b then jointAtom W a else 0) * f b := by
      simp_rw [sum_mul]
      exact sum_comm
    _ = _ := by simp only [sum_jointAtom_restrict W e]

/-- The observable expectation identity on the two positive joint supports. -/
theorem jointExpectation_restrict_support {m d r k : ℕ} (W : DMC Bool (Fin k)) {U : Subspace m}
    (e : Point d ≃ₗ[ZMod 2] U) (f : JointSupport (m := d) (r := r) W → ℝ) :
    jointExpectation W (fun a => f (restrictJointSupport W e a)) = jointExpectation W f := by
  classical
  let g (a : JointState d r k) := if h : 0 < jointAtom W a then f ⟨a, h⟩ else 0
  have hl (a : JointSupport (m := m) (r := r) W) : f (restrictJointSupport W e a) =
      g (restrictJointState e a.val) := by
    have hp : 0 < jointAtom W (restrictJointState e a.val) := (restrictJointSupport W e a).property
    change f ⟨restrictJointState e a.val, hp⟩ = _
    simp only [g, dite_eq_left hp]
  simp_rw [hl]
  calc
    _ = ∑ a : JointState m r k, jointAtom W a * g (restrictJointState e a) := jointExpectation_ambient W _
    _ = ∑ a : JointState d r k, jointAtom W a * g a := jointExpectation_restrict_state W e g
    _ = jointExpectation W (fun a : JointSupport (m := d) (r := r) W => g a.val) := (jointExpectation_ambient W g).symm
    _ = _ := by
      congr 1
      funext a
      simp only [g, dite_eq_left a.property]

private theorem jointAgree_restrict_state {m d r k : ℕ} {U : Subspace m} (e : Point d ≃ₗ[ZMod 2] U)
    (V : Subspace d) (a a' : JointState m r k) :
    jointAgree (↑V : Set (Point d)) (restrictJointState e a) (restrictJointState e a') ↔
      jointAgree (↑(V.map (U.subtype.comp e.toLinearMap)) : Set (Point m)) a a' := by
  constructor
  · rintro h x ⟨i, hi, rfl⟩
    exact h i hi
  · intro h i hi
    exact h (e i) ⟨i, hi, rfl⟩

/-- Conditioning a pulled-back observable on a subspace of the restricted
coordinates agrees with conditioning in the lower-dimensional law. -/
theorem jointProjection_restrict_state {m d r k : ℕ} (W : DMC Bool (Fin k)) {U : Subspace m}
    (e : Point d ≃ₗ[ZMod 2] U) (V : Subspace d) (f : JointState d r k → ℝ) (a : JointState m r k) :
    jointProjection W (↑(V.map (U.subtype.comp e.toLinearMap)) : Set (Point m))
      (fun b => f (restrictJointState e b)) a =
      jointProjection W (↑V : Set (Point d)) f (restrictJointState e a) := by
  classical
  let h₁ (b : JointState d r k) :=
    if jointAgree (↑V : Set (Point d)) (restrictJointState e a) b then f b else 0
  let h₀ (b : JointState d r k) : ℝ :=
    if jointAgree (↑V : Set (Point d)) (restrictJointState e a) b then 1 else 0
  simp only [jointProjection, jointAtomMass, ← jointAgree_restrict_state e V a]
  have hNum := jointExpectation_restrict_state W e h₁
  have hDen := jointExpectation_restrict_state W e h₀
  simp only [h₁, mul_ite, mul_zero] at hNum
  simp only [h₀, mul_ite, mul_one, mul_zero] at hDen
  rw [hNum, hDen]

/-- The projection transport as an identity on the positive joint supports. -/
theorem supportProjection_restrict_support {m d r k : ℕ} (W : DMC Bool (Fin k)) {U : Subspace m}
    (e : Point d ≃ₗ[ZMod 2] U) (V : Subspace d) (f : JointSupport (m := d) (r := r) W → ℝ) :
    supportProjection W (↑(V.map (U.subtype.comp e.toLinearMap)) : Set (Point m))
      (fun a => f (restrictJointSupport W e a)) =
      fun a => supportProjection W (↑V : Set (Point d)) f (restrictJointSupport W e a) := by
  classical
  let g (a : JointState d r k) := if h : 0 < jointAtom W a then f ⟨a, h⟩ else 0
  have hg : f = fun a : JointSupport (m := d) (r := r) W => g a.val :=
    funext fun a => by simp only [g, dite_eq_left a.property]
  rw [hg]
  funext a
  calc
    _ = jointProjection W (↑(V.map (U.subtype.comp e.toLinearMap)) : Set (Point m))
        (fun b => g (restrictJointState e b)) a.val :=
      supportProjection_ambient W _ (fun b => g (restrictJointState e b)) a
    _ = jointProjection W (↑V : Set (Point d)) g (restrictJointState e a.val) :=
      jointProjection_restrict_state W e V g a.val
    _ = _ := (supportProjection_ambient W (↑V : Set (Point d)) g (restrictJointSupport W e a)).symm

run_cmd do
  for result in #[``sum_jointAtom_restrict, ``jointExpectation_restrict_state, ``jointExpectation_restrict_support,
      ``jointProjection_restrict_state, ``supportProjection_restrict_support] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
