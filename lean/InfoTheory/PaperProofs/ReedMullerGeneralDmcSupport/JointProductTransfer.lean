import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.LatticeDecomposition
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ProductMarginal
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.ProductHypercontractivity

/-! Transfer of observables from the Reed–Muller law to the independent product law. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Subspace (m : ℕ) := Submodule (ZMod 2) (Point m)

/-- The alphabet of positive one-site joint atoms. -/
abbrev SiteAlphabet {k : ℕ} (W : DMC Bool (Fin k)) := PositiveAtoms (uniformJointSiteLaw W)

/-- The support of the independent uniform-input and memoryless-output law. -/
abbrev ProductConfig (m : ℕ) {k : ℕ} (W : DMC Bool (Fin k)) := Point m → SiteAlphabet W

private noncomputable local instance (m r k : ℕ) (W : DMC Bool (Fin k)) :
    Fintype (JointSupport (m := m) (r := r) W) := Fintype.ofFinite _

/-- A positive joint RM state gives a configuration of positive one-site
atoms. -/
noncomputable def jointSiteConfig {m r k : ℕ} (W : DMC Bool (Fin k)) (a : JointSupport (m := m) (r := r) W) :
    ProductConfig m W := by
  classical
  intro i
  let z := (a.val.1.val i, a.val.2 i)
  refine ⟨z, mul_pos (by norm_num) (lt_of_le_of_ne (W.nonneg _ _) fun h => ?_)⟩
  have hz : (∏ x : Point m, W.trans (decide (a.val.1.val x = 1)) (a.val.2 x)) = 0 :=
    prod_eq_zero (mem_univ i) h.symm
  have ha := a.property
  simp only [jointAtom, hz, mul_zero, lt_irrefl] at ha

/-- A canonical full configuration agreeing with the prescribed restriction. -/
noncomputable def fillRestriction {m k : ℕ} {W : DMC Bool (Fin k)} (U : Subspace m)
    (u : U → SiteAlphabet W) (x : Point m) : SiteAlphabet W := by
  classical
  exact if h : x ∈ U then u ⟨x, h⟩ else u ⟨0, U.zero_mem⟩

/-- The full configuration agrees on the prescribed sites. -/
theorem fillRestriction_eq {m k : ℕ} {W : DMC Bool (Fin k)} (U : Subspace m)
    (u : U → SiteAlphabet W) (x : U) : fillRestriction U u x = u x := by
  exact dite_eq_left x.property

/-- The actual probability of a restriction label under the joint law. -/
noncomputable def restrictedJointMass {m r k : ℕ} (W : DMC Bool (Fin k)) (U : Subspace m)
    (u : U → SiteAlphabet W) : ℝ := by
  classical
  exact ∑ a : JointSupport (m := m) (r := r) W,
    if (fun x : U => jointSiteConfig W a x) = u then jointAtom W a.val else 0

/-- Every positive product restriction on a subspace of dimension at most
the code order has exactly its product mass among the RM states. -/
theorem restrictedJointMass_eq_product {m r k : ℕ} (W : DMC Bool (Fin k)) (U : Subspace m)
    (hU : Module.finrank (ZMod 2) U ≤ r) (u : U → SiteAlphabet W) :
    restrictedJointMass (r := r) W U u =
      (by classical exact ∏ x : U, (uniformJointSiteLaw W).pmf (u x).val) := by
  classical
  let f (x : Point m) := (fillRestriction U u x).val.1
  let y (x : Point m) := (fillRestriction U u x).val.2
  let A (a : JointState m r k) := ∀ x ∈ U, a.1.val x = f x ∧ a.2 x = y x
  have hLabel (a : JointSupport (m := m) (r := r) W) :
      (fun x : U => jointSiteConfig W a x) = u ↔ A a.val := by
    constructor
    · intro h x hx
      have he := congrArg Subtype.val (congrFun h (⟨x, hx⟩ : U))
      rw [← fillRestriction_eq U u (⟨x, hx⟩ : U)] at he
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · intro h
      funext x
      apply Subtype.ext
      change (a.val.1.val x, a.val.2 x) = (u x).val
      rw [← fillRestriction_eq U u x]
      exact Prod.ext (h x x.property).1 (h x x.property).2
  unfold restrictedJointMass
  simp_rw [if_congr (hLabel _) rfl rfl]
  calc
    _ = ∑ a ∈ univ.filter (fun a : JointState m r k => 0 < jointAtom W a),
        if A a then jointAtom W a else 0 :=
      (sum_subtype _ (fun a => by simp) _).symm
    _ = ∑ a : JointState m r k, if A a then jointAtom W a else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases h : 0 < jointAtom W a
      · rw [ite_eq_left h]
      · have hz : jointAtom W a = 0 := le_antisymm (le_of_not_gt h) (jointAtom_nonneg W a)
        simp [hz]
    _ = jointRestrictionProbability (r := r) W (↑U : Set _) f y := sum_jointAtom_agree W (↑U : Set _) f y
    _ = _ := by
      rw [jointRestrictionProbability_eq_product W U hU f y]
      apply prod_congr rfl
      intro x _
      dsimp [f, y]
      rw [fillRestriction_eq]

/-- Each product restriction in a low-dimensional subspace is realized by
an ambient RM state of strictly positive mass. -/
theorem exists_jointRestriction_of_productConfig {m r k : ℕ} (W : DMC Bool (Fin k)) (U : Subspace m)
    (hU : Module.finrank (ZMod 2) U ≤ r) (u : U → SiteAlphabet W) :
    ∃ a : JointSupport (m := m) (r := r) W, (fun x : U => jointSiteConfig W a x) = u := by
  classical
  have h : 0 < restrictedJointMass (r := r) W U u := by
    rw [restrictedJointMass_eq_product W U hU u]
    exact prod_pos fun x _ => (u x).property
  by_contra! he
  have hz : restrictedJointMass (r := r) W U u = 0 :=
    sum_eq_zero fun a _ => ite_eq_right (he a)
  rw [hz] at h
  exact lt_irrefl _ h

/-- The product expectation, indexed by the actual coordinate space rather
than by an arbitrary enumeration of the sites. -/
noncomputable def configExpectation {m k : ℕ} (W : DMC Bool (Fin k)) (f : ProductConfig m W → ℝ) : ℝ :=
  ∑ z, (∏ x, (uniformJointSiteLaw W).pmf (z x).val) * f z

/-- The actual expectation of a function on the positive joint support. -/
noncomputable def jointExpectation {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) : ℝ :=
  ∑ a, jointAtom W a.val * f a

private theorem configRestriction_mass {m k : ℕ} (W : DMC Bool (Fin k)) (U : Subspace m)
    (u : U → SiteAlphabet W) :
    (by classical exact ∑ a : ProductConfig m W, if (fun x : U => a x) = u then
        ∏ x, (uniformJointSiteLaw W).pmf (a x).val else 0) =
      (by classical exact ∏ x : U, (uniformJointSiteLaw W).pmf (u x).val) := by
  classical
  let w := positiveAtomLaw (uniformJointSiteLaw W)
  let z := fillRestriction U u
  calc
    _ = ∑ a : ProductConfig m W, ∏ i : Point m, if i ∈ U → a i = z i then w.pmf (a i) else 0 := by
      apply sum_congr rfl
      intro a _
      have he : (fun x : U => a x) = u ↔ ∀ i ∈ U, a i = z i := by
        constructor
        · intro h i hi
          exact (congrFun h (⟨i, hi⟩ : U)).trans (fillRestriction_eq U u ⟨i, hi⟩).symm
        · intro h
          funext i
          exact (h i i.property).trans (fillRestriction_eq U u i)
      rw [if_congr he rfl rfl, Fintype.prod_ite_zero]
      rfl
    _ = ∏ i : Point m, ∑ a : SiteAlphabet W, if i ∈ U → a = z i then w.pmf a else 0 :=
      (Fintype.prod_sum (fun i a => if i ∈ U → a = z i then w.pmf a else 0)).symm
    _ = ∏ i ∈ univ.filter (fun i : Point m => i ∈ U), w.pmf (z i) := by
      rw [prod_filter]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ U
      · simp only [hi, true_implies, ite_true, sum_ite_eq', mem_univ]
      · simp only [hi, false_implies, ite_true, ite_false, w.sum_one]
    _ = _ := by
      rw [prod_subtype (p := fun i => i ∈ U) _ (fun i => by simp)]
      exact prod_congr rfl fun i _ => congrArg w.pmf (fillRestriction_eq U u i)

private theorem sum_grouped {A B : Type*} [Fintype A] [Fintype B]
    (μ : A → ℝ) (r : A → B) (g : B → ℝ) :
    (∑ a, μ a * g (r a)) = (by classical exact ∑ b, (∑ a, if r a = b then μ a else 0) * g b) := by
  classical
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [ite_mul, zero_mul]
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]

/-- Expectations of every observable of a low-dimensional restriction agree
under the actual joint Reed–Muller law and the independent product law. -/
theorem jointExpectation_eq_configExpectation_of_usesSubspace {m r k : ℕ} (W : DMC Bool (Fin k))
    (U : Subspace m) (hU : Module.finrank (ZMod 2) U ≤ r) (g : (U → SiteAlphabet W) → ℝ) :
    jointExpectation (m := m) (r := r) W
      (fun a => g (fun x : U => jointSiteConfig W a (x : Point m))) =
      configExpectation (m := m) W (fun a => g (fun x : U => a (x : Point m))) := by
  classical
  let μ (a : JointSupport (m := m) (r := r) W) := jointAtom W a.val
  let j (a : JointSupport (m := m) (r := r) W) (x : U) := jointSiteConfig W a (x : Point m)
  let π (a : ProductConfig m W) := ∏ x, (uniformJointSiteLaw W).pmf (a x).val
  let p (a : ProductConfig m W) (x : U) := a (x : Point m)
  change (∑ a, μ a * g (j a)) = ∑ a, π a * g (p a)
  rw [sum_grouped μ j g, sum_grouped π p g]
  apply sum_congr rfl
  intro u _
  congr 1
  have hμ : (∑ a, @ite ℝ (j a = u) (Classical.propDecidable _) (μ a) 0) =
      restrictedJointMass (r := r) W U u := by
    unfold restrictedJointMass
    apply sum_congr rfl
    intro a _
    simp only [j, μ]
  have hπ : (∑ a, @ite ℝ (p a = u) (Classical.propDecidable _) (π a) 0) =
      (∏ x : U, (uniformJointSiteLaw W).pmf (u x).val) := by
    rw [← configRestriction_mass W U u]
    apply sum_congr rfl
    intro a _
    simp only [p, π]
  exact hμ.trans ((restrictedJointMass_eq_product W U hU u).trans hπ.symm)

run_cmd do
  for result in #[``restrictedJointMass_eq_product, ``exists_jointRestriction_of_productConfig,
      ``jointExpectation_eq_configExpectation_of_usesSubspace] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
