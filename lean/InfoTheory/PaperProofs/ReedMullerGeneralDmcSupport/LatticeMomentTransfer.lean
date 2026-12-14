import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.JointProductTransfer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact lattice moments on the Reed–Muller joint law and on its product comparison law. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Subspace (m : ℕ) := Submodule (ZMod 2) (Point m)

private abbrev LowSubspace (m d : ℕ) := {L : Subspace m // Module.finrank (ZMod 2) L ≤ d}

noncomputable local instance (m d : ℕ) : Fintype (LowSubspace m d) := by
  classical
  letI : Finite (Subspace m) :=
    Finite.of_injective (fun L : Subspace m => (L : Set (Point m))) SetLike.coe_injective
  exact Fintype.ofFinite _

private theorem jointAgree_of_config_eq {m r k : ℕ} (W : DMC Bool (Fin k)) (L : Subspace m)
    {a b : JointSupport (m := m) (r := r) W}
    (h : (fun x : L => jointSiteConfig W a x) = fun x : L => jointSiteConfig W b x) :
    jointAgree (↑L : Set _) a.val b.val := by
  intro x hx
  have he := congrArg Subtype.val (congrFun h (⟨x, hx⟩ : L))
  exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩

/-- Extend a component using only its subspace coordinates; positive
product labels on that subspace all occur in the original joint law. -/
noncomputable def extendedLatticeComponent {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (L : Subspace m)
    (hL : Module.finrank (ZMod 2) L ≤ r) (z : ProductConfig m W) : ℝ :=
  rmLatticeComponent W f L (exists_jointRestriction_of_productConfig W L hL fun x => z x).choose

/-- The product extension agrees with the original component on the
positive joint states. -/
theorem extendedLatticeComponent_on_joint {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (L : Subspace m)
    (hL : Module.finrank (ZMod 2) L ≤ r) (a : JointSupport (m := m) (r := r) W) :
    extendedLatticeComponent W f L hL (jointSiteConfig W a) = rmLatticeComponent W f L a := by
  unfold extendedLatticeComponent
  apply rmLatticeComponent_congr
  exact jointAgree_of_config_eq W L (exists_jointRestriction_of_productConfig W L hL _).choose_spec

/-- Product configurations that agree on the indexing subspace have the
same extended component. -/
theorem extendedLatticeComponent_congr {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (L : Subspace m)
    (hL : Module.finrank (ZMod 2) L ≤ r) {z z' : ProductConfig m W} (h : ∀ x ∈ L, z x = z' x) :
    extendedLatticeComponent W f L hL z = extendedLatticeComponent W f L hL z' := by
  unfold extendedLatticeComponent
  apply rmLatticeComponent_congr
  apply jointAgree_of_config_eq W L
  rw [(exists_jointRestriction_of_productConfig W L hL fun x => z x).choose_spec,
    (exists_jointRestriction_of_productConfig W L hL fun x => z' x).choose_spec]
  exact funext fun x => h x x.property

/-- The sum of the joint lattice components of dimension at most `d`. -/
noncomputable def lowLatticeSum {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (d : ℕ) (a : JointSupport (m := m) (r := r) W) : ℝ :=
  ∑ L : LowSubspace m d, rmLatticeComponent W f L.val a

/-- The subtype-indexed low moment sum is the original low-dimensional
orthogonal component sum. -/
theorem lowLatticeSum_eq_observable {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (d : ℕ) :
    lowLatticeSum W f d = lowLatticeObservable W f d := by
  classical
  funext a
  unfold lowLatticeSum lowLatticeObservable
  rw [Finset.sum_apply a _ (rmLatticeComponent W f)]
  refine (sum_subtype (p := fun L : Subspace m => Module.finrank (ZMod 2) L ≤ d)
    _ ?_ (fun L => rmLatticeComponent W f L a)).symm
  intro L
  simp

/-- The sum of the corresponding independently extended site functions. -/
noncomputable def lowLatticeProductSum {m r k : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (d : ℕ) (hd : d ≤ r) (z : ProductConfig m W) : ℝ :=
  ∑ L : LowSubspace m d, extendedLatticeComponent W f L.val (L.property.trans hd) z

private theorem finrank_finset_sup_le {m d : ℕ} {I : Type*} (s : Finset I)
    (L : I → Subspace m) (h : ∀ i, Module.finrank (ZMod 2) (L i) ≤ d) :
    Module.finrank (ZMod 2) (s.sup L : Subspace m) ≤ s.card * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sup_insert, card_insert_of_notMem ha, Nat.add_mul, one_mul]
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq (L a) (s.sup L)
      exact (show Module.finrank (ZMod 2) ↥(L a ⊔ s.sup L) ≤
        Module.finrank (ZMod 2) (L a) + Module.finrank (ZMod 2) ↥(s.sup L) by omega).trans
        (by simpa only [Nat.add_comm d] using Nat.add_le_add (h a) ih)

private theorem lattice_product_term_transfer {m r k d e : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (hd : d ≤ r) (he : e * d ≤ r)
    (L : Fin e → LowSubspace m d) :
    jointExpectation W (fun a => ∏ j, rmLatticeComponent W f (L j).val a) =
      configExpectation W (fun z =>
        ∏ j, extendedLatticeComponent W f (L j).val ((L j).property.trans hd) z) := by
  classical
  let S : Subspace m := (univ : Finset (Fin e)).sup fun j => (L j).val
  have hS : Module.finrank (ZMod 2) S ≤ r := by
    apply le_trans (finrank_finset_sup_le univ (fun j => (L j).val) (fun j => (L j).property))
    simpa using he
  have hLS (j : Fin e) : (L j).val ≤ S := Finset.le_sup (f := fun j => (L j).val) (mem_univ j)
  let g (u : S → SiteAlphabet W) :=
    ∏ j, extendedLatticeComponent W f (L j).val ((L j).property.trans hd) (fillRestriction S u)
  have hg (z : ProductConfig m W) :
      g (fun x : S => z x) =
        ∏ j, extendedLatticeComponent W f (L j).val ((L j).property.trans hd) z := by
    apply prod_congr rfl
    intro j _
    apply extendedLatticeComponent_congr
    intro x hx
    exact fillRestriction_eq S (fun x : S => z x) ⟨x, hLS j hx⟩
  have hμ := jointExpectation_eq_configExpectation_of_usesSubspace (r := r) W S hS g
  simp_rw [hg, extendedLatticeComponent_on_joint] at hμ
  exact hμ

private theorem sum_pow_eq {I : Type*} [Fintype I] (g : I → ℝ) (e : ℕ) :
    (∑ j, g j) ^ e = ∑ L : Fin e → I, ∏ j, g (L j) := by
  calc
    _ = ∏ _ : Fin e, ∑ j, g j := by simp
    _ = _ := Fintype.prod_sum (fun _ : Fin e => g)

private theorem jointExpectation_sum {I : Type*} [Fintype I] {m r k : ℕ}
    (W : DMC Bool (Fin k)) (f : I → JointSupport (m := m) (r := r) W → ℝ) :
    jointExpectation W (fun a => ∑ j, f j a) = ∑ j, jointExpectation W (f j) := by
  classical
  unfold jointExpectation
  simp_rw [mul_sum]
  exact sum_comm

private theorem configExpectation_sum {I : Type*} [Fintype I] {m k : ℕ}
    (W : DMC Bool (Fin k)) (f : I → ProductConfig m W → ℝ) :
    configExpectation W (fun a => ∑ j, f j a) = ∑ j, configExpectation W (f j) := by
  classical
  unfold configExpectation
  simp_rw [mul_sum]
  exact sum_comm

/-- The low lattice sum has the same `e`th moment as its product
extension whenever any `e` summands span dimension at most the code order.
In particular `4 * d ≤ r` gives both manuscript moments. -/
theorem lowLatticeSum_moment_eq_product {m r k d e : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (hd : d ≤ r) (he : e * d ≤ r) :
    jointExpectation W (fun a => lowLatticeSum W f d a ^ e) =
      configExpectation W (fun z => lowLatticeProductSum W f d hd z ^ e) := by
  classical
  simp only [lowLatticeSum, lowLatticeProductSum, sum_pow_eq]
  rw [jointExpectation_sum, configExpectation_sum]
  exact sum_congr rfl fun L _ => lattice_product_term_transfer W f hd he L

private theorem configExpectation_reindex {m k : ℕ} (W : DMC Bool (Fin k))
    (e : Point m ≃ Fin (Fintype.card (Point m))) (f : ProductConfig m W → ℝ) :
    configExpectation W f = productExpectation (positiveAtomLaw (uniformJointSiteLaw W))
      (fun z => f fun x => z (e x)) := by
  classical
  let E := e.symm.arrowCongr (Equiv.refl (SiteAlphabet W))
  unfold configExpectation productExpectation productWeight
  refine (E.sum_comp (fun a : ProductConfig m W =>
    (∏ x, (uniformJointSiteLaw W).pmf (a x).val) * f a)).symm.trans ?_
  apply sum_congr rfl
  intro z _
  change (∏ x : Point m, (uniformJointSiteLaw W).pmf (z (e x)).val) * f (fun x => z (e x)) = _
  rw [e.prod_comp (fun j => (uniformJointSiteLaw W).pmf (z j).val)]
  rfl

private theorem lowLatticeProductSum_degree {m r k d : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (hd : d ≤ r)
    (e : Point m ≃ Fin (Fintype.card (Point m))) :
    HasSiteDegree (2 ^ d) (fun z => lowLatticeProductSum W f d hd fun x => z (e x)) := by
  classical
  let t := Fintype.card (LowSubspace m d)
  let a : Fin t ≃ LowSubspace m d := (Fintype.equivFin (LowSubspace m d)).symm
  let sites (j : Fin t) : Finset (Fin (Fintype.card (Point m))) :=
    (univ : Finset (a j).val).map ((Function.Embedding.subtype _).trans e.toEmbedding)
  let g (j : Fin t) (z : Fin (Fintype.card (Point m)) → SiteAlphabet W) :=
    extendedLatticeComponent W f (a j).val ((a j).property.trans hd) (fun x => z (e x))
  refine ⟨t, sites, g, fun j => ⟨?_, ?_⟩, ?_⟩
  · rw [show (sites j).card = Fintype.card (a j).val by simp [sites]]
    let eL : (a j).val ≃ Point (Module.finrank (ZMod 2) (a j).val) :=
      (Module.finBasis (ZMod 2) (a j).val).equivFun.toEquiv
    rw [Fintype.card_congr eL, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (a j).property
  · intro x y h
    apply extendedLatticeComponent_congr
    intro v hv
    exact h (e v) (mem_map.mpr ⟨⟨v, hv⟩, mem_univ _, rfl⟩)
  · intro z
    exact (a.sum_comp (fun L => extendedLatticeComponent W f L.val (L.property.trans hd)
      fun x => z (e x))).symm

/-- The low-dimensional lattice sum on the actual joint law satisfies the
product hypercontractive estimate when four indexing subspaces fit in the code order. -/
theorem lowLatticeSum_hypercontractive {m r k d : ℕ} (W : DMC Bool (Fin k))
    (f : JointSupport (m := m) (r := r) W → ℝ) (h : 4 * d ≤ r) :
    Real.sqrt (jointExpectation W (fun a => lowLatticeSum W f d a ^ 4)) ≤
      productHypercontractiveConstant (minimumPositiveAtom (uniformJointSiteLaw W)) ^ (2 ^ d) *
      jointExpectation W (fun a => lowLatticeSum W f d a ^ 2) := by
  classical
  have hd : d ≤ r := by omega
  let e := Fintype.equivFin (Point m)
  rw [lowLatticeSum_moment_eq_product W f hd h,
    lowLatticeSum_moment_eq_product W f hd (show 2 * d ≤ r by omega),
    configExpectation_reindex W e, configExpectation_reindex W e]
  exact elementary_product_hypercontractivity_on_support (uniformJointSiteLaw W) _
    (lowLatticeProductSum_degree W f hd e)

run_cmd do
  for result in #[``extendedLatticeComponent_on_joint, ``extendedLatticeComponent_congr,
      ``lowLatticeSum_moment_eq_product, ``lowLatticeSum_eq_observable, ``lowLatticeSum_hypercontractive] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
