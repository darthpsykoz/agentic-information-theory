import InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc
import Mathlib.LinearAlgebra.Projection

/-!
# Gluing two Reed–Muller restrictions

A linear projection that fixes one subspace and preserves the other gives a
Reed–Muller extension of two compatible restrictions. Substitution preserves
the degree bound because binary evaluation makes repeated variables idempotent.
-/

open scoped BigOperators

namespace InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open InfoTheory.Known.Certificates.ReedMullerCapacityGeneralDmc (reedMullerCode_mono)

private abbrev Point (m : ℕ) := Fin m → ZMod 2

private theorem monomial_mul {m : ℕ} (S T : Finset (Fin m)) :
    rmMonomial m S * rmMonomial m T = rmMonomial m (S ∪ T) := by
  have idempotent : ∀ b : ZMod 2, b * b = b := by decide
  ext x
  change (∏ i ∈ S, x i) * (∏ i ∈ T, x i) = ∏ i ∈ S ∪ T, x i
  rw [← Finset.prod_union_inter]
  rw [← Finset.prod_sdiff (show S ∩ T ⊆ S ∪ T from inf_le_left.trans le_sup_left)]
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp only [idempotent]

private theorem word_mul_mem {m r s : ℕ} {f g : Point m → ZMod 2}
    (hf : f ∈ reedMullerCode m r) (hg : g ∈ reedMullerCode m s) :
    f * g ∈ reedMullerCode m (r + s) := by
  refine Submodule.span_induction₂
    (p := fun f g _ _ => f * g ∈ reedMullerCode m (r + s)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
  · rintro _ _ ⟨S, hS, rfl⟩ ⟨T, hT, rfl⟩
    rw [monomial_mul]
    exact Submodule.subset_span
      ⟨S ∪ T, (Finset.card_union_le S T).trans (Nat.add_le_add hS hT), rfl⟩
  · intro g _
    simp
  · intro f _
    simp
  · intro f g h _ _ _ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro f g h _ _ _ h₁ h₂
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro a f g _ _ h
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ h
  · intro a f g _ _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ h

private theorem one_mem (m : ℕ) : (1 : Point m → ZMod 2) ∈ reedMullerCode m 0 :=
  Submodule.subset_span ⟨∅, by simp, by ext x; simp [rmMonomial]⟩

private theorem linearForm_mem {m : ℕ} (L : Point m →ₗ[ZMod 2] ZMod 2) :
    (L : Point m → ZMod 2) ∈ reedMullerCode m 1 := by
  classical
  let b := Pi.basisFun (ZMod 2) (Fin m)
  have h : (L : Point m → ZMod 2) =
      ∑ i : Fin m, L (b i) • rmMonomial m {i} := by
    ext x
    have hx := congrArg L (b.sum_repr x)
    simpa [b, rmMonomial, Finset.sum_apply, map_sum, map_smul, smul_eq_mul, mul_comm] using hx.symm
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨{i}, by simp, rfl⟩)

private theorem prod_mem {m : ℕ} (S : Finset (Fin m)) (v : Fin m → Point m → ZMod 2)
    (hv : ∀ i, v i ∈ reedMullerCode m 1) :
    (∏ i ∈ S, v i) ∈ reedMullerCode m S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem m
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_comm]
    exact word_mul_mem (hv i) ih

/-- Precomposition by a linear map preserves the degree bound in the frozen RM code. -/
theorem reedMullerCode_comp_linear {m r : ℕ} {f : Point m → ZMod 2}
    (hf : f ∈ reedMullerCode m r) (p : Point m →ₗ[ZMod 2] Point m) :
    (fun x => f (p x)) ∈ reedMullerCode m r := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    apply reedMullerCode_mono m hS
    have h : (fun x => rmMonomial m S (p x)) = ∏ i ∈ S, fun x => p x i := by
      funext x
      simp only [rmMonomial, Finset.prod_apply]
    rw [h]
    exact prod_mem S _ (fun i => linearForm_mem ((LinearMap.proj i).comp p))
  · exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    exact Submodule.add_mem _ hf hg
  · intro a f _ hf
    exact Submodule.smul_mem _ a hf

private theorem exists_projection_preserving {m : ℕ}
    (U V : Submodule (ZMod 2) (Point m)) :
    ∃ p : Point m →ₗ[ZMod 2] Point m,
      (∀ x, p x ∈ U) ∧ (∀ x ∈ U, p x = x) ∧ (∀ x ∈ V, p x ∈ U ⊓ V) := by
  obtain ⟨Q, hdisjoint, hsum⟩ :=
    IsModularLattice.exists_disjoint_and_sup_eq (show U ⊓ V ≤ V from inf_le_right)
  have hQV : Q ≤ V := hsum ▸ le_sup_right
  have hQU : Disjoint Q U := by
    rw [disjoint_iff_inf_le]
    calc
      Q ⊓ U ≤ Q ⊓ (U ⊓ V) := le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hQV))
      _ ≤ ⊥ := disjoint_iff_inf_le.mp hdisjoint.symm
  obtain ⟨K, hQK, hKU⟩ := hQU.exists_isCompl
  let p := U.projection K hKU.symm
  refine ⟨p, Submodule.projection_apply_mem hKU.symm,
    fun _ hx => Submodule.projection_apply_of_mem_left hKU.symm hx, ?_⟩
  intro x hx
  rw [← hsum, Submodule.mem_sup] at hx
  obtain ⟨u, hu, q, hq, rfl⟩ := hx
  have hpq : p q = 0 := Submodule.projection_apply_of_mem_right hKU.symm (hQK hq)
  have hpu : p u = u := Submodule.projection_apply_of_mem_left hKU.symm hu.1
  rw [map_add, hpu, hpq, add_zero]
  exact hu

/-- Compatible restrictions of two degree-bounded words to arbitrary linear subspaces
extend to one word of the same degree bound. -/
theorem reedMullerCode_glue {m r : ℕ} (U V : Submodule (ZMod 2) (Point m))
    {f g : Point m → ZMod 2}
    (hf : f ∈ reedMullerCode m r) (hg : g ∈ reedMullerCode m r)
    (hfg : ∀ x ∈ U ⊓ V, f x = g x) :
    ∃ h ∈ reedMullerCode m r, (∀ x ∈ U, h x = f x) ∧ (∀ x ∈ V, h x = g x) := by
  obtain ⟨p, _, hU, hV⟩ := exists_projection_preserving U V
  refine ⟨fun x => f (p x) + g x - g (p x),
    Submodule.sub_mem _ (Submodule.add_mem _ (reedMullerCode_comp_linear hf p) hg)
      (reedMullerCode_comp_linear hg p), ?_, ?_⟩
  · intro x hx
    change f (p x) + g x - g (p x) = f x
    rw [hU x hx, add_sub_cancel_right]
  · intro x hx
    change f (p x) + g x - g (p x) = g x
    rw [hfg (p x) (hV x hx), add_comm, add_sub_cancel_right]

/-- Words in the frozen code with a prescribed restriction. -/
def restrictionFiber {m r : ℕ} (U : Submodule (ZMod 2) (Point m))
    (f : Point m → ZMod 2) : Set (reedMullerCode m r) :=
  {c | ∀ x ∈ U, c.val x = f x}

/-- The cross-multiplied conditional independence identity for the restrictions
of a uniform Reed–Muller word. All cardinalities are finite and the identity
also covers empty fibers. -/
theorem restrictionFiber_card_mul {m r : ℕ} (U V : Submodule (ZMod 2) (Point m))
    (f g : Point m → ZMod 2) (hfg : ∀ x ∈ U ⊓ V, f x = g x) :
    Nat.card (restrictionFiber (r := r) U f) * Nat.card (restrictionFiber (r := r) V g) =
      Nat.card (restrictionFiber (r := r) U f ∩ restrictionFiber (r := r) V g : Set _) *
        Nat.card (restrictionFiber (r := r) (U ⊓ V) f) := by
  obtain ⟨p, hp, hU, hV⟩ := exists_projection_preserving U V
  let mix (a b : reedMullerCode m r) : reedMullerCode m r :=
    ⟨fun x => a.val (p x) + b.val x - b.val (p x),
      Submodule.sub_mem _ (Submodule.add_mem _ (reedMullerCode_comp_linear a.property p) b.property)
        (reedMullerCode_comp_linear b.property p)⟩
  have mix_U (a b : reedMullerCode m r) (x : Point m) (hx : x ∈ U) :
      (mix a b).val x = a.val x := by
    change a.val (p x) + b.val x - b.val (p x) = a.val x
    rw [hU x hx, add_sub_cancel_right]
  have mix_V (a b : reedMullerCode m r) (x : Point m) (hx : x ∈ V)
      (hab : ∀ z ∈ U ⊓ V, a.val z = b.val z) : (mix a b).val x = b.val x := by
    change a.val (p x) + b.val x - b.val (p x) = b.val x
    rw [hab (p x) (hV x hx), add_comm, add_sub_cancel_right]
  have mix_mix (a b : reedMullerCode m r) : mix (mix a b) (mix b a) = a := by
    apply Subtype.ext
    funext x
    change (mix a b).val (p x) + (mix b a).val x - (mix b a).val (p x) = a.val x
    rw [mix_U a b (p x) (hp x), mix_U b a (p x) (hp x)]
    change a.val (p x) + (b.val (p x) + a.val x - a.val (p x)) - b.val (p x) = a.val x
    abel
  let A := restrictionFiber (r := r) U f
  let B := restrictionFiber (r := r) V g
  let J := restrictionFiber (r := r) (U ⊓ V) f
  let toJoint (pair : A × B) : (A ∩ B : Set _) × J := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := pair
    have hab (x : Point m) (hx : x ∈ U ⊓ V) : a.val x = b.val x :=
      (ha x hx.1).trans ((hfg x hx).trans (hb x hx.2).symm)
    refine ⟨⟨mix a b, ⟨?_, ?_⟩⟩, ⟨mix b a, ?_⟩⟩
    · intro x hx
      exact (mix_U a b x hx).trans (ha x hx)
    · intro x hx
      exact (mix_V a b x hx hab).trans (hb x hx)
    · intro x hx
      exact (mix_U b a x hx.1).trans ((hb x hx.2).trans (hfg x hx).symm)
  let fromJoint (pair : (A ∩ B : Set _) × J) : A × B := by
    obtain ⟨⟨c, hcU, hcV⟩, ⟨d, hd⟩⟩ := pair
    have hdc (x : Point m) (hx : x ∈ U ⊓ V) : d.val x = c.val x :=
      (hd x hx).trans (hcU x hx.1).symm
    refine ⟨⟨mix c d, ?_⟩, ⟨mix d c, ?_⟩⟩
    · intro x hx
      exact (mix_U c d x hx).trans (hcU x hx)
    · intro x hx
      exact (mix_V d c x hx hdc).trans (hcV x hx)
  let e : A × B ≃ (A ∩ B : Set _) × J :=
    { toFun := toJoint
      invFun := fromJoint
      left_inv := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        exact Prod.ext (Subtype.ext (mix_mix a b)) (Subtype.ext (mix_mix b a))
      right_inv := by
        rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
        exact Prod.ext (Subtype.ext (mix_mix c d)) (Subtype.ext (mix_mix d c)) }
  simpa only [Nat.card_prod] using Nat.card_congr e

private noncomputable def restrictionSites {m : ℕ} (S : Set (Point m)) :
    Finset (Point m) := by
  classical
  exact Finset.univ.filter (· ∈ S)

/-- Uniform-codeword mass times the restricted memoryless likelihood. Here the
same ambient word and output label can specify all four restrictions. -/
noncomputable def jointRestrictionMass {m r k : ℕ} (W : InfoTheory.DMC Bool (Fin k))
    (S : Set (Point m)) (f : Point m → ZMod 2) (y : Point m → Fin k) : ℝ := by
  exact (Nat.card {c : reedMullerCode m r | ∀ x ∈ S, c.val x = f x} : ℝ) /
    (Nat.card (reedMullerCode m r) : ℝ) *
    ∏ x ∈ restrictionSites S, W.trans (decide (f x = 1)) (y x)

/-- Exact atom factorization for the joint word and output restrictions on two
linear subspaces, in cross-multiplied form to include zero-mass observations. -/
theorem jointRestrictionMass_mul {m r k : ℕ} (W : InfoTheory.DMC Bool (Fin k))
    (U V : Submodule (ZMod 2) (Point m)) (f : Point m → ZMod 2) (y : Point m → Fin k) :
    jointRestrictionMass (r := r) W (↑U : Set _) f y *
        jointRestrictionMass (r := r) W (↑V : Set _) f y =
      jointRestrictionMass (r := r) W ((↑U : Set _) ∪ ↑V) f y *
        jointRestrictionMass (r := r) W ((↑U : Set _) ∩ ↑V) f y := by
  classical
  have hfiber :
      {c : reedMullerCode m r | ∀ x ∈ (↑U : Set _) ∪ ↑V, c.val x = f x} =
        restrictionFiber U f ∩ restrictionFiber V f := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, restrictionFiber]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun h x hx => hx.elim (h.1 x) (h.2 x)⟩
  have hcard := congrArg (fun n : ℕ => (n : ℝ)) (restrictionFiber_card_mul (r := r) U V f f
    (fun _ _ => rfl))
  simp only [Nat.cast_mul] at hcard
  let A := restrictionSites (↑U : Set (Point m))
  let B := restrictionSites (↑V : Set (Point m))
  let q (x : Point m) := W.trans (decide (f x = 1)) (y x)
  have hUnion : restrictionSites ((↑U : Set _) ∪ ↑V) = A ∪ B := by
    ext x
    simp [A, B, restrictionSites]
  have hInter : restrictionSites ((↑U : Set _) ∩ ↑V) = A ∩ B := by
    ext x
    simp [A, B, restrictionSites]
  rw [jointRestrictionMass, jointRestrictionMass, jointRestrictionMass, jointRestrictionMass,
    hfiber, hUnion, hInter]
  change
    ((Nat.card (restrictionFiber U f : Set (reedMullerCode m r)) : ℝ) / _ *
      (∏ x ∈ A, q x)) *
      ((Nat.card (restrictionFiber V f : Set (reedMullerCode m r)) : ℝ) / _ *
        (∏ x ∈ B, q x)) =
    ((Nat.card (restrictionFiber U f ∩ restrictionFiber V f : Set (reedMullerCode m r)) : ℝ) /
      _ * (∏ x ∈ A ∪ B, q x)) *
      ((Nat.card (restrictionFiber (U ⊓ V) f : Set (reedMullerCode m r)) : ℝ) /
        _ * (∏ x ∈ A ∩ B, q x))
  rw [mul_mul_mul_comm (_ / _) (∏ x ∈ A, q x),
    mul_mul_mul_comm (_ / _) (∏ x ∈ A ∪ B, q x)]
  simp only [div_mul_div_comm]
  rw [hcard, Finset.prod_union_inter]

run_cmd do
  for decl in #[``reedMullerCode_comp_linear, ``reedMullerCode_glue,
      ``restrictionFiber, ``restrictionFiber_card_mul,
      ``jointRestrictionMass, ``jointRestrictionMass_mul] do
    let extra := (← Lean.collectAxioms decl).filter
      fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport
