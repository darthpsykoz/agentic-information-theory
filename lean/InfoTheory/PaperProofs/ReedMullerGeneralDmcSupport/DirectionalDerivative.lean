import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.OriginExit
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact compression of Reed–Muller directional derivatives. -/

namespace InfoTheory.PaperProofs.ReedMullerGeneralDmc

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc Finset
open scoped BigOperators

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2

private theorem binary_add_self (a : ZMod 2) : a + a = 0 := by decide +revert

/-- The derivative in the last coordinate, written on the remaining coordinates. -/
def lastCoordinateDerivative {d : ℕ} (f : Word (d + 1)) : Word d :=
  fun z => f (Fin.snoc z 0) + f (Fin.snoc z 1)

private theorem map_frontMonomial_erase_last {d : ℕ} (S : Finset (Fin (d+1))) :
    ((univ : Finset (Fin d)).filter (fun i => i.castSucc ∈ S)).map Fin.castSuccEmb = S.erase (Fin.last d) := by
  classical
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [mem_map, Fin.castSucc_ne_last]
  · simp [mem_map, Fin.castSucc_ne_last]

private theorem snoc_monomial_erase_last {d : ℕ} (S : Finset (Fin (d+1))) (z : Point d) (b : ZMod 2) :
    (∏ i ∈ S.erase (Fin.last d), Fin.snoc z b i) =
      rmMonomial d ((univ : Finset (Fin d)).filter (fun i => i.castSucc ∈ S)) z := by
  classical
  rw [← map_frontMonomial_erase_last S, prod_map]
  simp only [rmMonomial, Fin.castSuccEmb_apply, Fin.snoc_castSucc]

/-- A coordinate derivative removes one variable and lowers the order by one. -/
theorem lastCoordinateDerivative_mem {d r : ℕ} {f : Word (d + 1)} (hf : f ∈ reedMullerCode (d + 1) (r + 1)) :
    lastCoordinateDerivative f ∈ reedMullerCode d r := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨S, hS, rfl⟩
    let T := (univ : Finset (Fin d)).filter (fun i => i.castSucc ∈ S)
    by_cases hL : Fin.last d ∈ S
    · have hT : T.card ≤ r := by
        have hC : T.card = S.card - 1 := by
          rw [← card_map (f := Fin.castSuccEmb), map_frontMonomial_erase_last, card_erase_of_mem hL]
        omega
      have hStrip : lastCoordinateDerivative (rmMonomial (d+1) S) = rmMonomial d T := by
        funext z
        unfold lastCoordinateDerivative rmMonomial
        rw [← prod_erase_mul _ (fun j => Fin.snoc z (0 : ZMod 2) j) hL,
          ← prod_erase_mul _ (fun j => Fin.snoc z (1 : ZMod 2) j) hL]
        simp only [Fin.snoc_last, mul_zero, zero_add, mul_one, snoc_monomial_erase_last, T, rmMonomial]
      rw [hStrip]
      exact Submodule.subset_span ⟨T, hT, rfl⟩
    · have hZero : lastCoordinateDerivative (rmMonomial (d+1) S) = 0 := by
        funext z
        unfold lastCoordinateDerivative rmMonomial
        have hS' : S.erase (Fin.last d) = S := erase_eq_of_notMem hL
        rw [← hS']
        rw [snoc_monomial_erase_last, snoc_monomial_erase_last]
        exact binary_add_self _
      rw [hZero]
      exact Submodule.zero_mem _
  · have h : lastCoordinateDerivative (0 : Word (d+1)) = 0 := by funext z; simp [lastCoordinateDerivative]
    rw [h]
    exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    have h : lastCoordinateDerivative (f + g) = lastCoordinateDerivative f + lastCoordinateDerivative g := by
      funext z
      simp only [lastCoordinateDerivative, Pi.add_apply, add_add_add_comm]
    rw [h]
    exact Submodule.add_mem _ hf hg
  · intro c f _ hf
    have h : lastCoordinateDerivative (c • f) = c • lastCoordinateDerivative f := by
      funext z
      simp only [lastCoordinateDerivative, Pi.smul_apply, smul_add]
    rw [h]
    exact Submodule.smul_mem _ _ hf

/-- Summing out the last `t` coordinates retains only monomials that use all
of them. This is represented by iterated degree-lowering coordinate derivatives. -/
def coordinateDerivative (d : ℕ) : (t : ℕ) → Word (d+t) → Word d
  | 0, f => f
  | t+1, f => coordinateDerivative d t (lastCoordinateDerivative f)

/-- The iterated derivative is exactly the sum over the removed coordinates. -/
theorem coordinateDerivative_eq_sum {d : ℕ} (t : ℕ) (f : Word (d+t)) (z : Point d) :
    coordinateDerivative d t f z = ∑ v : Point t, f (Fin.append z v) := by
  induction t with
  | zero => simp [coordinateDerivative, Fin.append_right_nil]
  | succ t ih =>
      classical
      rw [coordinateDerivative, ih]
      let e := Fin.snocEquiv (fun _ : Fin (t + 1) => ZMod 2)
      rw [← e.sum_comp (fun v => f (Fin.append z v)), Fintype.sum_prod_type_right]
      apply sum_congr rfl
      intro v _
      change f (Fin.snoc (Fin.append z v) 0) + f (Fin.snoc (Fin.append z v) 1) =
        ∑ b : ZMod 2, f (Fin.append z (Fin.snoc v b))
      have hU : (univ : Finset (ZMod 2)) = {0,1} := by decide
      rw [hU, sum_insert (by decide), sum_singleton, Fin.append_snoc, Fin.append_snoc]

/-- Compressing an order-`r+t` codeword across `t` coordinates leaves an
order-`r` word on the remaining coordinate space. -/
theorem coordinateDerivative_mem {d r : ℕ} (t : ℕ) {f : Word (d+t)}
    (hf : f ∈ reedMullerCode (d+t) (r+t)) : coordinateDerivative d t f ∈ reedMullerCode d r := by
  induction t with
  | zero => exact hf
  | succ t ih => exact ih (lastCoordinateDerivative_mem hf)

/-- The derivative along a candidate linear frame. An injective frame
computes the true subspace derivative. A dependent frame supplies the zero word. -/
noncomputable def sampledDerivative {m t : ℕ} (L : Point t →ₗ[ZMod 2] Point m) (f : Word m) : Word m := by
  classical
  exact fun x => if Function.Injective L then ∑ v : Point t, f (x + L v) else 0

/-- The subspace derivative, as the paper's sum over the subspace. -/
noncomputable def subspaceDerivative {m : ℕ} (U : Submodule (ZMod 2) (Point m)) (f : Word m) : Word m := by
  classical
  exact fun x => ∑ v : U, f (x + v.val)

/-- An injective candidate frame computes the actual directional derivative
of the image subspace. -/
theorem sampledDerivative_eq_subspaceDerivative {m t : ℕ} (L : Point t →ₗ[ZMod 2] Point m)
    (h : Function.Injective L) (f : Word m) : sampledDerivative L f = subspaceDerivative L.range f := by
  classical
  funext x
  unfold sampledDerivative subspaceDerivative
  rw [ite_eq_left h]
  letI : Fintype L.range := Subtype.fintype (fun v => v ∈ L.range)
  exact (LinearEquiv.ofInjective L h).toEquiv.sum_comp (fun v : L.range => f (x + v.val))

private def appendLinearEquiv (d t : ℕ) : (Point d × Point t) ≃ₗ[ZMod 2] Point (d+t) where
  toEquiv := Fin.appendEquiv d t
  map_add' u v := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.appendEquiv, Fin.append_left, Fin.append_right]
  map_smul' c u := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Fin.appendEquiv, Fin.append_left, Fin.append_right]

private noncomputable def frameCoordinates {d t : ℕ} (L : Point t →ₗ[ZMod 2] Point (d+t))
    (hL : Function.Injective L) : (Point d × Point t) ≃ₗ[ZMod 2] Point (d+t) := by
  let V := (Submodule.exists_isCompl L.range).choose
  have hV := (Submodule.exists_isCompl L.range).choose_spec
  let e := LinearEquiv.ofInjective L hL
  have hR : Module.finrank (ZMod 2) L.range = t := by
    rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hVd : Module.finrank (ZMod 2) V = d := by
    apply Nat.add_left_cancel (n := t)
    calc
      t + Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) L.range + Module.finrank (ZMod 2) V := by rw [hR]
      _ = Module.finrank (ZMod 2) (Point (d+t)) := Submodule.finrank_add_eq_of_isCompl hV
      _ = t+d := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.add_comm]
  let b : Point d ≃ₗ[ZMod 2] V := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hVd])
  exact (b.prodCongr e).trans (V.prodEquivOfIsCompl L.range hV.symm)

private theorem frameCoordinates_add_right {d t : ℕ} (L : Point t →ₗ[ZMod 2] Point (d+t))
    (h : Function.Injective L) (z : Point d) (v w : Point t) :
    frameCoordinates L h (z, v + w) = frameCoordinates L h (z,v) + L w := by
  simp [frameCoordinates, Submodule.coe_prodEquivOfIsCompl', add_assoc]

/-- The fixed quotient coordinates used to encode a frame derivative. -/
noncomputable def derivativeQuotient {d t : ℕ} (L : Point t →ₗ[ZMod 2] Point (d+t)) : Point (d+t) → Point d := by
  classical
  exact fun x => if h : Function.Injective L then ((frameCoordinates L h).symm x).1 else 0

/-- Every sampled directional derivative has a representation by an actual
smaller Reed–Muller word, in quotient coordinates fixed by the frame. -/
theorem sampledDerivative_compress {d t r : ℕ} (L : Point t →ₗ[ZMod 2] Point (d+t))
    (f : reedMullerCode (d+t) (r+t)) :
    ∃ g : reedMullerCode d r, sampledDerivative L f.val = fun x => g.val (derivativeQuotient L x) := by
  classical
  by_cases h : Function.Injective L
  · let C := frameCoordinates L h
    let F : Word (d+t) := fun z => f.val (C ((appendLinearEquiv d t).symm z))
    have hf : F ∈ reedMullerCode (d+t) (r+t) :=
      InfoTheory.Solutions.ReedMullerCapacityGeneralDmcSupport.reedMullerCode_comp_linear f.property
        (((appendLinearEquiv d t).symm.trans C).toLinearMap)
    refine ⟨⟨coordinateDerivative d t F, coordinateDerivative_mem t hf⟩, ?_⟩
    funext x
    obtain ⟨⟨z,v⟩, rfl⟩ := C.surjective x
    have hq : derivativeQuotient L (C (z,v)) = z := by
      unfold derivativeQuotient
      rw [dite_eq_left h]
      exact congrArg Prod.fst (C.symm_apply_apply (z,v))
    rw [hq]
    change sampledDerivative L f.val (C (z,v)) = coordinateDerivative d t F z
    unfold sampledDerivative
    rw [ite_eq_left h, coordinateDerivative_eq_sum]
    calc
      _ = ∑ w : Point t, f.val (C (z, v+w)) := by
        apply sum_congr rfl
        intro w _
        rw [frameCoordinates_add_right]
      _ = ∑ w : Point t, f.val (C (z,w)) := Equiv.sum_comp (Equiv.addLeft v) (fun w : Point t => f.val (C (z,w)))
      _ = _ := by
        apply sum_congr rfl
        intro w _
        change f.val (C (z,w)) = f.val (C ((Fin.appendEquiv d t).symm (Fin.appendEquiv d t (z,w))))
        rw [Equiv.symm_apply_apply]
  · refine ⟨0, ?_⟩
    funext x
    simp [sampledDerivative, h]

run_cmd do
  for result in #[``lastCoordinateDerivative_mem, ``coordinateDerivative_eq_sum, ``coordinateDerivative_mem,
      ``sampledDerivative_eq_subspaceDerivative, ``sampledDerivative_compress] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ReedMullerGeneralDmc
