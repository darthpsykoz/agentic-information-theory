import InfoTheory.PaperProofs.MimoIcConstantDofSupport.HullFlag
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The complex product-subspace inequality on an edge of the alignment flag. -/

open scoped BigOperators
open Module

namespace InfoTheory.PaperProofs.MimoIcConstantDof.Configuration

variable {K M N : ℕ} {H : CrossLink K M N}

/-- The span of the cross-link images in the quotient by the lower receive
subspace. The quotient map represents orthogonal projection onto the edge layer
when that quotient is identified with the orthogonal complement. -/
def quotientInterference (C : Configuration H) (U : Fin K → Submodule ℂ (Fin M → ℂ))
    (j : Fin K) : Submodule ℂ ((Fin N → ℂ) ⧸ C.W j) :=
  ⨆ i : {i : Fin K // i ≠ j}, (U i).map ((C.W j).mkQ.comp (H j i))

private theorem quotientInterference_eq (C : Configuration H)
    (U : Fin K → Submodule ℂ (Fin M → ℂ)) (j : Fin K) :
    C.quotientInterference U j = (interference H U j).map (C.W j).mkQ := by
  simp only [quotientInterference, interference, Submodule.map_iSup, Submodule.map_comp]

private theorem interference_join (V U : Fin K → Submodule ℂ (Fin M → ℂ)) (j : Fin K) :
    interference H (fun i => V i ⊔ U i) j = interference H V j ⊔ interference H U j := by
  simp only [interference, Submodule.map_sup]
  exact iSup_sup_eq

/-- Lemma 3(1), expressed in the quotient by the lower receive subspace.
The range on the upper receive subspace is filled by the transmit layers. -/
theorem quotient_layer_span {C D : Configuration H}
    (U : Fin K → Submodule ℂ (Fin M → ℂ)) (hU : ∀ i, D.V i = C.V i ⊔ U i)
    (hD : ∀ j, D.W j = interference H D.V j) (j : Fin K) :
    C.quotientInterference U j = (D.W j).map (C.W j).mkQ := by
  have hv : D.V = fun i => C.V i ⊔ U i := funext hU
  rw [quotientInterference_eq, hD j, hv, interference_join, Submodule.map_sup]
  have hb : (interference H C.V j).map (C.W j).mkQ = ⊥ := by
    rw [← LinearMap.le_ker_iff_map, Submodule.ker_mkQ]
    exact C.interference_le j
  rw [hb, bot_sup_eq]

private theorem quotient_rank_add (W R : Submodule ℂ (Fin N → ℂ)) :
    finrank ℂ ↥(R.map W.mkQ) + finrank ℂ W = finrank ℂ ↥(W ⊔ R) := by
  let S : Submodule ℂ (Fin N → ℂ) := W ⊔ R
  have h := (W.mkQ.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe (show W ≤ S from le_sup_left)).finrank_eq] at h
  rw [show S = W ⊔ R from rfl, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq] at h
  exact h

/-- Lemma 3(2) in quotient coordinates. For any complex tuple disjoint from
the lower transmit tuple, minimum of the lower configuration implies the
product-subspace dimension inequality. This applies to every subspace of a
transmit layer. -/
theorem quotient_complex_product_inequality {C : Configuration H} {s : ℝ}
    (hC : C.Minimizes s) (U : Fin K → Submodule ℂ (Fin M → ℂ))
    (hU : ∀ i, Disjoint (C.V i) (U i)) :
    s * (∑ i, (finrank ℂ (U i) : ℝ)) ≤
      ∑ j, (finrank ℂ (C.quotientInterference U j) : ℝ) := by
  let D : Configuration H :=
    { V := fun i => C.V i ⊔ U i
      W := fun j => C.W j ⊔ interference H U j
      feasible := fun i j hij => by
        rw [Submodule.map_sup]
        exact sup_le_sup (C.feasible i j hij)
          (le_iSup (fun a : {a : Fin K // a ≠ j} => (U a).map (H j a)) ⟨i, hij⟩) }
  have hV : D.transmitDim = C.transmitDim + ∑ i, (finrank ℂ (U i) : ℝ) := by
    unfold transmitDim
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (C.V i) (U i)
    rw [(hU i).eq_bot, finrank_bot, add_zero] at hdim
    exact_mod_cast hdim
  have hW : D.receiveDim =
      C.receiveDim + ∑ j, (finrank ℂ (C.quotientInterference U j) : ℝ) := by
    unfold receiveDim
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [quotientInterference_eq]
    exact_mod_cast (quotient_rank_add (C.W j) (interference H U j)).symm.trans (Nat.add_comm _ _)
  have h := hC D
  unfold functional at h
  rw [hV, hW] at h
  linarith


section Realification

variable {E F : Fin K → Type*}
  [∀ i, AddCommGroup (E i)] [∀ j, AddCommGroup (F j)]
  [∀ i, Module ℂ (E i)] [∀ j, Module ℂ (F j)]
def realCrossImage (B : ∀ j i : Fin K, E i →ₗ[ℂ] F j)
    (T : ∀ i, Submodule ℝ (E i)) (j : Fin K) : Submodule ℝ (F j) :=
  ⨆ i : {i : Fin K // i ≠ j}, (T i).map ((B j i).restrictScalars ℝ)

def complexCrossImage (B : ∀ j i : Fin K, E i →ₗ[ℂ] F j)
    (T : ∀ i, Submodule ℂ (E i)) (j : Fin K) : Submodule ℂ (F j) :=
  ⨆ i : {i : Fin K // i ≠ j}, (T i).map (B j i)

private noncomputable def rotate (A : Type*) [AddCommGroup A] [Module ℂ A] : A ≃ₗ[ℝ] A :=
  (LinearEquiv.smulOfNeZero ℂ A Complex.I Complex.I_ne_zero : A ≃ₗ[ℂ] A).restrictScalars ℝ

private theorem rotate_apply {A : Type*} [AddCommGroup A] [Module ℂ A] (x : A) :
    rotate A x = Complex.I • x := rfl

private theorem rotate_twice {A : Type*} [AddCommGroup A] [Module ℂ A] (T : Submodule ℝ A) :
    (T.map (rotate A).toLinearMap).map (rotate A).toLinearMap = T := by
  rw [← Submodule.map_comp]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change rotate A (rotate A y) ∈ T
    simpa only [rotate_apply, ← mul_smul, Complex.I_mul_I, neg_smul, one_smul] using T.neg_mem hy
  · intro hx
    refine ⟨-x, T.neg_mem hx, ?_⟩
    change rotate A (rotate A (-x)) = x
    simp only [rotate_apply, ← mul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]

private def complexOfStable {A : Type*} [AddCommGroup A] [Module ℂ A] (T : Submodule ℝ A)
    (hT : T.map (rotate A).toLinearMap ≤ T) : Submodule ℂ A where
  carrier := T
  zero_mem' := T.zero_mem
  add_mem' := T.add_mem
  smul_mem' c {x} hx := by
    have hIx : Complex.I • x ∈ T := by
      change rotate A x ∈ T
      exact hT (Submodule.mem_map_of_mem (f := (rotate A).toLinearMap) hx)
    rw [← Complex.re_add_im c, add_smul, mul_smul]
    exact T.add_mem (T.smul_mem c.re hx) (T.smul_mem c.im hIx)

private theorem realImage_sup (B : ∀ j i : Fin K, E i →ₗ[ℂ] F j)
    (T U : ∀ i, Submodule ℝ (E i)) (j : Fin K) :
    realCrossImage B (fun i => T i ⊔ U i) j = realCrossImage B T j ⊔ realCrossImage B U j := by
  simp only [realCrossImage, Submodule.map_sup, iSup_sup_eq]

private theorem realImage_inf_le (B : ∀ j i : Fin K, E i →ₗ[ℂ] F j)
    (T U : ∀ i, Submodule ℝ (E i)) (j : Fin K) :
    realCrossImage B (fun i => T i ⊓ U i) j ≤ realCrossImage B T j ⊓ realCrossImage B U j :=
  le_inf (iSup_mono fun _ => Submodule.map_mono inf_le_left)
    (iSup_mono fun _ => Submodule.map_mono inf_le_right)

private theorem realCrossImage_rotate (B : ∀ j i : Fin K, E i →ₗ[ℂ] F j)
    (T : ∀ i, Submodule ℝ (E i)) (j : Fin K) :
    realCrossImage B (fun i => (T i).map (rotate (E i)).toLinearMap) j =
      (realCrossImage B T j).map (rotate (F j)).toLinearMap := by
  simp only [realCrossImage, Submodule.map_iSup, ← Submodule.map_comp]
  congr 1
  funext i
  apply congrArg (fun f : E i →ₗ[ℝ] F j => (T i).map f)
  ext x
  change B j i (rotate (E i) x) = rotate (F j) (B j i x)
  simp only [rotate_apply, map_smul]

private theorem restrictScalars_crossImage (B : ∀ j i : Fin K, E i →ₗ[ℂ] F j)
    (S : ∀ i, Submodule ℂ (E i)) (j : Fin K) :
    (complexCrossImage B S j).restrictScalars ℝ = realCrossImage B (fun i => (S i).restrictScalars ℝ) j := by
  simp only [complexCrossImage, realCrossImage, Submodule.restrictScalars_iSup,
    Submodule.restrictScalars_map]

variable [∀ i, Module.Finite ℂ (E i)] [∀ j, Module.Finite ℂ (F j)]

/-- The real-dimension assertion of Lemma 3 follows from its complex-dimension
assertion for any tuple of complex-linear cross maps. Apply the complex
inequality to the sum and intersection of T and iT. Both are complex
subspaces, and their two real inequalities combine by submodularity. -/
theorem real_product_of_complex (B : ∀ j i : Fin K, E i →ₗ[ℂ] F j) {s : ℝ}
    (h : ∀ S : ∀ i, Submodule ℂ (E i), s * (∑ i, (finrank ℂ (S i) : ℝ)) ≤
      ∑ j, (finrank ℂ (complexCrossImage B S j) : ℝ))
    (T : ∀ i, Submodule ℝ (E i)) :
    s * (∑ i, (finrank ℝ (T i) : ℝ)) ≤ ∑ j, (finrank ℝ (realCrossImage B T j) : ℝ) := by
  let U (i : Fin K) := (T i).map (rotate (E i)).toLinearMap
  let P (i : Fin K) := T i ⊔ U i
  let Q (i : Fin K) := T i ⊓ U i
  have hP (i : Fin K) : (P i).map (rotate (E i)).toLinearMap ≤ P i := by
    change ((T i ⊔ U i).map _) ≤ _
    rw [Submodule.map_sup]
    change U i ⊔ (U i).map _ ≤ P i
    rw [rotate_twice]
    exact (sup_comm (U i) (T i)).le
  have hQ (i : Fin K) : (Q i).map (rotate (E i)).toLinearMap ≤ Q i := by
    change ((T i ⊓ U i).map _) ≤ _
    rw [Submodule.map_inf _ (rotate (E i)).injective]
    change U i ⊓ (U i).map _ ≤ Q i
    rw [rotate_twice]
    exact (inf_comm (U i) (T i)).le
  have hreal (V : ∀ i, Submodule ℝ (E i))
      (hV : ∀ i, (V i).map (rotate (E i)).toLinearMap ≤ V i) :
      s * (∑ i, (finrank ℝ (V i) : ℝ)) ≤ ∑ j, (finrank ℝ (realCrossImage B V j) : ℝ) := by
    let S (i : Fin K) := complexOfStable (V i) (hV i)
    have hVS (i : Fin K) : (S i).restrictScalars ℝ = V i := rfl
    have hdim (i : Fin K) : finrank ℝ (V i) = 2 * finrank ℂ (S i) := by
      rw [← hVS i]
      exact finrank_real_of_complex (S i)
    have hrank (j : Fin K) : finrank ℝ (realCrossImage B V j) =
        2 * finrank ℂ (complexCrossImage B S j) := by
      have he := restrictScalars_crossImage B S j
      simp_rw [hVS] at he
      rw [← he]
      exact finrank_real_of_complex (complexCrossImage B S j)
    have hc := h S
    simp_rw [hdim, hrank, Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]
    linarith only [hc]
  have hleft :
      (∑ i, (finrank ℝ (P i) : ℝ)) + ∑ i, (finrank ℝ (Q i) : ℝ) =
        2 * ∑ i, (finrank ℝ (T i) : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := Submodule.finrank_sup_add_finrank_inf_eq (T i) (U i)
    change finrank ℝ (P i) + finrank ℝ (Q i) = _ at he
    rw [LinearEquiv.finrank_map_eq] at he
    exact_mod_cast he.trans (two_mul (finrank ℝ (T i))).symm
  have hright :
      (∑ j, (finrank ℝ (realCrossImage B P j) : ℝ)) +
          ∑ j, (finrank ℝ (realCrossImage B Q j) : ℝ) ≤
        2 * ∑ j, (finrank ℝ (realCrossImage B T j) : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have he := Submodule.finrank_sup_add_finrank_inf_eq (realCrossImage B T j) (realCrossImage B U j)
    rw [← realImage_sup B T U] at he
    have hd : finrank ℝ (realCrossImage B U j) = finrank ℝ (realCrossImage B T j) := by
      change finrank ℝ (realCrossImage B (fun i => _) j) = _
      rw [realCrossImage_rotate B T, LinearEquiv.finrank_map_eq]
    have hm : finrank ℝ (realCrossImage B Q j) ≤
        finrank ℝ ↥(realCrossImage B T j ⊓ realCrossImage B U j) :=
      Submodule.finrank_mono (realImage_inf_le B T U j)
    have hnat : finrank ℝ (realCrossImage B P j) + finrank ℝ (realCrossImage B Q j) ≤
        2 * finrank ℝ (realCrossImage B T j) := by
      change finrank ℝ (realCrossImage B P j) + _ = _ at he
      omega
    exact_mod_cast hnat
  have hsum := add_le_add (hreal P hP) (hreal Q hQ)
  rw [← mul_add, hleft] at hsum
  linarith only [hsum, hright]

end Realification

/-- Cross links from the chosen transmit layers to the receive quotients. -/
def layerCrossMap (C : Configuration H) (A : Fin K → Submodule ℂ (Fin M → ℂ))
    (j i : Fin K) : A i →ₗ[ℂ] ((Fin N → ℂ) ⧸ C.W j) :=
  ((C.W j).mkQ.comp (H j i)).comp (A i).subtype

/-- Lemma 3(3) in quotient coordinates, for real product subspaces of the
chosen transmit complements. -/
theorem quotient_real_product_inequality {C : Configuration H} {s : ℝ}
    (hC : C.Minimizes s) (A : Fin K → Submodule ℂ (Fin M → ℂ))
    (hA : ∀ i, Disjoint (C.V i) (A i)) (T : ∀ i, Submodule ℝ (A i)) :
    s * (∑ i, (finrank ℝ (T i) : ℝ)) ≤
      ∑ j, (finrank ℝ (realCrossImage (C.layerCrossMap A) T j) : ℝ) := by
  apply real_product_of_complex
  intro S
  let U (i : Fin K) := (S i).map (A i).subtype
  have hU (i : Fin K) : Disjoint (C.V i) (U i) :=
    (hA i).mono_right (Submodule.map_subtype_le _ _)
  have hdim (i : Fin K) : finrank ℂ (U i) = finrank ℂ (S i) :=
    Submodule.finrank_map_subtype_eq _ _
  have he (j : Fin K) : C.quotientInterference U j = complexCrossImage (C.layerCrossMap A) S j := by
    simp only [quotientInterference, complexCrossImage, U, layerCrossMap, Submodule.map_comp]
  have hleft : (∑ i, (finrank ℂ (U i) : ℝ)) = ∑ i, (finrank ℂ (S i) : ℝ) :=
    Finset.sum_congr rfl fun i _ => by rw [hdim i]
  have hright : (∑ j, (finrank ℂ (C.quotientInterference U j) : ℝ)) =
      ∑ j, (finrank ℂ (complexCrossImage (C.layerCrossMap A) S j) : ℝ) :=
    Finset.sum_congr rfl fun j _ => by rw [he j]
  have h := quotient_complex_product_inequality hC U hU
  rw [hleft, hright] at h
  exact h

/-- The full aligned upper receive layer modulo the lower layer is linearly
isomorphic to any chosen complement of the lower layer inside it. -/
noncomputable def quotient_receive_equiv {C D : Configuration H} {j : Fin K}
    (R : Submodule ℂ (Fin N → ℂ)) (hdis : Disjoint R (C.W j))
    (hsum : D.W j = C.W j ⊔ R) :
    R ≃ₗ[ℂ] ↥((D.W j).map (C.W j).mkQ) := by
  let Q := (C.W j).mkQ
  have hinj : Function.Injective (Q.domRestrict R) :=
    LinearMap.injective_domRestrict_iff.mpr (by simpa [Q, Submodule.ker_mkQ] using hdis)
  have he : LinearMap.range (Q.domRestrict R) = (D.W j).map Q := by
    rw [LinearMap.range_domRestrict, hsum, Submodule.map_sup]
    simp [Q]
  exact (LinearEquiv.ofInjective (Q.domRestrict R) hinj).trans
    (LinearEquiv.ofEq _ _ he)

end InfoTheory.PaperProofs.MimoIcConstantDof.Configuration
