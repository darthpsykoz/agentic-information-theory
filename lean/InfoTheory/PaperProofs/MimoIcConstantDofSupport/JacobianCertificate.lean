import InfoTheory.PaperProofs.MimoIcConstantDofSupport.CoordinateCharts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finite.Basic

/-! Transfer of the integer Jacobian certificates in Proposition 3(3). -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Matrix Finset

/-- Lift any modular right inverse to an integer matrix. The product
has determinant one modulo p and is therefore invertible over ℂ. -/
theorem surjective_of_modular_rank {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m n ℤ) {p : ℕ} [Fact p.Prime]
    (h : (A.map (Int.castRingHom (ZMod p))).rank = Fintype.card m) :
    Function.Surjective (A.map (Int.castRingHom ℂ)).mulVec := by
  obtain ⟨B,hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr h)
  let C : Matrix n m ℤ := B.map fun z => (z.val:ℤ)
  have hc : C.map (Int.castRingHom (ZMod p)) = B := by
    ext
    simp [C]
  have hd : (A*C).det ≠ 0 := by
    intro hz
    have hh := congrArg (Int.castRingHom (ZMod p)) hz
    rw [RingHom.map_det,map_zero] at hh
    change ((A*C).map (Int.castRingHom (ZMod p))).det = 0 at hh
    rw [Matrix.map_mul,hc,hB,det_one] at hh
    exact one_ne_zero hh
  have hu : IsUnit ((A*C).map (Int.castRingHom ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have he := (Int.castRingHom ℂ).map_det (A*C)
    change (Int.castRingHom ℂ) (A*C).det = ((A*C).map (Int.castRingHom ℂ)).det at he
    rw [← he,isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr hd
  rw [Matrix.map_mul] at hu
  intro y
  obtain ⟨v,hv⟩ := mulVec_surjective_iff_isUnit.mpr hu y
  exact ⟨_,(Matrix.mulVec_mulVec _ _ _).trans hv⟩

abbrev Variables (K M N x y : ℕ) :=
  (Fin K × Fin (M-x) × Fin x) ⊕ (Fin K × Fin (N-y) × Fin y)
abbrev Equations (K N x y : ℕ) := LinkIndex K × Fin (N-y) × Fin x

variable {K M N x y : ℕ}

/-- Coordinates of (βⱼ Hᵁᴸⱼᵢ − Hᴸᴿⱼᵢ αᵢ) for all ordered cross links. -/
def incidenceJacobian (M N x y : ℕ) {R : Type} [CommRing R]
    (U : LinkIndex K → Matrix (Fin y) (Fin x) R)
    (D : LinkIndex K → Matrix (Fin (N-y)) (Fin (M-x)) R) :
    (Variables K M N x y → R) →ₗ[R] (Equations K N x y → R) where
  toFun z e := (∑ u, z (.inr (e.1.1,e.2.1,u)) * U e.1 u e.2.2) -
    ∑ v, D e.1 e.2.1 v * z (.inl (e.1.2.val,v,e.2.2))
  map_add' z w := by
    funext e
    simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib]
    ring
  map_smul' c z := by
    funext e
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_sum]
    congr 1
    · exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem jacobian_cast (M N x y : ℕ)
    (U : LinkIndex K → Matrix (Fin y) (Fin x) ℤ)
    (D : LinkIndex K → Matrix (Fin (N-y)) (Fin (M-x)) ℤ)
    (R : Type) [CommRing R] :
    (LinearMap.toMatrix' (incidenceJacobian M N x y U D)).map (Int.castRingHom R) =
      LinearMap.toMatrix' (incidenceJacobian M N x y
        (fun l => (U l).map (Int.castRingHom R)) (fun l => (D l).map (Int.castRingHom R))) := by
  ext i j
  simp [LinearMap.toMatrix'_apply,incidenceJacobian,Pi.single_apply,apply_ite]

theorem modular_jacobian_surjective (M N x y : ℕ)
    (U : LinkIndex K → Matrix (Fin y) (Fin x) ℤ)
    (D : LinkIndex K → Matrix (Fin (N-y)) (Fin (M-x)) ℤ)
    {p : ℕ} [Fact p.Prime]
    (h : (LinearMap.toMatrix' (incidenceJacobian M N x y
      (fun l => (U l).map (Int.castRingHom (ZMod p)))
      (fun l => (D l).map (Int.castRingHom (ZMod p))))).rank = Fintype.card (Equations K N x y)) :
    Function.Surjective (incidenceJacobian M N x y
      (fun l => (U l).map (Int.castRingHom ℂ))
      (fun l => (D l).map (Int.castRingHom ℂ))) := by
  rw [← jacobian_cast] at h
  have hh := surjective_of_modular_rank _ h
  rw [jacobian_cast] at hh
  intro z
  obtain ⟨v,hv⟩ := hh z
  exact ⟨v,by rwa [LinearMap.toMatrix'_mulVec] at hv⟩

/-- The forward use of the Jacobian criterion, isolated as an internal
premise of the modular transfer. -/
def JacobianSufficient (K M N : ℕ) (p : DimensionPair M N) : Prop :=
  ∀ (U : LinkIndex K → Matrix (Fin p.2.val) (Fin p.1.val) ℂ)
    (D : LinkIndex K → Matrix (Fin (N-p.2.val)) (Fin (M-p.1.val)) ℂ),
    Function.Surjective (incidenceJacobian M N p.1.val p.2.val U D) → Attainable K M N p

theorem modular_attainable (p : DimensionPair M N) (hs : JacobianSufficient K M N p)
    (U : LinkIndex K → Matrix (Fin p.2.val) (Fin p.1.val) ℤ)
    (D : LinkIndex K → Matrix (Fin (N-p.2.val)) (Fin (M-p.1.val)) ℤ)
    {q : ℕ} [Fact q.Prime]
    (h : (LinearMap.toMatrix' (incidenceJacobian M N p.1.val p.2.val
      (fun l => (U l).map (Int.castRingHom (ZMod q)))
      (fun l => (D l).map (Int.castRingHom (ZMod q))))).rank =
        Fintype.card (Equations K N p.1.val p.2.val)) :
    Attainable K M N p :=
  hs _ _ (modular_jacobian_surjective M N p.1.val p.2.val U D h)

run_cmd do
  for result in #[``surjective_of_modular_rank, ``jacobian_cast, ``modular_jacobian_surjective, ``modular_attainable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
