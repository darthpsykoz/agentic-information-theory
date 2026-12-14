import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.RationalPosDef
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ComputableBrackets
import Mathlib.Logic.Encodable.Pi

/-! Rational support graphs and executable tests for both sides of the theta program. -/

open InfoTheory
open scoped Matrix BigOperators

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A finite channel table whose probabilities are exact rationals. -/
structure RationalDMC (X Y : Type*) [Fintype X] [Fintype Y] where
  table : X → Y → ℚ
  nonneg : ∀ x y, 0 ≤ table x y
  sum_one : ∀ x, ∑ y, table x y = 1

def RationalDMC.toDMC (Q : RationalDMC X Y) : DMC X Y where
  trans x y := Q.table x y
  nonneg x y := by exact_mod_cast Q.nonneg x y
  sum_one x := by exact_mod_cast Q.sum_one x

abbrev RationalDMC.Support (Q : RationalDMC X Y) := {p : X × Y // 0 < Q.table p.1 p.2}

def RationalDMC.supportEquiv (Q : RationalDMC X Y) : Q.Support ≃ Supp Q.toDMC where
  toFun p := ⟨p.val, by
    change 0 < (Q.table p.val.1 p.val.2 : ℝ)
    exact_mod_cast p.property⟩
  invFun p := ⟨p.val, by
    have hp := p.property
    change 0 < (Q.table p.val.1 p.val.2 : ℝ) at hp
    exact_mod_cast hp⟩
  left_inv _ := rfl
  right_inv _ := rfl

def RationalDMC.compatible (Q : RationalDMC X Y) (p r : Q.Support) : Prop :=
  p.val.1 ≠ r.val.1 ∧ 0 < Q.table p.val.1 r.val.2 ∧ 0 < Q.table r.val.1 p.val.2

instance [DecidableEq X] (Q : RationalDMC X Y) : DecidableRel Q.compatible :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem RationalDMC.compatible_iff (Q : RationalDMC X Y) (p r : Q.Support) :
    Q.compatible p r ↔ (compatGraph Q.toDMC).Adj (Q.supportEquiv p) (Q.supportEquiv r) := by
  change (_ ∧ 0 < Q.table p.val.1 r.val.2 ∧ 0 < Q.table r.val.1 p.val.2) ↔
    (p.val.1 ≠ r.val.1 ∧ 0 < (Q.table p.val.1 r.val.2 : ℝ) ∧
      0 < (Q.table r.val.1 p.val.2 : ℝ))
  simp only [Rat.cast_pos]

abbrev RationalDMC.CertificateMatrix (Q : RationalDMC X Y) := Matrix (Option Q.Support) (Option Q.Support) ℚ

/-- Reindex an executable rational certificate by the actual real channel support. -/
def RationalDMC.realMatrix (Q : RationalDMC X Y) (A : Q.CertificateMatrix) :
    Matrix (Option (Supp Q.toDMC)) (Option (Supp Q.toDMC)) ℝ :=
  Matrix.of fun i j => (A (Q.supportEquiv.optionCongr.symm i) (Q.supportEquiv.optionCongr.symm j) : ℝ)

/-- The rational lift of a certificate indexed by the real channel support. -/
def RationalDMC.rationalMatrix (Q : RationalDMC X Y)
    (A : Matrix (Option (Supp Q.toDMC)) (Option (Supp Q.toDMC)) ℚ) : Q.CertificateMatrix :=
  A.submatrix Q.supportEquiv.optionCongr Q.supportEquiv.optionCongr

theorem RationalDMC.real_rationalMatrix (Q : RationalDMC X Y)
    (A : Matrix (Option (Supp Q.toDMC)) (Option (Supp Q.toDMC)) ℚ) :
    Q.realMatrix (Q.rationalMatrix A) = A.map (fun q => (q : ℝ)) := by
  ext i j
  simp [RationalDMC.rationalMatrix, RationalDMC.realMatrix]

/-- Diagonal weight with value one on positions outside the support. -/
def RationalDMC.weight (Q : RationalDMC X Y) (A : Q.CertificateMatrix) (x : X) (y : Y) : ℚ :=
  if h : 0 < Q.table x y then A (some ⟨(x, y), h⟩) (some ⟨(x, y), h⟩) else 1

theorem RationalDMC.cast_weight (Q : RationalDMC X Y) (A : Q.CertificateMatrix) (x : X) (y : Y) :
    (Q.weight A x y : ℝ) = supportWeight Q.toDMC (fun p => Q.realMatrix A (some p) (some p)) x y := by
  by_cases h : 0 < Q.table x y
  · have h' : 0 < (Q.table x y : ℝ) := by exact_mod_cast h
    rw [RationalDMC.weight, dif_pos h, supportWeight_of_pos _ h']
    rfl
  · have h' : ¬ 0 < Q.toDMC.trans x y := by
      change ¬ 0 < (Q.table x y : ℝ)
      exact_mod_cast h
    rw [RationalDMC.weight, dif_neg h, supportWeight, dif_neg h', Rat.cast_one]

variable [Encodable X] [Encodable Y] [DecidableEq X] [DecidableEq Y]

/-- A computable reindexing for exact Schur elimination. -/
def RationalDMC.matrixIndex (Q : RationalDMC X Y) :
    Option Q.Support ≃ Fin (Fintype.card (Option Q.Support)) := Encodable.fintypeEquivFin

private def RationalDMC.targetEdge (Q : RationalDMC X Y) (complement : Bool)
    (p r : Q.Support) : Prop :=
  if complement then p ≠ r ∧ ¬Q.compatible p r else Q.compatible p r

private instance (Q : RationalDMC X Y) (complement : Bool) : DecidableRel (Q.targetEdge complement) :=
  fun p r => by
    cases complement
    · exact inferInstanceAs (Decidable (Q.compatible p r))
    · exact inferInstanceAs (Decidable (p ≠ r ∧ ¬Q.compatible p r))

private def RationalDMC.thetaConstraints (Q : RationalDMC X Y) (complement : Bool)
    (A : Q.CertificateMatrix) : Prop :=
  (∀ i j, A i j = A j i) ∧ A none none = 1 ∧
    (∀ v, A none (some v) = A (some v) (some v)) ∧
    ∀ v w, Q.targetEdge complement v w → A (some v) (some w) = 0

private instance (Q : RationalDMC X Y) (complement : Bool) (A : Q.CertificateMatrix) :
    Decidable (Q.thetaConstraints complement A) := by
  letI : DecidablePred (fun i : Option Q.Support => ∀ j, A i j = A j i) :=
    fun _ => inferInstance
  letI : DecidablePred (fun v : Q.Support => ∀ w,
      Q.targetEdge complement v w → A (some v) (some w) = 0) :=
    fun _ => inferInstance
  unfold RationalDMC.thetaConstraints
  infer_instance

/-- Positive definite certificates have an exact decidable feasibility test. -/
def RationalDMC.checkTheta (Q : RationalDMC X Y) (complement : Bool) (A : Q.CertificateMatrix) : Bool :=
  decide (Q.thetaConstraints complement A) &&
    positivePivots _ (A.submatrix Q.matrixIndex.symm Q.matrixIndex.symm)

private theorem posDef_reindex {I J : Type*} (e : I ≃ J) {A : Matrix J J ℝ} :
    (A.submatrix e e).PosDef ↔ A.PosDef := by
  refine ⟨fun h => ?_, fun h => h.submatrix e.injective⟩
  simpa [Matrix.submatrix_submatrix] using h.submatrix e.symm.injective

private theorem RationalDMC.posDef_pivots_iff (Q : RationalDMC X Y) (A : Q.CertificateMatrix)
    (hs : ∀ i j, A i j = A j i) :
    positivePivots _ (A.submatrix Q.matrixIndex.symm Q.matrixIndex.symm) = true ↔
      (Q.realMatrix A).PosDef := by
  rw [positivePivots_iff (A.submatrix Q.matrixIndex.symm Q.matrixIndex.symm)
    (fun i j => hs (Q.matrixIndex.symm i) (Q.matrixIndex.symm j))]
  change ((A.map (fun q => (q : ℝ))).submatrix Q.matrixIndex.symm Q.matrixIndex.symm).PosDef ↔
    ((A.map (fun q => (q : ℝ))).submatrix Q.supportEquiv.optionCongr.symm
      Q.supportEquiv.optionCongr.symm).PosDef
  rw [posDef_reindex Q.matrixIndex.symm, posDef_reindex Q.supportEquiv.optionCongr.symm]

private theorem RationalDMC.thetaAdj_iff (Q : RationalDMC X Y) (complement : Bool)
    (p r : Q.Support) :
    Q.targetEdge complement p r ↔
      (if complement then (compatGraph Q.toDMC)ᶜ else compatGraph Q.toDMC).Adj
        (Q.supportEquiv p) (Q.supportEquiv r) := by
  cases complement <;> simp [RationalDMC.targetEdge, Q.compatible_iff, SimpleGraph.compl_adj]

/-- Soundness and completeness for rational positive-definite certificates on the actual graph. -/
theorem RationalDMC.checkTheta_iff (Q : RationalDMC X Y) (complement : Bool) (A : Q.CertificateMatrix) :
    Q.checkTheta complement A = true ↔
      ThetaMatrix (if complement then (compatGraph Q.toDMC)ᶜ else compatGraph Q.toDMC)
        (Q.realMatrix A) ∧ (Q.realMatrix A).PosDef := by
  rw [RationalDMC.checkTheta, Bool.and_eq_true, decide_eq_true_eq, RationalDMC.thetaConstraints]
  have hAt (i j : Option Q.Support) :
      Q.realMatrix A (Q.supportEquiv.optionCongr i) (Q.supportEquiv.optionCongr j) =
      (A i j : ℝ) := by
    unfold RationalDMC.realMatrix
    simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨⟨hs, hn, hdiag, hz⟩, hpiv⟩
    have hp := (Q.posDef_pivots_iff A hs).mp hpiv
    refine ⟨⟨hp.posSemidef, ?_, ?_, ?_⟩, hp⟩
    · simpa [RationalDMC.realMatrix, ← Equiv.optionCongr_symm, Equiv.optionCongr_apply] using congrArg (fun q : ℚ => (q : ℝ)) hn
    · intro p
      exact congrArg (fun q : ℚ => (q : ℝ)) (hdiag (Q.supportEquiv.symm p))
    · intro p r hpr
      have h := hz (Q.supportEquiv.symm p) (Q.supportEquiv.symm r)
        ((Q.thetaAdj_iff complement _ _).mpr (by simpa using hpr))
      simpa [RationalDMC.realMatrix, ← Equiv.optionCongr_symm, Equiv.optionCongr_apply] using congrArg (fun q : ℚ => (q : ℝ)) h
  · rintro ⟨⟨_, hn, hdiag, hz⟩, hp⟩
    have hs (i j : Option Q.Support) : A i j = A j i := by
      have h := psd_comm hp.posSemidef (Q.supportEquiv.optionCongr i) (Q.supportEquiv.optionCongr j)
      rw [hAt, hAt] at h
      exact_mod_cast h
    refine ⟨⟨hs, ?_, ?_, ?_⟩, (Q.posDef_pivots_iff A hs).mpr hp⟩
    · have hnc : ((A none none : ℚ) : ℝ) = 1 := by
        simpa [RationalDMC.realMatrix, ← Equiv.optionCongr_symm, Equiv.optionCongr_apply] using hn
      exact_mod_cast hnc
    · intro p
      simpa [RationalDMC.realMatrix, ← Equiv.optionCongr_symm, Equiv.optionCongr_apply] using hdiag (Q.supportEquiv p)
    · intro p r hpr
      simpa [RationalDMC.realMatrix, ← Equiv.optionCongr_symm, Equiv.optionCongr_apply] using
        hz (Q.supportEquiv p) (Q.supportEquiv r) ((Q.thetaAdj_iff complement _ _).mp hpr)

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse
