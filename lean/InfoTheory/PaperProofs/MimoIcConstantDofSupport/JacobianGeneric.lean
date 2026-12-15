import InfoTheory.PaperProofs.MimoIcConstantDofSupport.JacobianCertificate
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AlgebraicNull

noncomputable section

set_option maxHeartbeats 1000000

open Matrix Finset

namespace InfoTheory.PaperProofs.MimoIcConstantDof

abbrev BlockIndex (K M N x y : ℕ) :=
  (LinkIndex K × Fin y × Fin x) ⊕ (LinkIndex K × Fin (N-y) × Fin (M-x))

/-- Block assignments for which the incidence Jacobian fails to be surjective. -/
def badJacobianBlocks (K M N x y : ℕ) : Set (BlockIndex K M N x y → ℂ) :=
  {a | ¬Function.Surjective (incidenceJacobian M N x y
    (fun l => Matrix.of fun r c => a (.inl (l,r,c)))
    (fun l => Matrix.of fun r c => a (.inr (l,r,c))))}

private def genericJacobian (K M N x y : ℕ) :
    Matrix (Equations K N x y) (Variables K M N x y) (MvPolynomial (BlockIndex K M N x y) ℂ) :=
  LinearMap.toMatrix' (incidenceJacobian M N x y
    (fun l => Matrix.of fun r c => MvPolynomial.X (.inl (l,r,c)))
    (fun l => Matrix.of fun r c => MvPolynomial.X (.inr (l,r,c))))

private theorem genericJacobian_eval (K M N x y : ℕ) (a : BlockIndex K M N x y → ℂ) :
    (genericJacobian K M N x y).map (MvPolynomial.eval a) =
      LinearMap.toMatrix' (incidenceJacobian M N x y
        (fun l => Matrix.of fun r c => a (.inl (l,r,c)))
        (fun l => Matrix.of fun r c => a (.inr (l,r,c)))) := by
  classical
  ext i j
  simp [genericJacobian, LinearMap.toMatrix'_apply, incidenceJacobian, Pi.single_apply, apply_ite]

/-- Rank failure is a common zero locus of polynomial determinants. -/
theorem badJacobianBlocks_algebraic (K M N x y : ℕ) : AlgebraicSet (badJacobianBlocks K M N x y) := by
  classical
  intro a ha
  have hs : Function.Surjective (incidenceJacobian M N x y
      (fun l => Matrix.of fun r c => a (.inl (l,r,c)))
      (fun l => Matrix.of fun r c => a (.inr (l,r,c)))) := by
    simpa [badJacobianBlocks] using ha
  let J := genericJacobian K M N x y
  let Ja := J.map (MvPolynomial.eval a)
  have hsurj : Function.Surjective Ja.mulVec := by
    intro z
    obtain ⟨v,hv⟩ := hs z
    refine ⟨v, ?_⟩
    rw [show Ja = LinearMap.toMatrix' (incidenceJacobian M N x y
      (fun l => Matrix.of fun r c => a (.inl (l,r,c)))
      (fun l => Matrix.of fun r c => a (.inr (l,r,c)))) from genericJacobian_eval K M N x y a,
      LinearMap.toMatrix'_mulVec]
    exact hv
  obtain ⟨B,hB⟩ := mulVec_surjective_iff_exists_right_inverse.mp hsurj
  let P := J * B.map MvPolynomial.C
  let p := P.det
  have heval (b : BlockIndex K M N x y → ℂ) : MvPolynomial.eval b p =
      ((J.map (MvPolynomial.eval b)) * B).det := by
    change MvPolynomial.eval b P.det = _
    rw [(MvPolynomial.eval b).map_det]
    change ((J * B.map MvPolynomial.C).map (MvPolynomial.eval b)).det = _
    rw [Matrix.map_mul]
    congr 2
    ext i j
    simp
  refine ⟨p, ?_, ?_⟩
  · rw [heval, show J.map (MvPolynomial.eval a) = Ja from rfl, hB, det_one]
    exact one_ne_zero
  · intro b hb
    rw [heval]
    by_contra hd
    have hunit : IsUnit ((J.map (MvPolynomial.eval b)) * B) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      exact hd
    have hsb : Function.Surjective (J.map (MvPolynomial.eval b)).mulVec := by
      intro z
      obtain ⟨v,hv⟩ := mulVec_surjective_iff_isUnit.mpr hunit z
      exact ⟨B.mulVec v, (Matrix.mulVec_mulVec _ _ _).trans hv⟩
    apply hb
    intro z
    obtain ⟨v,hv⟩ := hsb z
    refine ⟨v, ?_⟩
    rw [genericJacobian_eval] at hv
    rwa [LinearMap.toMatrix'_mulVec] at hv

/-- One surjective Jacobian witnesses that the bad locus is proper. -/
theorem badJacobianBlocks_proper (K M N x y : ℕ)
    (U : LinkIndex K → Matrix (Fin y) (Fin x) ℂ)
    (D : LinkIndex K → Matrix (Fin (N-y)) (Fin (M-x)) ℂ)
    (hs : Function.Surjective (incidenceJacobian M N x y U D)) :
    badJacobianBlocks K M N x y ≠ Set.univ := by
  let a : BlockIndex K M N x y → ℂ := Sum.elim (fun p => U p.1 p.2.1 p.2.2)
    (fun p => D p.1 p.2.1 p.2.2)
  intro h
  have ha : a ∈ badJacobianBlocks K M N x y := h.symm ▸ Set.mem_univ _
  apply ha
  change Function.Surjective (incidenceJacobian M N x y U D)
  exact hs

open Lean in
run_cmd do
  for decl in #[``badJacobianBlocks_algebraic, ``badJacobianBlocks_proper] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
