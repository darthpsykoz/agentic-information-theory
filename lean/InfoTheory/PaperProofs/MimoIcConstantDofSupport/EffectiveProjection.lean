import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DirectTransfer
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PairedSignals
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFrame
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ProjectedTin

/-! Identification of the physical direct signal with the matrix action
in the restricted projection theorem, and invariance of the projected
interference when the direct links vary. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory

variable {K M N m n : ℕ}

/-- Convert real quadratures to complex coefficients and transmit them
along the columns of the chosen frame. -/
def synthesize (Ψ : Fin n → Fin M → ℂ) (x : Fin (n*2) → ℝ) : Fin M → ℂ :=
  fun a => ∑ i, Ψ i a * projectionComplexVector x i

@[fun_prop]
theorem continuous_synthesize (Ψ : Fin n → Fin M → ℂ) : Continuous (synthesize Ψ) := by
  have h (i : Fin n) : Continuous (fun x : Fin (n*2) → ℝ => projectionComplexVector x i) := by
    change Continuous (fun x : Fin (n*2) → ℝ =>
      projectionComplexCell (x (finProdFinEquiv (i,0)), x (finProdFinEquiv (i,1))))
    exact projectionComplexCell_continuous.comp (by fun_prop)
  exact continuous_pi fun a => continuous_finsetSum _ fun i _ => continuous_const.mul (h i)

variable (Hc : CrossArray K M N) (Hd : DirectArray K M N) (j : Fin K)

theorem splitChannel_direct (u : Fin N) (v : Fin M) :
    (splitChannel K M N).symm (Hc,Hd) (j,j,u,v) =
      Hd ⟨(j,j,u,v), by simp [offDiag]⟩ :=
  congrFun (congrArg Prod.snd ((splitChannel K M N).apply_symm_apply (Hc,Hd)))
    ⟨(j,j,u,v), by simp [offDiag]⟩

theorem splitChannel_cross (i : Fin K) (hi : i ≠ j) (u : Fin N) (v : Fin M) :
    (splitChannel K M N).symm (Hc,Hd) (j,i,u,v) = Hc ⟨(j,i,u,v), hi.symm⟩ :=
  congrFun (congrArg Prod.fst ((splitChannel K M N).apply_symm_apply (Hc,Hd)))
    ⟨(j,i,u,v), hi.symm⟩

/-- The signal term after synthesis, the physical channel, and analysis
by the receive frame is the realification of the effective matrix action. -/
theorem projectedDirect_synthesize (Φ : Fin m → Fin N → ℂ) (Ψ : Fin n → Fin M → ℂ)
    (x : Fin (n*2) → ℝ) :
    projectedDirect ((splitChannel K M N).symm (Hc,Hd)) j (realFrame Φ) (synthesize Ψ x) =
      projectionRealVector (fun k => ∑ i, projectionComplexCell (effectiveDirect j Φ Ψ Hd k i) *
        projectionComplexVector x i) := by
  let A := fun (u : Fin N) (v : Fin M) => Hd ⟨(j,j,u,v), by simp [offDiag]⟩
  have hA (u : Fin N) :
      (∑ v, (splitChannel K M N).symm (Hc,Hd) (j,j,u,v) * synthesize Ψ x v) =
        ∑ i, (∑ v, A u v * Ψ i v) * projectionComplexVector x i := by
    simp only [splitChannel_direct, synthesize, A, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hD (k : Fin m) (i : Fin n) :
      projectionComplexCell (effectiveDirect j Φ Ψ Hd k i) =
        ∑ u, star (Φ k u) * (∑ v, A u v * Ψ i v) := by rfl
  unfold projectedDirect
  simp only [hA, realFrame, LinearMap.coe_mk, AddHom.coe_mk]
  apply congrArg projectionRealVector
  funext k
  simp only [hD, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The projected interference excludes the intended transmitter and
therefore has the same law for every choice of direct channels. -/
theorem projectedCrossLaw_split (T : (Fin N → ℂ) →ₗ[ℝ] (Fin n → ℝ))
    (μ : Fin K → Measure (Fin M → ℂ)) :
    projectedCrossLaw ((splitChannel K M N).symm (Hc,Hd)) j T μ =
      projectedCrossLaw ((splitChannel K M N).symm (Hc,0)) j T μ := by
  unfold projectedCrossLaw
  congr 1
  funext x
  apply congrArg T
  funext u
  apply Finset.sum_congr rfl
  intro i _
  simp only [splitChannel_cross Hc Hd j i.val i.property, splitChannel_cross Hc 0 j i.val i.property]

open Lean in
run_cmd do
  for decl in #[``continuous_synthesize, ``splitChannel_direct, ``splitChannel_cross,
      ``projectedDirect_synthesize, ``projectedCrossLaw_split] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
