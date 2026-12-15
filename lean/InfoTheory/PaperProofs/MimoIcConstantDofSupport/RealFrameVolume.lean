import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFrame
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

/-- Apply the real quadrature matrix of a complex frame to physical Cartesian
coordinates. -/
def realFrameCoordinates {N : ℕ} (F : Fin N → Fin N → ℂ) (x : Fin N × Bool → ℝ) :
    Fin (N*2) → ℝ :=
  fun i => ∑ u : Fin N × Bool,
    realFrame F (Pi.single u.1 (if u.2 then Complex.I else 1)) i * x u

/-- The quadrature matrix of a complete complex orthonormal frame preserves
Lebesgue measure. -/
theorem realFrameCoordinates_measurePreserving {N : ℕ} (F : Fin N → Fin N → ℂ)
    (hF : ∀ i k, ∑ b, star (F i b) * F k b = if i = k then (1 : ℂ) else 0) :
    MeasurePreserving (realFrameCoordinates F) volume volume := by
  let row : Fin (N*2) → EuclideanSpace ℝ (Fin N × Bool) := fun i =>
    WithLp.toLp 2 (fun u => realFrame F (Pi.single u.1 (if u.2 then Complex.I else 1)) i)
  have ho : Orthonormal ℝ row := by
    rw [orthonormal_iff_ite]
    intro i k
    have hh := realFrame_orthonormal F hF i k
    change inner ℝ (row i) (row k) = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [row, dotProduct, mul_comm] using hh
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range row) := by
    have h := ho.linearIndependent.span_eq_top_of_card_eq_finrank'
    apply le_of_eq
    symm
    apply h
    simp
  let b : OrthonormalBasis (Fin (N*2)) ℝ (EuclideanSpace ℝ (Fin N × Bool)) :=
    OrthonormalBasis.mk ho hspan
  have hm := PiLp.volume_preserving_ofLp (Fin (N*2)) |>.comp
    (b.measurePreserving_repr.comp (PiLp.volume_preserving_toLp (Fin N × Bool)))
  convert hm using 1
  funext x i
  change realFrameCoordinates F x i = b.repr (WithLp.toLp 2 x) i
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_mk]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [realFrameCoordinates, row, dotProduct, mul_comm]

open Lean in
run_cmd do
  for decl in #[``realFrameCoordinates_measurePreserving] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
