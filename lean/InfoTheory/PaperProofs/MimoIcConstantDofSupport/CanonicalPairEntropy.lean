import InfoTheory.PaperProofs.MimoIcConstantDofSupport.UnconditionalPairEntropy
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentGaussianEntropy
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

theorem canonical_entropy_eq_positive_reference {X : Type*} [MeasurableSpace X]
    (η Q : Measure X) [SigmaFinite η] [IsProbabilityMeasure Q]
    (q : X → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 < q x)
    (hQ : Q = η.withDensity (fun x => ENNReal.ofReal (q x)))
    (P : Measure X) [IsProbabilityMeasure P]
    (hfinite : klDiv P Q ≠ ⊤) (hcost : Integrable (fun x => -Real.log (q x)) P) :
    canonicalDensityEntropy η P = (∫ x, -Real.log (q x) ∂P) - (klDiv P Q).toReal := by
  have hQac : Q ≪ η := by rw [hQ]; exact withDensity_absolutelyContinuous _ _
  have hPac : P ≪ η := (klDiv_ne_top_iff.mp hfinite).1.trans hQac
  let g := fun x => (P.rnDeriv η x).toReal
  have hg : Measurable g := (Measure.measurable_rnDeriv P η).ennreal_toReal
  have hg0 (x) : 0 ≤ g x := ENNReal.toReal_nonneg
  exact (reference_density_entropy η g q hg hq hg0 hq0 P Q
    (canonicalDensity_representation η P hPac) hQ hfinite hcost).2

theorem canonical_pair_entropy_chain {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (ηx : Measure X) (ηy : Measure Y) [SigmaFinite ηx] [SigmaFinite ηy]
    (Qx : Measure X) (Qy : Measure Y) [IsProbabilityMeasure Qx] [IsProbabilityMeasure Qy]
    (qx : X → ℝ) (qy : Y → ℝ) (hqx : Measurable qx) (hqy : Measurable qy)
    (hqx0 : ∀ x, 0 < qx x) (hqy0 : ∀ y, 0 < qy y)
    (hQx : Qx = ηx.withDensity (fun x => ENNReal.ofReal (qx x)))
    (hQy : Qy = ηy.withDensity (fun y => ENNReal.ofReal (qy y)))
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (hix : Integrable (fun z : X × Y => -Real.log (qx z.1)) P)
    (hiy : Integrable (fun z : X × Y => -Real.log (qy z.2)) P)
    (hfinite : klDiv P (Qx.prod Qy) ≠ ⊤) :
    canonicalDensityEntropy (ηx.prod ηy) P = canonicalDensityEntropy ηx P.fst +
      conditionalReferenceEntropy P Qy (fun y => -Real.log (qy y)) := by
  let q : X × Y → ℝ := fun z => qx z.1 * qy z.2
  have hq : Measurable q := (hqx.comp measurable_fst).mul (hqy.comp measurable_snd)
  have hq0 (z) : 0 < q z := mul_pos (hqx0 _) (hqy0 _)
  have hQ : Qx.prod Qy = (ηx.prod ηy).withDensity (fun z => ENNReal.ofReal (q z)) := by
    have hfx : Measurable (fun x => ENNReal.ofReal (qx x)) := ENNReal.measurable_ofReal.comp hqx
    have hfy : Measurable (fun y => ENNReal.ofReal (qy y)) := ENNReal.measurable_ofReal.comp hqy
    rw [hQx,hQy,prod_withDensity hfx hfy]
    congr 1
    funext z
    exact (ENNReal.ofReal_mul (hqx0 z.1).le).symm
  have hlog (z : X × Y) : -Real.log (q z) = -Real.log (qx z.1) + -Real.log (qy z.2) := by
    rw [show q z = qx z.1 * qy z.2 from rfl, Real.log_mul (hqx0 _).ne' (hqy0 _).ne']
    ring
  have hc : Integrable (fun z => -Real.log (q z)) P := by
    convert hix.add hiy using 1 <;> funext z <;> exact hlog z
  have hfstfin : klDiv P.fst Qx ≠ ⊤ := by
    have hh := klDiv_map_le P (Qx.prod Qy) measurable_fst
    rw [Measure.map_fst_prod,measure_univ,one_smul] at hh
    exact ne_top_of_le_ne_top hfinite hh
  have hcostx : Integrable (fun x => -Real.log (qx x)) P.fst := by
    exact (integrable_map_measure (hqx.log.neg).aestronglyMeasurable measurable_fst.aemeasurable).2 hix
  have hp := canonical_entropy_eq_positive_reference (ηx.prod ηy) (Qx.prod Qy) q hq hq0 hQ P hfinite hc
  have hx := canonical_entropy_eq_positive_reference ηx Qx qx hqx hqx0 hQx P.fst hfstfin hcostx
  have hh := unconditional_reference_pair_chain P Qx Qy (fun x => -Real.log (qx x))
    (fun y => -Real.log (qy y)) hqx.log.neg hqy.log.neg hix hiy hfinite
  rw [hp,hx]
  convert hh using 2
  apply integral_congr_ae
  exact Filter.Eventually.of_forall hlog
open Lean in
run_cmd do
  for decl in #[``canonical_entropy_eq_positive_reference, ``canonical_pair_entropy_chain] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
