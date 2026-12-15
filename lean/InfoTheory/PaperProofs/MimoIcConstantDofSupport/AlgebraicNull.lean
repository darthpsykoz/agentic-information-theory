import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-! Nullity of a proper complex algebraic set by slicing along real lines. -/

noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory Filter Set

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem line_exception_finite (p : MvPolynomial ι ℂ) {a : ι → ℂ}
    (ha : MvPolynomial.eval a p ≠ 0) (x : ι → ℂ) :
    {t : ℝ | MvPolynomial.eval (a + t • x) p = 0}.Finite := by
  let g (i : ι) := Polynomial.C (a i) + Polynomial.X * Polynomial.C (x i)
  let q := MvPolynomial.eval₂ Polynomial.C g p
  have he (t : ℝ) : q.eval (t:ℂ) = MvPolynomial.eval (a + t • x) p := by
    change Polynomial.evalRingHom (t:ℂ) (MvPolynomial.eval₂ Polynomial.C g p) =
      MvPolynomial.eval₂ (RingHom.id ℂ) (a + t • x) p
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext z
      simp
    · funext i
      simp [g,Complex.real_smul]
      exact mul_comm _ _
  have hq : q ≠ 0 := by
    intro hz
    apply ha
    simpa [hz] using (he 0).symm
  refine ((Polynomial.finite_setOfPred_isRoot hq).preimage
    (f := Complex.ofReal) Complex.ofReal_injective.injOn).subset ?_
  intro t ht
  exact (he t).trans ht

theorem polynomial_nonzero_ae (p : MvPolynomial ι ℂ) {a : ι → ℂ}
    (ha : MvPolynomial.eval a p ≠ 0) :
    ∀ᵐ x : ι → ℂ, MvPolynomial.eval x p ≠ 0 := by
  have hs : ∀ᵐ x : ι → ℂ, ∀ᵐ t : ℝ, MvPolynomial.eval (a + t • x) p ≠ 0 := by
    refine Eventually.of_forall fun x => ?_
    rw [ae_iff]
    simpa using (line_exception_finite p ha x).countable.measure_zero volume
  have hm : MeasurableSet {z : (ι → ℂ) × ℝ | MvPolynomial.eval (a + z.2 • z.1) p ≠ 0} :=
    (isOpen_ne_fun (p.continuous_eval.comp (continuous_const.add
      (continuous_snd.smul continuous_fst))) continuous_const).measurableSet
  obtain ⟨t,ht,h⟩ := ((volume.ae_ne (0:ℝ)).and ((Measure.ae_ae_comm hm).mp hs)).exists
  have hh := (Measure.quasiMeasurePreserving_smul (volume : Measure (ι → ℂ))
    (inv_ne_zero ht)).ae h
  have h' := (quasiMeasurePreserving_add_left volume (-a)).ae hh
  simpa [smul_inv_smul₀ ht] using h'


/-- A common zero locus, written in point-separating form. -/
def AlgebraicSet (s : Set (ι → ℂ)) : Prop :=
  ∀ a, a ∉ s → ∃ p : MvPolynomial ι ℂ, MvPolynomial.eval a p ≠ 0 ∧
    ∀ x ∈ s, MvPolynomial.eval x p = 0

theorem AlgebraicSet.ae_avoid {s : Set (ι → ℂ)} (hs : AlgebraicSet s)
    (hp : s ≠ univ) : ∀ᵐ x : ι → ℂ, x ∉ s := by
  obtain ⟨a,ha⟩ := not_forall.mp (mt Set.eq_univ_of_forall hp)
  obtain ⟨p,hp,hz⟩ := hs a ha
  filter_upwards [polynomial_nonzero_ae p hp] with x hx
  exact fun h => hx (hz x h)

omit [Fintype ι] in
theorem algebraic_finite_union {α : Type} [Fintype α] (s : α → Set (ι → ℂ))
    (hs : ∀ i, AlgebraicSet (s i)) : AlgebraicSet (⋃ i, s i) := by
  classical
  intro a ha
  choose p hn hz using fun i => hs i a (fun hi => ha (mem_iUnion.mpr ⟨i,hi⟩))
  refine ⟨∏ i, p i,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hz i x hi)


run_cmd do
  for result in #[``line_exception_finite, ``polynomial_nonzero_ae, ``AlgebraicSet.ae_avoid, ``algebraic_finite_union] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
