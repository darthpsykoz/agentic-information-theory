import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Constructions.Pi

/-! Conditional independence of finitely many independent user pairs. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped Classical ENNReal ProbabilityTheory
variable {ι Γ E : Type*} [Fintype ι] [MeasurableSpace Γ] [MeasurableSpace E]

/-- Product of finitely many Markov kernels evaluated at their respective inputs. -/
def usersProductKernel (κ : ι → Kernel Γ E) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (ι → Γ) (ι → E) where
  toFun γ := Measure.pi fun i => κ i (γ i)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
    rintro _ ⟨s,hs,rfl⟩
    have hsm (i : ι) : MeasurableSet (s i) := hs i (mem_univ i)
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => ((κ i).measurable_coe (hsm i)).comp (measurable_pi_apply i)

instance usersProductKernel_markov (κ : ι → Kernel Γ E) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (usersProductKernel κ) := by
  constructor
  intro γ
  change IsProbabilityMeasure (Measure.pi fun i => κ i (γ i))
  infer_instance

/-- Integrals of coordinatewise products factor under a finite product law. -/
theorem users_lintegral_product (μ : ι → Measure Γ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ι → Γ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ γ, ∏ i, f i (γ i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  have hi := iIndepFun_pi (μ := μ) (X := f) (fun i => (hf i).aemeasurable)
  have hm : ∀ i, Measurable (fun γ : ι → Γ => f i (γ i)) :=
    fun i => (hf i).comp (measurable_pi_apply i)
  have h := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hi hm
  rw [h]
  apply Finset.prod_congr rfl
  intro i _
  rw [← lintegral_map (hf i) (measurable_pi_apply i), measurePreserving_eval μ i |>.map_eq]

variable [StandardBorelSpace E] [Nonempty E]

/-- Joint law of independent conditioning/input pairs, transposed into a pair
of user tuples. -/
def usersJoint (R : ι → Measure (Γ × E)) : Measure ((ι → Γ) × (ι → E)) :=
  (Measure.pi R).map (MeasurableEquiv.arrowProdEquivProdArrow Γ E ι)

instance usersJoint_prob (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)] :
    IsProbabilityMeasure (usersJoint R) := by
  unfold usersJoint
  exact (Measure.isProbabilityMeasure_map_iff
    (MeasurableEquiv.arrowProdEquivProdArrow Γ E ι).measurable.aemeasurable).mpr inferInstance

/-- The conditioning marginal is the product of the individual marginals. -/
theorem usersJoint_fst (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)] :
    (usersJoint R).fst = Measure.pi (fun i => (R i).fst) := by
  unfold usersJoint Measure.fst
  rw [Measure.map_map measurable_fst (MeasurableEquiv.arrowProdEquivProdArrow Γ E ι).measurable]
  exact Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)

/-- Finite independent user laws disintegrate into the product of their
individual conditional kernels at the observed conditioning tuple. -/
theorem usersJoint_disintegrate (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)] :
    usersJoint R = (Measure.pi fun i => (R i).fst) ⊗ₘ usersProductKernel (fun i => (R i).condKernel) := by
  let μ : ι → Measure Γ := fun i => (R i).fst
  let ν : ι → Measure E := fun i => (R i).snd
  let κ : ι → Kernel Γ E := fun i => (R i).condKernel
  haveI : ∀ i, IsProbabilityMeasure (μ i) := fun i => inferInstance
  haveI : ∀ i, IsProbabilityMeasure (ν i) := fun i => inferInstance
  haveI : ∀ i, IsMarkovKernel (κ i) := fun i => inferInstance
  refine Measure.ext_of_generateFrom_of_iUnion _ (fun _ => univ) ?_
    (isPiSystem_pi.prod isPiSystem_pi) ?_ ?_ ?_ ?_
  · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
    · exact (FiniteSpanningSetsIn.pi (fun i => (μ i).toFiniteSpanningSetsIn)).isCountablySpanning
    · exact (FiniteSpanningSetsIn.pi (fun i => (ν i).toFiniteSpanningSetsIn)).isCountablySpanning
  · exact iUnion_const univ
  · intro n
    refine ⟨univ,⟨fun _ => univ,?_,?_⟩,univ,⟨fun _ => univ,?_,?_⟩,?_⟩ <;> simp
  · intro n
    exact measure_ne_top _ _
  · rintro _ ⟨s,⟨S,hS,rfl⟩,t,⟨T,hT,rfl⟩,rfl⟩
    have hs (i : ι) : MeasurableSet (S i) := hS i (mem_univ i)
    have ht (i : ι) : MeasurableSet (T i) := hT i (mem_univ i)
    have hsπ : MeasurableSet (univ.pi S) := MeasurableSet.univ_pi hs
    have htπ : MeasurableSet (univ.pi T) := MeasurableSet.univ_pi ht
    have he : (MeasurableEquiv.arrowProdEquivProdArrow Γ E ι) ⁻¹' (univ.pi S ×ˢ univ.pi T) =
        univ.pi (fun i => S i ×ˢ T i) := by ext z; simp [MeasurableEquiv.arrowProdEquivProdArrow, Set.mem_pi, forall_and]
    rw [usersJoint, Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow Γ E ι).measurable
      (hsπ.prod htπ), he, Measure.pi_pi, Measure.compProd_apply_prod hsπ htπ]
    change (∏ i, R i (S i ×ˢ T i)) =
      ∫⁻ γ in univ.pi S, (Measure.pi fun i => κ i (γ i)) (univ.pi T) ∂Measure.pi μ
    simp_rw [Measure.pi_pi]
    rw [← lintegral_indicator hsπ]
    have hind : (univ.pi S).indicator (fun γ : ι → Γ => ∏ i, κ i (γ i) (T i)) =
        fun γ => ∏ i, (S i).indicator (fun x => κ i x (T i)) (γ i) := by
      funext γ
      by_cases h : ∀ i, γ i ∈ S i
      · simp [Set.indicator_of_mem, Set.mem_pi, h]
      · push_neg at h
        obtain ⟨i,hi⟩ := h
        have hp : (∏ i, (S i).indicator (fun x => κ i x (T i)) (γ i)) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hi]
        have hn : γ ∉ univ.pi S := by
          simp only [Set.mem_univ_pi]
          exact fun hh => hi (hh i)
        rw [Set.indicator_of_notMem hn, hp]
    rw [hind, users_lintegral_product μ
      (fun i => (S i).indicator (fun x => κ i x (T i)))
      (fun i => ((κ i).measurable_coe (ht i)).indicator (hs i))]
    apply Finset.prod_congr rfl
    intro i _
    rw [lintegral_indicator (hs i), Measure.setLIntegral_condKernel_eq_measure_prod (hs i) (ht i)]

/-- The actual disintegration kernel is the product kernel almost surely. -/
theorem usersJoint_condKernel (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)] :
    (usersJoint R).condKernel =ᵐ[Measure.pi fun i => (R i).fst]
      usersProductKernel (fun i => (R i).condKernel) := by
  have h := ProbabilityTheory.condKernel_compProd (Measure.pi fun i => (R i).fst)
    (usersProductKernel fun i => (R i).condKernel)
  simpa only [← usersJoint_disintegrate R] using h

section Output
variable {F : Type*} [MeasurableSpace F] [StandardBorelSpace F] [Nonempty F]

/-- The joint law of conditioning variables and an arbitrary measurable
function of the independent input tuple, including every linear output. -/
def usersOutputJoint (R : ι → Measure (Γ × E)) (f : (ι → E) → F) :
    Measure ((ι → Γ) × F) := (usersJoint R).map (Prod.map id f)

theorem usersOutputJoint_disintegrate (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)]
    (f : (ι → E) → F) (hf : Measurable f) :
    usersOutputJoint R f = (Measure.pi fun i => (R i).fst) ⊗ₘ
      (usersProductKernel (fun i => (R i).condKernel)).map f := by
  rw [usersOutputJoint, usersJoint_disintegrate, Measure.compProd_map hf]

/-- A measurable output preserves probability, without requiring a separate
finite-measure premise. -/
theorem usersOutputJoint_probability (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)]
    (f : (ι → E) → F) (hf : Measurable f) : IsProbabilityMeasure (usersOutputJoint R f) := by
  unfold usersOutputJoint
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMap hf).aemeasurable).mpr inferInstance

/-- The actual conditional output kernel is the pushforward of the product
of the users' conditional laws, for almost every conditioning tuple. -/
theorem usersOutputJoint_condKernel (R : ι → Measure (Γ × E)) [∀ i, IsProbabilityMeasure (R i)]
    (f : (ι → E) → F) (hf : Measurable f) :
    letI : IsProbabilityMeasure (usersOutputJoint R f) := usersOutputJoint_probability R f hf
    (usersOutputJoint R f).condKernel =ᵐ[Measure.pi fun i => (R i).fst]
      (usersProductKernel (fun i => (R i).condKernel)).map f := by
  letI : IsMarkovKernel ((usersProductKernel (fun i => (R i).condKernel)).map f) :=
    Kernel.IsMarkovKernel.map _ hf
  have h := ProbabilityTheory.condKernel_compProd (Measure.pi fun i => (R i).fst)
    ((usersProductKernel (fun i => (R i).condKernel)).map f)
  simpa only [← usersOutputJoint_disintegrate R f hf] using h


end Output

open Lean in
run_cmd do
  for decl in #[``usersProductKernel_markov, ``users_lintegral_product, ``usersJoint_prob, ``usersJoint_fst, ``usersJoint_disintegrate, ``usersJoint_condKernel, ``usersOutputJoint_disintegrate, ``usersOutputJoint_condKernel, ``usersOutputJoint_probability] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
