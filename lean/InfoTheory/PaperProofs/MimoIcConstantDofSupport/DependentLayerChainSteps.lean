import InfoTheory.PaperProofs.MimoIcConstantDofSupport.DependentLayerChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReferenceDensity

/-! Stepwise conditional KL and finite dependent-layer entropy chains. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal ProbabilityTheory

/-- Extended conditional KL separates the last layer without finiteness assumptions. -/
theorem dependent_layer_kl_last_step {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (n : ℕ) (P : Measure (Γ × (∀ i : Fin (n+1), E i.val))) [IsProbabilityMeasure P]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)] :
    conditionalReferenceKL P (Measure.pi (fun i : Fin (n+1) => Q i.val)) =
      conditionalReferenceKL (P.map (fun z => (z.1, fun i : Fin n => z.2 i.castSucc)))
        (Measure.pi (fun i : Fin n => Q i.val)) +
      conditionalReferenceKL (P.map (fun z => ((z.1,fun i : Fin n => z.2 i.castSucc), z.2 (Fin.last n)))) (Q n) := by
  let e := dependentLayerSplit (fun i : Fin (n+1) => E i.val)
  let T : Γ × (∀ i : Fin (n+1), E i.val) → Γ × ((∀ i : Fin n, E i.val) × E n) := Prod.map id e
  let R := P.map T
  have ht : Measurable T := measurable_id.prodMap e.measurable
  haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hk := conditionalReferenceKL_output_equiv P (Measure.pi (fun i : Fin (n+1) => Q i.val)) e
  rw [dependentLayerSplit_map_pi] at hk
  simp only [Fin.val_castSucc, Fin.val_last] at hk
  have hh := conditionalReferenceKL_pair_chain R (Measure.pi (fun i : Fin n => Q i.val)) (Q n)
  have hmap1 : R.map (fun z => (z.1,z.2.1)) =
      P.map (fun z => (z.1,fun i : Fin n => z.2 i.castSucc)) := by
    rw [show R = P.map T from rfl, Measure.map_map (by fun_prop) ht]
    congr 1
  have hmap2 : R.map (MeasurableEquiv.prodAssoc.symm : Γ × ((∀ i : Fin n, E i.val) × E n) ≃ᵐ (Γ × (∀ i : Fin n, E i.val)) × E n) =
      P.map (fun z => ((z.1,fun i : Fin n => z.2 i.castSucc),z.2 (Fin.last n))) := by
    rw [show R = P.map T from rfl, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable ht]
    congr 1
  rw [← hk]
  exact hh.trans (by rw [hmap1,hmap2])

/-- Conditional KL of an empty dependent block vanishes. -/
theorem dependent_layer_kl_empty {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)]
    (P : Measure (Γ × (∀ i : Fin 0, E i.val))) [IsProbabilityMeasure P]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)] :
    conditionalReferenceKL P (Measure.pi (fun i : Fin 0 => Q i.val)) = 0 := by
  let z : ∀ i : Fin 0, E i.val := fun i => Fin.elim0 i
  have hprod : P.fst.prod (Measure.pi (fun i : Fin 0 => Q i.val)) = P := by
    rw [Measure.pi_of_empty _ z, Measure.prod_dirac, Measure.fst,
      Measure.map_map (by fun_prop) measurable_fst]
    have he : (fun a : Γ × (∀ i : Fin 0, E i.val) => (a.1,z)) = id := by
      funext a
      cases a with
      | mk x y => congr 1; exact Subsingleton.elim _ _
    change P.map (fun a => (a.1,z)) = P
    rw [he, Measure.map_id]
  unfold conditionalReferenceKL
  rw [hprod, klDiv_self]

/-- Finiteness of the actual single-layer conditional KL costs implies
finiteness of the KL cost of the entire block. -/
theorem dependent_layer_kl_finite_of_steps {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (n : ℕ) (P : Measure (Γ × (∀ i : Fin n, E i.val))) [IsProbabilityMeasure P]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (hsteps : ∀ t : Fin n, conditionalReferenceKL (dependentLayerPastJoint P t) (Q t.val) ≠ ⊤) :
    conditionalReferenceKL P (Measure.pi (fun i : Fin n => Q i.val)) ≠ ⊤ := by
  induction n with
  | zero => rw [dependent_layer_kl_empty E P Q]; exact ENNReal.zero_ne_top
  | succ n ih =>
    let pre : Γ × (∀ i : Fin (n+1), E i.val) → Γ × (∀ i : Fin n, E i.val) :=
      fun z => (z.1, fun i => z.2 i.castSucc)
    let R := P.map pre
    have hpre : Measurable pre := by fun_prop
    haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hpre.aemeasurable).mpr inferInstance
    have hpast (i : Fin n) : dependentLayerPastJoint R i = dependentLayerPastJoint P i.castSucc := by
      unfold dependentLayerPastJoint
      rw [show R = P.map pre from rfl, Measure.map_map (by fun_prop) hpre]
      congr 1
    have hprefix : conditionalReferenceKL R (Measure.pi (fun i : Fin n => Q i.val)) ≠ ⊤ :=
      ih R (fun i => by rw [hpast]; exact hsteps i.castSucc)
    rw [dependent_layer_kl_last_step E n P Q, ← show R = P.map pre from rfl]
    apply ENNReal.add_ne_top.mpr
    exact ⟨hprefix, hsteps (Fin.last n)⟩

/-- Stepwise-finite version of the dependent conditional entropy chain rule. -/
theorem dependent_layer_chain_of_steps {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (n : ℕ) (P : Measure (Γ × (∀ i : Fin n, E i.val))) [IsProbabilityMeasure P]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (c : ∀ i, E i → ℝ) (hc : ∀ i, Measurable (c i))
    (hi : ∀ i : Fin n, Integrable (fun z : Γ × (∀ i : Fin n, E i.val) => c i.val (z.2 i)) P)
    (hsteps : ∀ t : Fin n, conditionalReferenceKL (dependentLayerPastJoint P t) (Q t.val) ≠ ⊤) :
    conditionalReferenceEntropy P (Measure.pi (fun i : Fin n => Q i.val)) (dependentLayerCost c) =
      ∑ t : Fin n, conditionalReferenceEntropy (dependentLayerPastJoint P t) (Q t.val) (c t.val) :=
  dependent_layer_chain E n P Q c hc hi (dependent_layer_kl_finite_of_steps E n P Q hsteps)

/-- Attach a deterministic unit conditioning variable. -/
def unitReferenceJoint {X : Type*} [MeasurableSpace X] (μ : Measure X) : Measure (Unit × X) :=
  (Measure.dirac ()).prod μ

instance unitReferenceJoint_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : IsProbabilityMeasure (unitReferenceJoint μ) := by
  unfold unitReferenceJoint
  infer_instance

/-- Unit-conditioned reference KL is the unconditional KL. -/
theorem unitReferenceJoint_kl {X : Type*} [MeasurableSpace X]
    (μ Q : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] :
    conditionalReferenceKL (unitReferenceJoint μ) Q = klDiv μ Q := by
  have h1 := klDiv_map_le μ Q (show Measurable (fun x : X => ((),x)) from by fun_prop)
  have h2 := klDiv_map_le (unitReferenceJoint μ) (unitReferenceJoint Q)
    (show Measurable (Prod.snd : Unit × X → X) from measurable_snd)
  have hs (ν : Measure X) [IsProbabilityMeasure ν] : (unitReferenceJoint ν).snd = ν := by
    exact Measure.snd_prod
  change klDiv (unitReferenceJoint μ) ((unitReferenceJoint μ).fst.prod Q) = _
  rw [show (unitReferenceJoint μ).fst = Measure.dirac () from Measure.fst_prod]
  change klDiv (unitReferenceJoint μ) (unitReferenceJoint Q) = _
  rw [← Measure.dirac_prod, ← Measure.dirac_prod] at h1
  change klDiv (unitReferenceJoint μ) (unitReferenceJoint Q) ≤ _ at h1
  change klDiv ((unitReferenceJoint μ).snd) ((unitReferenceJoint Q).snd) ≤ _ at h2
  rw [hs μ,hs Q] at h2
  exact le_antisymm h1 h2

/-- Unit-conditioned entropy is the unconditional reference entropy. -/
theorem unitReferenceJoint_entropy {X : Type*} [MeasurableSpace X]
    (μ Q : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] (c : X → ℝ) :
    conditionalReferenceEntropy (unitReferenceJoint μ) Q c =
      (∫ x, c x ∂μ) - (klDiv μ Q).toReal := by
  unfold conditionalReferenceEntropy
  rw [show (unitReferenceJoint μ).snd = μ from Measure.snd_prod, unitReferenceJoint_kl]

/-- The unconditioned dependent-layer chain, expressed using a deterministic
unit variable and ordinary joint KL. -/
theorem dependent_layer_unconditional_chain_of_steps
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (n : ℕ) (μ : Measure (∀ i : Fin n, E i.val)) [IsProbabilityMeasure μ]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (c : ∀ i, E i → ℝ) (hc : ∀ i, Measurable (c i))
    (hi : ∀ i : Fin n, Integrable (fun x : (∀ i : Fin n, E i.val) => c i.val (x i)) μ)
    (hsteps : ∀ t : Fin n, conditionalReferenceKL (dependentLayerPastJoint (unitReferenceJoint μ) t) (Q t.val) ≠ ⊤) :
    (∫ x, dependentLayerCost c x ∂μ) - (klDiv μ (Measure.pi (fun i : Fin n => Q i.val))).toReal =
      ∑ t : Fin n, conditionalReferenceEntropy (dependentLayerPastJoint (unitReferenceJoint μ) t) (Q t.val) (c t.val) := by
  have hci (i : Fin n) : Integrable (fun z : Unit × (∀ i : Fin n, E i.val) => c i.val (z.2 i)) (unitReferenceJoint μ) := by
    exact (hi i).comp_snd (Measure.dirac ())
  have h := dependent_layer_chain_of_steps E n (unitReferenceJoint μ) Q c hc hci hsteps
  rwa [unitReferenceJoint_entropy] at h

/-- A finite product of measures with real densities has the product density. -/
theorem dependent_pi_withDensity {ι : Type*} [Fintype ι] (E : ι → Type*) [∀ i, MeasurableSpace (E i)]
    (η : ∀ i, Measure (E i)) [∀ i, SigmaFinite (η i)]
    (q : ∀ i, E i → ℝ) (hq0 : ∀ i x, 0 ≤ q i x)
    (hqi : ∀ i, Integrable (q i) (η i)) :
    Measure.pi (fun i => (η i).withDensity (fun x => ENNReal.ofReal (q i x))) =
      (Measure.pi η).withDensity (fun x => ENNReal.ofReal (∏ i, q i (x i))) := by
  classical
  haveI (i : ι) : IsFiniteMeasure ((η i).withDensity (fun x => ENNReal.ofReal (q i x))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable
      (hqi i).aestronglyMeasurable (Filter.Eventually.of_forall (hq0 i))).2 (hqi i))
  apply Measure.pi_eq
  intro A hA
  rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep hqi).integrableOn]
  · rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
    · apply Finset.prod_congr rfl
      intro i _
      rw [withDensity_apply _ (hA i), ← ofReal_integral_eq_lintegral_ofReal (hqi i).integrableOn]
      exact Filter.Eventually.of_forall (fun x => hq0 i x)
    · exact fun i _ => integral_nonneg (fun x => hq0 i x)
  · exact Filter.Eventually.of_forall (fun x => Finset.prod_nonneg (fun i _ => hq0 i (x i)))

/-- Invertibly changing the conditioning variable leaves reference entropy unchanged. -/
theorem conditionalReferenceEntropy_conditioning_equiv {Γ Δ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace Δ] [MeasurableSpace X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P]
    (Q : Measure X) [IsProbabilityMeasure Q] (c : X → ℝ) (e : Γ ≃ᵐ Δ) :
    conditionalReferenceEntropy (P.map (Prod.map e id)) Q c = conditionalReferenceEntropy P Q c := by
  let F : Γ × X ≃ᵐ Δ × X := MeasurableEquiv.prodCongr e (MeasurableEquiv.refl X)
  have hfst : (P.map F).fst = P.fst.map e := by
    rw [Measure.fst, Measure.map_map measurable_fst F.measurable, Measure.fst,
      Measure.map_map e.measurable measurable_fst]
    rfl
  have hsnd : (P.map F).snd = P.snd := by
    rw [Measure.snd, Measure.map_map measurable_snd F.measurable]
    rfl
  have href : (P.fst.prod Q).map F = (P.fst.map e).prod Q := by
    rw [show (F : Γ × X → Δ × X) = Prod.map e id from rfl,
      ← Measure.map_prod_map P.fst Q e.measurable measurable_id, Measure.map_id]
  have hle := klDiv_map_le P (P.fst.prod Q) F.measurable
  have hge := klDiv_map_le (P.map F) ((P.fst.prod Q).map F) F.symm.measurable
  rw [Measure.map_map F.symm.measurable F.measurable,
    Measure.map_map F.symm.measurable F.measurable, F.symm_comp_self, Measure.map_id, Measure.map_id] at hge
  have hkl : conditionalReferenceKL (P.map F) Q = conditionalReferenceKL P Q := by
    change klDiv (P.map F) ((P.map F).fst.prod Q) = klDiv P (P.fst.prod Q)
    rw [hfst, ← href]
    exact le_antisymm hle hge
  change (∫ x, c x ∂(P.map F).snd) - (conditionalReferenceKL (P.map F) Q).toReal = _
  rw [hsnd,hkl]
  rfl

/-- Adding a deterministic unit to the conditioning variable leaves entropy unchanged. -/
theorem conditionalReferenceEntropy_add_unit {Γ X : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P]
    (Q : Measure X) [IsProbabilityMeasure Q] (c : X → ℝ) :
    conditionalReferenceEntropy (P.map (Prod.map (fun x => ((),x)) id)) Q c =
      conditionalReferenceEntropy P Q c := by
  let e : Γ ≃ᵐ Unit × Γ :=
    { toEquiv := { toFun := fun x => ((),x), invFun := Prod.snd,
                   left_inv := fun _ => rfl, right_inv := by rintro ⟨⟨⟩,x⟩; rfl }
      measurable_toFun := measurable_const.prodMk measurable_id
      measurable_invFun := measurable_snd }
  exact conditionalReferenceEntropy_conditioning_equiv P Q c e

/-- An unconditional layer chain equals Lebesgue density entropy when the
individual references have positive densities. -/
theorem dependent_layer_density_entropy_of_steps
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (η : ∀ i, Measure (E i)) [∀ i, SigmaFinite (η i)]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (q : ∀ i, E i → ℝ) (hq : ∀ i, Measurable (q i)) (hq0 : ∀ i x, 0 < q i x)
    (hqi : ∀ i, Integrable (q i) (η i))
    (hQ : ∀ i, Q i = (η i).withDensity (fun x => ENNReal.ofReal (q i x)))
    (n : ℕ) (μ : Measure (∀ i : Fin n, E i.val)) [IsProbabilityMeasure μ]
    (g : (∀ i : Fin n, E i.val) → ℝ) (hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x)
    (hμ : μ = (Measure.pi (fun i : Fin n => η i.val)).withDensity (fun x => ENNReal.ofReal (g x)))
    (hi : ∀ i : Fin n, Integrable (fun x : (∀ i : Fin n, E i.val) => -Real.log (q i.val (x i))) μ)
    (hsteps : ∀ t : Fin n, conditionalReferenceKL (dependentLayerPastJoint (unitReferenceJoint μ) t) (Q t.val) ≠ ⊤) :
    Integrable (fun x => g x * Real.log (g x)) (Measure.pi (fun i : Fin n => η i.val)) ∧
    -(∫ x, g x * Real.log (g x) ∂(Measure.pi (fun i : Fin n => η i.val))) =
      ∑ t : Fin n, conditionalReferenceEntropy (dependentLayerPastJoint (unitReferenceJoint μ) t)
        (Q t.val) (fun x => -Real.log (q t.val x)) := by
  let c : ∀ i, E i → ℝ := fun i x => -Real.log (q i x)
  let ρ : (∀ i : Fin n, E i.val) → ℝ := fun x => ∏ i, q i.val (x i)
  have hρ : Measurable ρ := Finset.measurable_prod _ (fun i _ => (hq i.val).comp (measurable_pi_apply i))
  have hρ0 : ∀ x, 0 < ρ x := fun x => Finset.prod_pos (fun i _ => hq0 i.val (x i))
  have hρcost (x : ∀ i : Fin n, E i.val) : -Real.log (ρ x) = dependentLayerCost c x := by
    unfold ρ dependentLayerCost c
    rw [Real.log_prod (fun i _ => (hq0 i.val (x i)).ne'), ← Finset.sum_neg_distrib]
  have hci : Integrable (fun x => -Real.log (ρ x)) μ := by
    simp_rw [hρcost,dependentLayerCost]
    exact integrable_finsetSum _ (fun i _ => hi i)
  have hqref : Measure.pi (fun i : Fin n => Q i.val) =
      (Measure.pi (fun i : Fin n => η i.val)).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
    simp_rw [hQ]
    exact dependent_pi_withDensity _ _ _ (fun i x => (hq0 i.val x).le) (fun i => hqi i.val)
  have hkl := dependent_layer_kl_finite_of_steps E n (unitReferenceJoint μ) Q hsteps
  rw [unitReferenceJoint_kl] at hkl
  have hr := reference_density_entropy (Measure.pi (fun i : Fin n => η i.val)) g ρ hg hρ hg0 hρ0
    μ (Measure.pi (fun i : Fin n => Q i.val)) hμ hqref hkl hci
  have hchain := dependent_layer_unconditional_chain_of_steps E n μ Q c
    (fun i => (hq i).log.neg) hi hsteps
  refine ⟨hr.1, ?_⟩
  rw [hr.2]
  simpa only [hρcost] using hchain

open Lean in
run_cmd do
  for decl in #[``dependent_layer_kl_last_step, ``dependent_layer_kl_empty,
      ``dependent_layer_kl_finite_of_steps, ``dependent_layer_chain_of_steps, ``unitReferenceJoint_kl, ``unitReferenceJoint_entropy, ``dependent_layer_unconditional_chain_of_steps, ``dependent_pi_withDensity, ``conditionalReferenceEntropy_conditioning_equiv, ``conditionalReferenceEntropy_add_unit, ``dependent_layer_density_entropy_of_steps] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
