import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalBlockChain

/-! Conditional chain rule for unequal, time-indexed real-coordinate layers. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal ProbabilityTheory


/-- Split a dependent tuple into prefix and last coordinate. -/
def dependentLayerSplit {n : ℕ} (α : Fin (n+1) → Type*) [∀ i, MeasurableSpace (α i)] :
    (∀ i, α i) ≃ᵐ (∀ i : Fin n, α i.castSucc) × α (Fin.last n) where
  toEquiv := (Fin.snocEquiv α).symm.trans (Equiv.prodComm _ _)
  measurable_toFun := by
    apply Measurable.prodMk
    · apply measurable_pi_iff.mpr
      intro i
      exact measurable_pi_apply i.castSucc
    · exact measurable_pi_apply (Fin.last n)
  measurable_invFun := by
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using (measurable_snd : Measurable (Prod.snd : (∀ i : Fin n, α i.castSucc) × α (Fin.last n) → α (Fin.last n)))
    · simpa [Fin.snocEquiv, Equiv.trans, Equiv.prodComm, Function.comp_def] using (measurable_pi_apply (X := fun i : Fin n => α i.castSucc) j).comp measurable_fst

@[simp] theorem dependentLayerSplit_apply {n : ℕ} (α : Fin (n+1) → Type*) [∀ i, MeasurableSpace (α i)]
    (x : ∀ i, α i) :
    dependentLayerSplit α x = (fun i : Fin n => x i.castSucc, x (Fin.last n)) := rfl

/-- Product references split into the prefix reference and last reference. -/
theorem dependentLayerSplit_map_pi {n : ℕ} (α : Fin (n+1) → Type*) [∀ i, MeasurableSpace (α i)]
    (Q : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (Q i)] :
    (Measure.pi Q).map (dependentLayerSplit α) =
      (Measure.pi (fun i : Fin n => Q i.castSucc)).prod (Q (Fin.last n)) := by
  let e := dependentLayerSplit α
  have hh : ((Measure.pi (fun i : Fin n => Q i.castSucc)).prod (Q (Fin.last n))).map e.symm =
      Measure.pi Q := by
    symm
    apply Measure.pi_eq
    intro A hA
    rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hA)]
    have hset : e.symm ⁻¹' Set.univ.pi A =
        (Set.univ.pi (fun i : Fin n => A i.castSucc)) ×ˢ A (Fin.last n) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      have he : e (e.symm z) = z := e.apply_symm_apply z
      rw [dependentLayerSplit_apply] at he
      have hp (i : Fin n) : e.symm z i.castSucc = z.1 i := congrFun (congrArg Prod.fst he) i
      have hl : e.symm z (Fin.last n) = z.2 := congrArg Prod.snd he
      constructor
      · intro h
        exact ⟨fun i => hp i ▸ h i.castSucc, hl ▸ h (Fin.last n)⟩
      · rintro ⟨hpre,hlast⟩ i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact hl.symm ▸ hlast
        · exact (hp j).symm ▸ hpre j
    rw [hset, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
    <;> simp [mul_comm]
  have h := congrArg (fun μ => μ.map e) hh
  rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id] at h
  exact h.symm

/-- Sum of the individual reference costs. -/
def dependentLayerCost {E : ℕ → Type*} (c : ∀ i, E i → ℝ) {n : ℕ} (x : ∀ i : Fin n, E i.val) : ℝ :=
  ∑ i, c i.val (x i)

/-- Splitting the last coordinate gives one step of the dependent chain rule. -/
theorem dependent_layer_last_step {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (n : ℕ) (P : Measure (Γ × (∀ i : Fin (n+1), E i.val))) [IsProbabilityMeasure P]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (c : ∀ i, E i → ℝ) (hc : ∀ i, Measurable (c i))
    (hi : ∀ i : Fin (n+1), Integrable (fun z : Γ × (∀ i : Fin (n+1), E i.val) => c i.val (z.2 i)) P)
    (hfinite : conditionalReferenceKL P (Measure.pi (fun i : Fin (n+1) => Q i.val)) ≠ ⊤) :
    conditionalReferenceEntropy P (Measure.pi (fun i : Fin (n+1) => Q i.val)) (dependentLayerCost c) =
      conditionalReferenceEntropy (P.map (fun z => (z.1, fun i : Fin n => z.2 i.castSucc)))
        (Measure.pi (fun i : Fin n => Q i.val)) (dependentLayerCost c) +
      conditionalReferenceEntropy (P.map (fun z => ((z.1,fun i : Fin n => z.2 i.castSucc), z.2 (Fin.last n)))) (Q n) (c n) := by
  let e := dependentLayerSplit (fun i : Fin (n+1) => E i.val)
  let T : Γ × (∀ i : Fin (n+1), E i.val) → Γ × ((∀ i : Fin n, E i.val) × E n) := Prod.map id e
  let R := P.map T
  have ht : Measurable T := measurable_id.prodMap e.measurable
  haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hprefix : Measurable (dependentLayerCost c : (∀ i : Fin n, E i.val) → ℝ) := by
    unfold dependentLayerCost
    exact Finset.measurable_sum _ (fun i _ => (hc i.val).comp (measurable_pi_apply i))
  have hfull : Measurable (dependentLayerCost c : (∀ i : Fin (n+1), E i.val) → ℝ) := by
    unfold dependentLayerCost
    exact Finset.measurable_sum _ (fun i _ => (hc i.val).comp (measurable_pi_apply i))
  have hcost : (dependentLayerCost c : (∀ i : Fin (n+1), E i.val) → ℝ) ∘ e.symm =
      fun z => dependentLayerCost c z.1 + c n z.2 := by
    funext z
    have he : e (e.symm z) = z := e.apply_symm_apply z
    rw [dependentLayerSplit_apply] at he
    have hlast : e.symm z (Fin.last n) = z.2 := congrArg Prod.snd he
    have hfirst (i : Fin n) : e.symm z i.castSucc = z.1 i := congrFun (congrArg Prod.fst he) i
    simp [dependentLayerCost, Fin.sum_univ_castSucc, hlast, hfirst]
  have he := conditionalReferenceEntropy_output_equiv P (Measure.pi (fun i : Fin (n+1) => Q i.val))
    (dependentLayerCost c) hfull e
  rw [hcost, dependentLayerSplit_map_pi] at he
  have hk := conditionalReferenceKL_output_equiv P (Measure.pi (fun i : Fin (n+1) => Q i.val)) e
  rw [dependentLayerSplit_map_pi] at hk
  simp only [Fin.val_castSucc, Fin.val_last] at he hk
  have hf : conditionalReferenceKL R ((Measure.pi (fun i : Fin n => Q i.val)).prod (Q n)) ≠ ⊤ := by
    change conditionalReferenceKL (P.map T) _ ≠ ⊤
    rw [hk]
    exact hfinite
  have hix : Integrable (fun z : Γ × ((∀ i : Fin n, E i.val) × E n) => dependentLayerCost c z.2.1) R := by
    apply (integrable_map_measure (hprefix.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable ht.aemeasurable).2
    simpa [T,e,dependentLayerSplit_apply,dependentLayerCost,Function.comp_def] using
      (integrable_finsetSum _ (fun i _ => hi i.castSucc))
  have hiy : Integrable (fun z : Γ × ((∀ i : Fin n, E i.val) × E n) => c n z.2.2) R := by
    apply (integrable_map_measure ((hc n).comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable ht.aemeasurable).2
    simpa [T,e,dependentLayerSplit_apply,Function.comp_def] using hi (Fin.last n)
  have hh := conditionalReferenceEntropy_pair_chain R (Measure.pi (fun i : Fin n => Q i.val)) (Q n)
    (dependentLayerCost c) (c n) hprefix (hc n) hix hiy hf
  have hmap1 : R.map (fun z => (z.1,z.2.1)) =
      P.map (fun z => (z.1,fun i : Fin n => z.2 i.castSucc)) := by
    rw [show R = P.map T from rfl, Measure.map_map (by fun_prop) ht]
    congr 1
  have hmap2 : R.map (MeasurableEquiv.prodAssoc.symm : Γ × ((∀ i : Fin n, E i.val) × E n) ≃ᵐ (Γ × (∀ i : Fin n, E i.val)) × E n) =
      P.map (fun z => ((z.1,fun i : Fin n => z.2 i.castSucc),z.2 (Fin.last n))) := by
    rw [show R = P.map T from rfl, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable ht]
    congr 1
  rw [← he]
  exact hh.trans (by rw [hmap1,hmap2])

/-- The empty dependent tuple has zero conditional reference entropy. -/
theorem dependent_layer_empty {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)]
    (P : Measure (Γ × (∀ i : Fin 0, E i.val))) [IsProbabilityMeasure P]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)] (c : ∀ i, E i → ℝ) :
    conditionalReferenceEntropy P (Measure.pi (fun i : Fin 0 => Q i.val)) (dependentLayerCost c) = 0 := by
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
  unfold conditionalReferenceEntropy conditionalReferenceKL
  rw [hprod, klDiv_self]
  simp [dependentLayerCost]

/-- The prefix of a finite-KL dependent block also has finite conditional KL. -/
theorem dependent_layer_prefix_kl_finite {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (n : ℕ) (P : Measure (Γ × (∀ i : Fin (n+1), E i.val))) [IsProbabilityMeasure P]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (hfinite : conditionalReferenceKL P (Measure.pi (fun i : Fin (n+1) => Q i.val)) ≠ ⊤) :
    conditionalReferenceKL (P.map (fun z => (z.1, fun i : Fin n => z.2 i.castSucc)))
      (Measure.pi (fun i : Fin n => Q i.val)) ≠ ⊤ := by
  let e := dependentLayerSplit (fun i : Fin (n+1) => E i.val)
  let T : Γ × (∀ i : Fin (n+1), E i.val) → Γ × ((∀ i : Fin n, E i.val) × E n) := Prod.map id e
  let R := P.map T
  have ht : Measurable T := measurable_id.prodMap e.measurable
  haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hk := conditionalReferenceKL_output_equiv P (Measure.pi (fun i : Fin (n+1) => Q i.val)) e
  rw [dependentLayerSplit_map_pi] at hk
  simp only [Fin.val_castSucc, Fin.val_last] at hk
  have hf : conditionalReferenceKL R ((Measure.pi (fun i : Fin n => Q i.val)).prod (Q n)) ≠ ⊤ := by
    change conditionalReferenceKL (P.map T) _ ≠ ⊤
    rw [hk]
    exact hfinite
  have hh := conditionalReferenceKL_pair_chain R (Measure.pi (fun i : Fin n => Q i.val)) (Q n)
  have hp := (ENNReal.add_ne_top.mp (hh ▸ hf)).1
  have hmap : R.map (fun z => (z.1,z.2.1)) =
      P.map (fun z => (z.1,fun i : Fin n => z.2 i.castSucc)) := by
    rw [show R = P.map T from rfl, Measure.map_map (by fun_prop) ht]
    congr 1
  rwa [hmap] at hp

/-- The current layer together with the conditioning variable and its true prefix. -/
def dependentLayerPastJoint {Γ : Type*} [MeasurableSpace Γ] {E : ℕ → Type*}
    [∀ i, MeasurableSpace (E i)] {n : ℕ} (P : Measure (Γ × (∀ i : Fin n, E i.val))) (t : Fin n) :
    Measure ((Γ × (∀ i : Fin t.val, E i.val)) × E t.val) :=
  P.map (fun z => ((z.1, fun i => z.2 ⟨i.val,lt_trans i.isLt t.isLt⟩),z.2 t))

/-- Chain rule for unequal layer types, in increasing order with the exact past. -/
theorem dependent_layer_chain {Γ : Type*} [MeasurableSpace Γ]
    (E : ℕ → Type*) [∀ i, MeasurableSpace (E i)] [∀ i, StandardBorelSpace (E i)] [∀ i, Nonempty (E i)]
    (n : ℕ) (P : Measure (Γ × (∀ i : Fin n, E i.val))) [IsProbabilityMeasure P]
    (Q : ∀ i, Measure (E i)) [∀ i, IsProbabilityMeasure (Q i)]
    (c : ∀ i, E i → ℝ) (hc : ∀ i, Measurable (c i))
    (hi : ∀ i : Fin n, Integrable (fun z : Γ × (∀ i : Fin n, E i.val) => c i.val (z.2 i)) P)
    (hfinite : conditionalReferenceKL P (Measure.pi (fun i : Fin n => Q i.val)) ≠ ⊤) :
    conditionalReferenceEntropy P (Measure.pi (fun i : Fin n => Q i.val)) (dependentLayerCost c) =
      ∑ t : Fin n, conditionalReferenceEntropy (dependentLayerPastJoint P t) (Q t.val) (c t.val) := by
  induction n with
  | zero => simpa using dependent_layer_empty E P Q c
  | succ n ih =>
    let pre : Γ × (∀ i : Fin (n+1), E i.val) → Γ × (∀ i : Fin n, E i.val) :=
      fun z => (z.1, fun i => z.2 i.castSucc)
    let R := P.map pre
    have hpre : Measurable pre := by fun_prop
    haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hpre.aemeasurable).mpr inferInstance
    have hcost (i : Fin n) : Integrable (fun z : Γ × (∀ i : Fin n, E i.val) => c i.val (z.2 i)) R := by
      apply (integrable_map_measure ((hc i.val).comp ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable hpre.aemeasurable).2
      exact hi i.castSucc
    have hkl : conditionalReferenceKL R (Measure.pi (fun i : Fin n => Q i.val)) ≠ ⊤ :=
      dependent_layer_prefix_kl_finite E n P Q hfinite
    have hind := ih R hcost hkl
    rw [dependent_layer_last_step E n P Q c hc hi hfinite, ← show R = P.map pre from rfl, hind,
      Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      congr 1
      unfold dependentLayerPastJoint
      rw [show R = P.map pre from rfl, Measure.map_map (by fun_prop) hpre]
      congr 1

open Lean in
run_cmd do
  for decl in #[``dependentLayerSplit_apply, ``dependentLayerSplit_map_pi, ``dependent_layer_last_step, ``dependent_layer_empty, ``dependent_layer_prefix_kl_finite, ``dependent_layer_chain] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
