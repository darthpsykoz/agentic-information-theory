import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConditionalReferenceEntropy
import Mathlib.MeasureTheory.Constructions.Pi

/-! Reference entropy chain rules for finite blocks. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal ProbabilityTheory

/-- Conditional reference KL is invariant under an invertible output change. -/
theorem conditionalReferenceKL_output_equiv {Γ X Y : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P]
    (Q : Measure X) [IsProbabilityMeasure Q] (e : X ≃ᵐ Y) :
    conditionalReferenceKL (P.map (Prod.map id e)) (Q.map e) = conditionalReferenceKL P Q := by
  let E : Γ × X ≃ᵐ Γ × Y := MeasurableEquiv.prodCongr (MeasurableEquiv.refl Γ) e
  have hfst : (P.map E).fst = P.fst := by
    rw [Measure.fst, Measure.map_map measurable_fst E.measurable]
    rfl
  have href : (P.fst.prod Q).map E = P.fst.prod (Q.map e) := by
    rw [show (E : Γ × X → Γ × Y) = Prod.map id e from rfl,
      ← Measure.map_prod_map P.fst Q measurable_id e.measurable, Measure.map_id]
  have hle := klDiv_map_le P (P.fst.prod Q) E.measurable
  have hge := klDiv_map_le (P.map E) ((P.fst.prod Q).map E) E.symm.measurable
  rw [Measure.map_map E.symm.measurable E.measurable,
    Measure.map_map E.symm.measurable E.measurable, E.symm_comp_self, Measure.map_id, Measure.map_id] at hge
  change klDiv (P.map E) ((P.map E).fst.prod (Q.map e)) = klDiv P (P.fst.prod Q)
  rw [hfst, ← href]
  exact le_antisymm hle hge

/-- A reference entropy is unchanged when its output and reference cost are
transported along a measurable equivalence. -/
theorem conditionalReferenceEntropy_output_equiv {Γ X Y : Type*}
    [MeasurableSpace Γ] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (Γ × X)) [IsProbabilityMeasure P]
    (Q : Measure X) [IsProbabilityMeasure Q] (c : X → ℝ) (hc : Measurable c)
    (e : X ≃ᵐ Y) :
    conditionalReferenceEntropy (P.map (Prod.map id e)) (Q.map e) (c ∘ e.symm) =
      conditionalReferenceEntropy P Q c := by
  have hsnd : (P.map (Prod.map id e)).snd = P.snd.map e := by
    rw [Measure.snd, Measure.map_map measurable_snd (measurable_id.prodMap e.measurable),
      Measure.snd, Measure.map_map e.measurable measurable_snd]
    rfl
  unfold conditionalReferenceEntropy
  rw [hsnd, integral_map e.measurable.aemeasurable (hc.comp e.symm.measurable).aestronglyMeasurable,
    conditionalReferenceKL_output_equiv]
  simp

/-- Split a finite tuple into its prefix and last entry. -/
def blockSplit (E : Type*) [MeasurableSpace E] (n : ℕ) :
    (Fin (n+1) → E) ≃ᵐ (Fin n → E) × E :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) (Fin.last n)).trans MeasurableEquiv.prodComm

@[simp] theorem blockSplit_apply {E : Type*} [MeasurableSpace E] (n : ℕ) (x : Fin (n+1) → E) :
    blockSplit E n x = (fun i => x i.castSucc, x (Fin.last n)) := by
  simp [blockSplit, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm]
  funext i
  rfl

/-- The finite product reference measure splits as prefix reference and last reference. -/
theorem blockSplit_map_pi {E : Type*} [MeasurableSpace E] (Q : Measure E)
    [IsProbabilityMeasure Q] (n : ℕ) :
    (Measure.pi (fun _ : Fin (n+1) => Q)).map (blockSplit E n) =
      (Measure.pi (fun _ : Fin n => Q)).prod Q := by
  unfold blockSplit
  rw [MeasurableEquiv.coe_trans, ← Measure.map_map MeasurableEquiv.prodComm.measurable
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) (Fin.last n)).measurable]
  rw [(measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Q) (Fin.last n)).map_eq]
  exact Measure.prod_swap

/-- Additive reference cost for a finite block. -/
def blockReferenceCost {E : Type*} (c : E → ℝ) {n : ℕ} (x : Fin n → E) : ℝ :=
  ∑ i, c (x i)

/-- One last-coordinate step of the block chain rule. -/
theorem conditional_block_last_step {Γ E : Type*} [MeasurableSpace Γ] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (n : ℕ)
    (P : Measure (Γ × (Fin (n+1) → E))) [IsProbabilityMeasure P]
    (Q : Measure E) [IsProbabilityMeasure Q] (c : E → ℝ) (hc : Measurable c)
    (hi : ∀ i : Fin (n+1), Integrable (fun z : Γ × (Fin (n+1) → E) => c (z.2 i)) P)
    (hfinite : conditionalReferenceKL P (Measure.pi (fun _ : Fin (n+1) => Q)) ≠ ⊤) :
    conditionalReferenceEntropy P (Measure.pi (fun _ : Fin (n+1) => Q)) (blockReferenceCost c) =
      conditionalReferenceEntropy (P.map (fun z => (z.1, fun i : Fin n => z.2 i.castSucc)))
        (Measure.pi (fun _ : Fin n => Q)) (blockReferenceCost c) +
      conditionalReferenceEntropy (P.map (fun z => ((z.1,fun i : Fin n => z.2 i.castSucc), z.2 (Fin.last n)))) Q c := by
  let e := blockSplit E n
  let T : Γ × (Fin (n+1) → E) → Γ × ((Fin n → E) × E) := Prod.map id e
  let R := P.map T
  have ht : Measurable T := measurable_id.prodMap e.measurable
  haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hprefix : Measurable (blockReferenceCost c : (Fin n → E) → ℝ) := by
    unfold blockReferenceCost
    exact Finset.measurable_sum _ (fun i _ => hc.comp (measurable_pi_apply i))
  have hfull : Measurable (blockReferenceCost c : (Fin (n+1) → E) → ℝ) := by
    unfold blockReferenceCost
    exact Finset.measurable_sum _ (fun i _ => hc.comp (measurable_pi_apply i))
  have hcost : (blockReferenceCost c : (Fin (n+1) → E) → ℝ) ∘ e.symm =
      fun z => blockReferenceCost c z.1 + c z.2 := by
    funext z
    have he : e (e.symm z) = z := e.apply_symm_apply z
    rw [show e (e.symm z) = (fun i => e.symm z i.castSucc, e.symm z (Fin.last n)) from blockSplit_apply _ _] at he
    have hlast : e.symm z (Fin.last n) = z.2 := congrArg Prod.snd he
    have hfirst (i : Fin n) : e.symm z i.castSucc = z.1 i := by
      have hh := congrArg (fun p : (Fin n → E) × E => p.1 i) he
      exact hh
    simp [blockReferenceCost, Fin.sum_univ_castSucc, hlast, hfirst]
  have he := conditionalReferenceEntropy_output_equiv P (Measure.pi (fun _ : Fin (n+1) => Q))
    (blockReferenceCost c) hfull e
  rw [hcost, blockSplit_map_pi] at he
  have hk := conditionalReferenceKL_output_equiv P (Measure.pi (fun _ : Fin (n+1) => Q)) e
  rw [blockSplit_map_pi] at hk
  have hf : conditionalReferenceKL R ((Measure.pi (fun _ : Fin n => Q)).prod Q) ≠ ⊤ := by
    change conditionalReferenceKL (P.map T) _ ≠ ⊤
    rw [hk]
    exact hfinite
  have hix : Integrable (fun z : Γ × ((Fin n → E) × E) => blockReferenceCost c z.2.1) R := by
    apply (integrable_map_measure (hprefix.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable ht.aemeasurable).2
    simpa [T,e,blockSplit_apply,blockReferenceCost,Function.comp_def] using
      (integrable_finsetSum _ (fun i _ => hi i.castSucc))
  have hiy : Integrable (fun z : Γ × ((Fin n → E) × E) => c z.2.2) R := by
    apply (integrable_map_measure (hc.comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable ht.aemeasurable).2
    simpa [T,e,blockSplit_apply,Function.comp_def] using hi (Fin.last n)
  have hh := conditionalReferenceEntropy_pair_chain R (Measure.pi (fun _ : Fin n => Q)) Q
    (blockReferenceCost c) c hprefix hc hix hiy hf
  have hmap1 : R.map (fun z => (z.1,z.2.1)) =
      P.map (fun z => (z.1,fun i : Fin n => z.2 i.castSucc)) := by
    rw [show R = P.map T from rfl, Measure.map_map (by fun_prop) ht]
    congr 1
    funext z
    simp [T,e,blockSplit_apply,Function.comp_def]
  have hmap2 : R.map (MeasurableEquiv.prodAssoc.symm : Γ × ((Fin n → E) × E) ≃ᵐ (Γ × (Fin n → E)) × E) =
      P.map (fun z => ((z.1,fun i : Fin n => z.2 i.castSucc),z.2 (Fin.last n))) := by
    rw [show R = P.map T from rfl, Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable ht]
    congr 1
    funext z
    change ((z.1, (blockSplit E n z.2).1), (blockSplit E n z.2).2) = _
    rw [blockSplit_apply]
  rw [← he]
  exact hh.trans (by rw [hmap1,hmap2])

/-- An empty block has zero conditional reference entropy. -/
theorem conditional_block_empty {Γ E : Type*} [MeasurableSpace Γ] [MeasurableSpace E]
    (P : Measure (Γ × (Fin 0 → E))) [IsProbabilityMeasure P]
    (Q : Measure E) [IsProbabilityMeasure Q] (c : E → ℝ) :
    conditionalReferenceEntropy P (Measure.pi (fun _ : Fin 0 => Q)) (blockReferenceCost c) = 0 := by
  let z : Fin 0 → E := Fin.elim0
  have hprod : P.fst.prod (Measure.pi (fun _ : Fin 0 => Q)) = P := by
    rw [Measure.pi_of_empty _ z, Measure.prod_dirac, Measure.fst,
      Measure.map_map (by fun_prop) measurable_fst]
    have he : (fun a : Γ × (Fin 0 → E) => (a.1,z)) = id := by
      funext a
      cases a with
      | mk x y => congr 1; exact Subsingleton.elim _ _
    change P.map (fun a => (a.1,z)) = P
    rw [he, Measure.map_id]
  unfold conditionalReferenceEntropy conditionalReferenceKL
  rw [hprod, klDiv_self]
  simp [blockReferenceCost]

/-- Finite conditional KL for a block descends to its prefix. -/
theorem conditional_block_prefix_kl_finite {Γ E : Type*} [MeasurableSpace Γ] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (n : ℕ)
    (P : Measure (Γ × (Fin (n+1) → E))) [IsProbabilityMeasure P]
    (Q : Measure E) [IsProbabilityMeasure Q]
    (hfinite : conditionalReferenceKL P (Measure.pi (fun _ : Fin (n+1) => Q)) ≠ ⊤) :
    conditionalReferenceKL (P.map (fun z => (z.1, fun i : Fin n => z.2 i.castSucc)))
      (Measure.pi (fun _ : Fin n => Q)) ≠ ⊤ := by
  let e := blockSplit E n
  let T : Γ × (Fin (n+1) → E) → Γ × ((Fin n → E) × E) := Prod.map id e
  let R := P.map T
  have ht : Measurable T := measurable_id.prodMap e.measurable
  haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have hk := conditionalReferenceKL_output_equiv P (Measure.pi (fun _ : Fin (n+1) => Q)) e
  rw [blockSplit_map_pi] at hk
  have hf : conditionalReferenceKL R ((Measure.pi (fun _ : Fin n => Q)).prod Q) ≠ ⊤ := by
    change conditionalReferenceKL (P.map T) _ ≠ ⊤
    rw [hk]
    exact hfinite
  have hh := conditionalReferenceKL_pair_chain R (Measure.pi (fun _ : Fin n => Q)) Q
  have hp := (ENNReal.add_ne_top.mp (hh ▸ hf)).1
  have hmap : R.map (fun z => (z.1,z.2.1)) =
      P.map (fun z => (z.1,fun i : Fin n => z.2 i.castSucc)) := by
    rw [show R = P.map T from rfl, Measure.map_map (by fun_prop) ht]
    congr 1
    funext z
    simp [T,e,blockSplit_apply]
  rwa [hmap] at hp

/-- Joint law of the conditioning variable, the actual prefix, and time t. -/
def blockPastJoint {Γ E : Type*} [MeasurableSpace Γ] [MeasurableSpace E] {n : ℕ}
    (P : Measure (Γ × (Fin n → E))) (t : Fin n) : Measure ((Γ × (Fin t.val → E)) × E) :=
  P.map (fun z => ((z.1, fun i => z.2 ⟨i.val,lt_trans i.isLt t.isLt⟩), z.2 t))

/-- The finite-block conditional reference entropy chain rule. -/
theorem conditional_block_chain {Γ E : Type*} [MeasurableSpace Γ] [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] (n : ℕ)
    (P : Measure (Γ × (Fin n → E))) [IsProbabilityMeasure P]
    (Q : Measure E) [IsProbabilityMeasure Q] (c : E → ℝ) (hc : Measurable c)
    (hi : ∀ i : Fin n, Integrable (fun z : Γ × (Fin n → E) => c (z.2 i)) P)
    (hfinite : conditionalReferenceKL P (Measure.pi (fun _ : Fin n => Q)) ≠ ⊤) :
    conditionalReferenceEntropy P (Measure.pi (fun _ : Fin n => Q)) (blockReferenceCost c) =
      ∑ t : Fin n, conditionalReferenceEntropy (blockPastJoint P t) Q c := by
  induction n with
  | zero => simpa using conditional_block_empty P Q c
  | succ n ih =>
    let pre : Γ × (Fin (n+1) → E) → Γ × (Fin n → E) :=
      fun z => (z.1, fun i => z.2 i.castSucc)
    let R := P.map pre
    have hpre : Measurable pre := by fun_prop
    haveI : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hpre.aemeasurable).mpr inferInstance
    have hcost (i : Fin n) : Integrable (fun z : Γ × (Fin n → E) => c (z.2 i)) R := by
      apply (integrable_map_measure (hc.comp ((measurable_pi_apply i).comp measurable_snd)).aestronglyMeasurable hpre.aemeasurable).2
      exact hi i.castSucc
    have hkl : conditionalReferenceKL R (Measure.pi (fun _ : Fin n => Q)) ≠ ⊤ :=
      conditional_block_prefix_kl_finite n P Q hfinite
    have hind := ih R hcost hkl
    rw [conditional_block_last_step n P Q c hc hi hfinite, ← show R = P.map pre from rfl, hind,
      Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      congr 1
      unfold blockPastJoint
      rw [show R = P.map pre from rfl, Measure.map_map (by fun_prop) hpre]
      congr 1

open Lean in
run_cmd do
  for decl in #[``conditionalReferenceKL_output_equiv, ``conditionalReferenceEntropy_output_equiv, ``blockSplit_apply, ``blockSplit_map_pi, ``conditional_block_last_step, ``conditional_block_empty, ``conditional_block_prefix_kl_finite, ``conditional_block_chain] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
