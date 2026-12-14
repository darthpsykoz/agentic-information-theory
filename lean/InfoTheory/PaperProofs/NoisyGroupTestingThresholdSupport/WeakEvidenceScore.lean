import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.DeletionIndependence
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.WeakEvidenceMean

/-! The all-strong event conditioned on the completed support and background. -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private theorem signedWalkSurvival_le_terminal {Item Test : Type*} [Fintype Item] [DecidableEq Item]
    [Fintype Test] [DecidableEq Test] (H S : Finset Item) (pool : Test → Finset Item)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) (i : ↥(S \ H)) :
    let P := Measure.infinitePi (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)
    signedWalkSurvival p hp t (uniqueDefectiveTests pool S i).card ≤
      P.real {y | deletionLogLikelihood p H pool S i (S ∩ H, y) ≤ t} := by
  intro P
  let U := uniqueDefectiveTests pool S i
  let d := U.card
  let b := bernoulliMeasure true false ⟨1-p, by linarith [hp.2], by linarith [hp.1]⟩
  let fU (x : U → Bool) := ∑ j, if x j then logLikelihoodStep p else -logLikelihoodStep p
  let fD (x : Fin d → Bool) := ∑ j, if x j then logLikelihoodStep p else -logLikelihoodStep p
  let e := U.equivFin
  let reindex (x : U → Bool) (j : Fin d) := x (e.symm j)
  let score (x : Test → Bool) := deletionLogLikelihood p H pool S i (S ∩ H, x)
  have hE : (Measure.infinitePi (fun _ : U => b)).map reindex =
      Measure.infinitePi (fun _ : Fin d => b) := by
    have hm := Measure.infinitePi_map_piCongrLeft (μ := fun _ : Fin d => b) e
    have he : (⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin d => Bool) e)) = reindex := by
      funext x j
      simpa [reindex] using MeasurableEquiv.piCongrLeft_apply_apply e (β := fun _ => Bool) x (e.symm j)
    rw [he] at hm
    exact hm
  have hF : fD ∘ reindex = fU := by
    funext x
    exact Equiv.sum_comp e.symm (fun j => if x j then logLikelihoodStep p else -logLikelihoodStep p)
  have hm := (deletionLogLikelihood_independent H S pool hp.1 (by linarith [hp.2])).2 i
  change P.map score = (Measure.infinitePi (fun _ : U => b)).map fU at hm
  rw [← hF, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _) , hE,
    Measure.infinitePi_eq_pi] at hm
  have hP : P.real {y | score y ≤ t} = (Measure.pi (fun _ : Fin d => b)).real {z | fD z ≤ t} := by
    have hs := congrArg (fun μ : Measure ℝ => μ.real (Iic t)) hm
    rw [map_measureReal_apply (measurable_of_countable _) measurableSet_Iic,
      map_measureReal_apply (measurable_of_countable _) measurableSet_Iic] at hs
    exact hs
  change _ ≤ P.real {y | score y ≤ t}
  rw [hP]
  unfold signedWalkSurvival deletionWalkSurvival
  rw [deletionTiltLaw_all_active, map_measureReal_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro z hz
  have hz' := hz d le_rfl
  change _ ≤ t
  have hstep (j : Fin d) : deletionWalkStep p (if z j then (1 : Fin 3) else 2) =
      (if z j then logLikelihoodStep p else -logLikelihoodStep p) := by
    cases h : z j <;> norm_num [h, deletionWalkStep]
  simpa [walkPrefix, fD, hstep, Finset.filter_true_of_mem, (fun j : Fin d => j.isLt)] using hz'

/-- The weak-evidence weight bounds the actual low-score probability of each
newly sampled item. The unique tests for the final support are a subset of the
cavity tests for the background. -/
theorem weakEvidenceWeight_le_lowScore {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (pool : Test → Finset (Fin n)) (H S A : Finset (Fin n)) (hAS : A ⊆ S)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) (D : ℕ)
    (i : ↥(S \ H)) (hiA : (i : Fin n) ∉ A) (hD : (incidentRows pool i).card ≤ D) :
    let P := Measure.infinitePi (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)
    let X := weakEvidenceWeight pool (convexMinorant D (signedWalkSurvival p hp t))
    X i (fun v => decide (v ∈ A)) ≤
      P.real {y | deletionLogLikelihood p H pool S i (S ∩ H, y) ≤ t} := by
  intro P X
  let V := (incidentRows pool i).filter (fun j => ∀ v ∈ (pool j).erase i, v ∉ A)
  let w := signedWalkSurvival p hp t
  have hX : X i (fun v => decide (v ∈ A)) = convexMinorant D w V.card := by
    unfold X weakEvidenceWeight
    simp only [hiA, decide_false, Bool.false_eq_true, ite_false, rowAvoidance, decide_eq_false_iff_not]
    rw [← Finset.sum_filter]
    simp [V, w]
  have hU : uniqueDefectiveTests pool S i ⊆ V := by
    intro j hj
    have hJ := (Finset.mem_filter.mp hj).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hI : (i : Fin n) ∈ pool j ∩ S := by rw [hJ]; simp
      exact (Finset.mem_inter.mp hI).1
    · intro v hv hvA
      have hV : v ∈ pool j ∩ S := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hv).2, hAS hvA⟩
      rw [hJ, Finset.mem_singleton] at hV
      exact (Finset.mem_erase.mp hv).1 hV
  have hV : V.card ≤ D := (Finset.card_le_card (Finset.filter_subset _ _)).trans hD
  obtain ⟨_, _, hf⟩ := convexMinorant_properties D w
    (fun u _ => (signedWalkSurvival_unit p hp t u).1)
    ((signedWalkSurvival_antitone p hp t).antitoneOn (Iic D))
  rw [hX]
  exact ((hf _ hV).2.trans ((signedWalkSurvival_antitone p hp t)
    (Finset.card_le_card hU))).trans (signedWalkSurvival_le_terminal H S pool hp t i)

/-- Step 5 of Lemma 5 for the actual receiver law at fixed (S,A).
Independence of deletion scores gives the exponential sampled-weight bound. -/
theorem allStrong_probability_le_exp {n : ℕ} {Test : Type*} [Fintype Test] [DecidableEq Test]
    (pool : Test → Finset (Fin n)) (H S A J : Finset (Fin n)) (hAS : A ⊆ S)
    (hJ : J ⊆ Hᶜ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1/2)) (t : ℝ) (D : ℕ)
    (hD : ∀ i ∈ J, (incidentRows pool i).card ≤ D) :
    let P := Measure.infinitePi (conditionalTestLaw p hp.1.le (by linarith [hp.2]) pool S)
    let X := weakEvidenceWeight pool (convexMinorant D (signedWalkSurvival p hp t))
    P.real {y | ∀ i ∈ S \ H, t < deletionLogLikelihood p H pool S i (S ∩ H, y)} ≤
      Real.exp (-(∑ i ∈ J ∩ (S \ A), X i (fun v => decide (v ∈ A)))) := by
  classical
  intro P X
  let I := ↥(S \ H)
  let score (i : I) (y : Test → Bool) := deletionLogLikelihood p H pool S i (S ∩ H, y)
  let B := J ∩ (S \ A)
  have hB : B ⊆ S \ H := by
    intro i hi
    obtain ⟨hiJ, hiSA⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hiSA).1, Finset.mem_compl.mp (hJ hiJ)⟩
  let f (i : B) : I := ⟨i, hB i.property⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun j : I => j.val) h)
  have hind := ((deletionLogLikelihood_independent H S pool hp.1 (by linarith [hp.2])).1).precomp hf
  have hprod := hind.measure_inter_preimage_eq_mul (Finset.univ : Finset B)
    (sets := fun _ => Ioi t) (fun _ _ => measurableSet_Ioi)
  have hg : {y | ∀ i ∈ S \ H, t < deletionLogLikelihood p H pool S i (S ∩ H,y)} ⊆
      ⋂ i ∈ (Finset.univ : Finset B), (score (f i)) ⁻¹' Ioi t := by
    intro y hy
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ioi]
    exact fun i _ => hy i (hB i.property)
  refine (measureReal_mono hg).trans ?_
  have hprod' : P.real (⋂ i ∈ (Finset.univ : Finset B), (score (f i)) ⁻¹' Ioi t) =
      ∏ i : B, P.real ((score (f i)) ⁻¹' Ioi t) := by
    simp only [measureReal_def, ← ENNReal.toReal_prod]
    exact congrArg ENNReal.toReal hprod
  rw [hprod']
  have hl (i : B) : P.real ((score (f i)) ⁻¹' Ioi t) ≤
      Real.exp (-(X i (fun v => decide (v ∈ A)))) := by
    obtain ⟨hiJ, hiSA⟩ := Finset.mem_inter.mp i.property
    have hweak := weakEvidenceWeight_le_lowScore pool H S A hAS hp t D (f i)
      (Finset.mem_sdiff.mp hiSA).2 (hD i hiJ)
    have hs : ((score (f i)) ⁻¹' Ioi t) = {y | score (f i) y ≤ t}ᶜ := by
      ext y
      simp
    rw [hs, probReal_compl_eq_one_sub (Set.to_countable _).measurableSet]
    refine (sub_le_sub_left hweak 1).trans ?_
    change 1-X i (fun v => decide (v ∈ A)) ≤ _
    linarith [Real.add_one_le_exp (-(X i (fun v => decide (v ∈ A))))]
  calc
    _ ≤ ∏ i : B, Real.exp (-(X i (fun v => decide (v ∈ A)))) :=
      Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg) (fun i _ => hl i)
    _ = _ := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
      congr 2
      exact Finset.sum_coe_sort B (fun i => X i (fun v => decide (v ∈ A)))

open Lean in
run_cmd do
  for decl in #[``signedWalkSurvival_le_terminal, ``weakEvidenceWeight_le_lowScore,
      ``allStrong_probability_le_exp] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
