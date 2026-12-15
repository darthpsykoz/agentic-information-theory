import InfoTheory.PaperProofs.MimoIcConstantDofSupport.TriangularCanonical
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalFlagGeometry
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalTriangularShift
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalCrossMarginal

/-! Assembly of the layered entropy bound for physical flag coordinates. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory InformationTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators ProbabilityTheory
set_option maxHeartbeats 1200000

/-- Every earlier coordinate of the latent noisy prefix has a finite second
moment if the corresponding clean coordinate does. -/
theorem layerLatentPast_prefix_sq {L m : ℕ} (r : ℕ → ℕ)
    (μ : Measure (LayerBlocks r m L)) [IsProbabilityMeasure μ] (v : ℝ≥0) (t : Fin L)
    (p : Fin t.val) (q : Fin m) (a : Fin (r p.val))
    (hmom : ∀ i u b, Integrable (fun x : LayerBlocks r m L => (x i u b)^2) μ) :
    Integrable (fun x => (x p q a)^2) (layerLatentPast r μ v t).fst := by
  let j : Fin L := ⟨p.val,lt_trans p.isLt t.isLt⟩
  let J : {i : Fin L // i ≠ t} := ⟨j,by intro h; have hh := congrArg Fin.val h; have hp := p.isLt; change p.val = t.val at hh; omega⟩
  let G : ∀ i : {i : Fin L // i ≠ t}, Measure (Fin m → Fin (r i.val.val) → ℝ) :=
    fun i => Measure.pi (fun _ : Fin m => vectorGaussian (0 : Fin (r i.val.val) → ℝ) v)
  have hgauss : Integrable (fun z : (∀ i, Fin m → Fin (r i.val.val) → ℝ) => (z J q a)^2) (Measure.pi G) := by
    have h := varianceGaussian_coordinate_sq_integrable (n := r p.val) v a
    have ht := (measurePreserving_eval (fun _ : Fin m => vectorGaussian (0 : Fin (r p.val) → ℝ) v) q).integrable_comp_of_integrable h
    exact (measurePreserving_eval G J).integrable_comp_of_integrable ht
  have hp : Integrable (fun z : LayerBlocks r m L × (∀ i : {i : Fin L // i ≠ t}, Fin m → Fin (r i.val.val) → ℝ) =>
      (z.1 j q a + z.2 J q a)^2) (μ.prod (Measure.pi G)) := by
    have ha := ((hmom j q a).comp_fst (Measure.pi G)).const_mul 2
    have hb := (hgauss.comp_snd μ).const_mul 2
    apply (ha.add hb).mono' (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (z.1 j q a - z.2 J q a)]
  have hf : Measurable (fun x : layerPrefix (m := m) r t => (x p q a)^2) := by fun_prop
  unfold Measure.fst layerLatentPast
  rw [Measure.map_map measurable_fst (by fun_prop)]
  apply (integrable_map_measure (g := fun x : layerPrefix (m := m) r t => (x p q a)^2)
    hf.aestronglyMeasurable (by fun_prop)).2
  exact hp

instance layerPhysicalNoisyLaw_probability {u : ℕ → ℕ} {L K M n : ℕ} (j : Fin K)
    (Ψ : layerFrameIndex u L → Fin M → ℂ) (ε : ℝ)
    (ν : Measure (Fin n → Fin M → ℂ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (layerPhysicalNoisyLaw j Ψ ε ν) := by
  unfold layerPhysicalNoisyLaw
  apply (Measure.isProbabilityMeasure_map_iff ?_).mpr inferInstance
  apply Measurable.aemeasurable
  unfold layerFrameCoordinate
  fun_prop

/-- Flag geometry and physical input moments imply the canonical layered
inequality, with a constant fixed before block length, smoothing, or inputs. -/
theorem layered_flag_triangular_entropy {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q) (hK : 0 < K)
    (Ψ : ∀ i : Fin K, layerFrameIndex (flagInputWidth p q) L → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hΨ : ∀ i a b, ∑ z, star (Ψ i a z) * Ψ i b z = if a = b then (1 : ℂ) else 0)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i t a, Ψ i ⟨t,a⟩ ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (hAJN : Ajn2022FiniteRealLayer) :
    ∃ C : ℝ, ∀ (n : ℕ) (ε : ℝ) (hε : 0 < ε)
      (ν : Fin K → Measure (Fin n → Fin M → ℂ)) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i t b, Integrable (fun x => ‖x t b‖^2) (ν i)) →
      (∑ t : Fin L, ∑ i, Configuration.edgeSlope (p t.val) (q t.val) *
        triangularInputLayerEntropy (fun a => flagInputWidth p q a * 2)
          (layerPhysicalNoisyLaw i (Ψ i) ε (ν i)) t) ≤
      (n : ℝ) * C + ∑ j : Fin K, triangularOutputEntropy (fun a => flagOutputWidth p q a * 2)
        (triangularOutputLaw (fun a => flagInputWidth p q a * 2) (fun a => flagOutputWidth p q a * 2)
          (fun i => layerPhysicalNoisyLaw i (Ψ i) ε (ν i))
          (fun t => physicalCrossLayerMap (flagInputWidth p q) (flagOutputWidth p q) H
            (fun i t a => Ψ i ⟨t,a⟩) Φ j t t)
          (fun t => physicalHigherLayerShift (flagInputWidth p q) (flagOutputWidth p q) H
            (fun i t a => Ψ i ⟨t,a⟩) Φ j t)) := by
  let u := flagInputWidth p q
  let w := flagOutputWidth p q
  let ψ := fun i t a => Ψ i ⟨t,a⟩
  let A := fun j t => physicalCrossLayerMap u w H ψ Φ j t t
  let d := fun (t : Fin L) (_ : Fin K) => Configuration.edgeSlope (p t.val) (q t.val)
  have hψ : ∀ i t a b, ∑ z, star (ψ i t a z) * ψ i t b z = if a = b then (1 : ℂ) else 0 := by
    intro i t a b
    simpa [ψ] using hΨ i ⟨t,a⟩ ⟨t,b⟩
  have hg (t : Fin L) : AjnLayerGeometry (fun j => A j t) (d t) (fun _ => 1) :=
    physicalCrossLayerMap_diagonal_geometry F hK ψ Φ hψ hΦ hmΨ hmΦ t
  refine ⟨∑ t : Fin L, ajnLayerConstant (fun j => A j t) (d t) (fun _ => 1) (hg t) hAJN, ?_⟩
  intro n ε hε ν _ hν
  let v : ℝ≥0 := ⟨ε/2, by positivity⟩
  have hv : v ≠ 0 := ne_of_gt (show 0 < v from by change 0 < ε/2; positivity)
  let R := fun i => (ν i).map (layerCleanCoordinates (Ψ i))
  have hclean (i : Fin K) : Measurable (layerCleanCoordinates (n := n) (Ψ i)) := by
    unfold layerCleanCoordinates layerFrameCoordinate
    fun_prop
  haveI : ∀ i, IsProbabilityMeasure (R i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hclean i).aemeasurable).mpr inferInstance
  have hR (i : Fin K) (t : Fin L) (u' : Fin n) (a : Fin (u t.val*2)) :
      Integrable (fun x : LayerBlocks (fun a => u a*2) n L => (x t u' a)^2) (R i) := by
    have hf : Measurable (fun x : LayerBlocks (fun a => u a*2) n L => (x t u' a)^2) := by fun_prop
    apply (integrable_map_measure hf.aestronglyMeasurable (hclean i).aemeasurable).2
    exact layerCleanCoordinates_sq_integrable (Ψ i) (ν i) (hν i) t u' a
  let b := fun j t => physicalHigherLayerShift (m := n) u w H ψ Φ j t
  have hb : ∀ j t, Measurable (b j t) := fun j t => physicalHigherLayerShift_measurable u w H ψ Φ j t
  have hshift (t : Fin L) (j : Fin K) (u' : Fin n) (a : Fin (w t.val*2)) :
      Integrable (fun γ => (b j t γ u' a)^2)
        (Measure.pi (fun i => (layerLatentPast (fun a => u a*2) (R i) v t).fst)) := by
    apply physicalHigherLayerShift_sq_integrable u w H ψ Φ j t
      (fun i => (layerLatentPast (fun a => u a*2) (R i) v t).fst) ?_ u' a
    exact fun i p q a => layerLatentPast_prefix_sq (fun a => u a*2) (R i) v t p q a (hR i)
  have hh := triangular_layers_canonical_ajn (fun a => u a*2) (fun a => w a*2) R v hv A b hb d
    (fun _ => 1) hg hAJN hR hshift
  have hphys (i : Fin K) : layerPhysicalNoisyLaw i (Ψ i) ε (ν i) = smoothedLayerLaw (fun a => u a*2) (R i) v :=
    layerPhysicalNoisyLaw_eq_smoothed i (Ψ i) (hΨ i) ε hε.le (ν i)
  simp only [one_mul] at hh
  simpa only [u,w,ψ,A,b,d,hphys] using hh

/-- Lemma 4 for actual Gaussian-smoothed complex inputs and projected
physical cross-link laws, with a uniform constant. -/
theorem layered_physical_entropy {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q) (hK : 0 < K)
    (Ψ : ∀ i : Fin K, layerFrameIndex (flagInputWidth p q) L → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hΨ : ∀ i a b, ∑ z, star (Ψ i a z) * Ψ i b z = if a = b then (1 : ℂ) else 0)
    (hspan : ∀ i, Submodule.span ℂ (Set.range (Ψ i)) = ⊤)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i t a, Ψ i ⟨t,a⟩ ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (hAJN : Ajn2022FiniteRealLayer) :
    ∃ C : ℝ, ∀ (n : ℕ) (ε : ℝ) (hε : 0 < ε)
      (ν : Fin K → Measure (Fin n → Fin M → ℂ)) [∀ i, IsProbabilityMeasure (ν i)],
      (∀ i t b, Integrable (fun x => ‖x t b‖^2) (ν i)) →
      (∑ t : Fin L, ∑ i, Configuration.edgeSlope (p t.val) (q t.val) *
        triangularInputLayerEntropy (fun a => flagInputWidth p q a * 2)
          (layerPhysicalNoisyLaw i (Ψ i) ε (ν i)) t) ≤
      (n : ℝ) * C + ∑ j : Fin K, triangularOutputEntropy (fun a => flagOutputWidth p q a * 2)
        (physicalCrossOutputLaw (flagInputWidth p q) (flagOutputWidth p q) H Φ j ε ν).snd := by
  obtain ⟨C,hC⟩ := layered_flag_triangular_entropy F hK Ψ Φ hΨ hΦ hmΨ hmΦ hAJN
  refine ⟨C, ?_⟩
  intro n ε hε ν _ hν
  have hh := hC n ε hε ν hν
  let u := flagInputWidth p q
  let w := flagOutputWidth p q
  let ψ := fun i t a => Ψ i ⟨t,a⟩
  have horth : ∀ (i : Fin K) (a b : layerFrameIndex u L),
      ∑ z, star (ψ i a.1 a.2 z) * ψ i b.1 b.2 z = if a = b then (1 : ℂ) else 0 := by
    intro i a b
    simpa [ψ] using hΨ i a b
  have hs : ∀ i, Submodule.span ℂ (Set.range (fun a : layerFrameIndex u L => ψ i a.1 a.2)) = ⊤ := by
    simpa [ψ] using hspan
  have hout (j : Fin K) : (physicalCrossOutputLaw u w H Φ j ε ν).snd =
      triangularOutputLaw (fun a => u a*2) (fun a => w a*2)
        (fun i => layerPhysicalNoisyLaw i (Ψ i) ε (ν i))
        (fun t => physicalCrossLayerMap u w H ψ Φ j t t)
        (fun t => physicalHigherLayerShift u w H ψ Φ j t) := by
    have hz : ∀ t v : Fin L, t.val < v.val → physicalCrossLayerMap u w H ψ Φ j t v = 0 :=
      fun t v h => physicalCrossLayerMap_eq_zero_of_flag F ψ Φ hmΨ hmΦ j t v h
    have hlaw := physicalCrossOutputLaw_snd_eq_triangular u w H ψ Φ horth hs j hz ε hε.le ν
    have hphys (i : Fin K) : layerPhysicalNoisyLaw i (Ψ i) ε (ν i) =
        smoothedLayerLaw (fun a => u a*2) ((ν i).map (layerCleanCoordinates (Ψ i))) ⟨ε/2, by positivity⟩ :=
      layerPhysicalNoisyLaw_eq_smoothed i (Ψ i) (hΨ i) ε hε.le (ν i)
    have hframe (i : Fin K) : (fun a : layerFrameIndex u L => ψ i a.1 a.2) = Ψ i := by
      funext a
      cases a
      rfl
    simp_rw [hframe] at hlaw
    have hmeas : (fun i => smoothedLayerLaw (fun a => u a*2)
        ((ν i).map (layerCleanCoordinates (Ψ i))) ⟨ε/2, by positivity⟩) =
        (fun i => layerPhysicalNoisyLaw i (Ψ i) ε (ν i)) := funext (fun i => (hphys i).symm)
    rw [hmeas] at hlaw
    exact hlaw
  change (∑ t : Fin L, ∑ i, Configuration.edgeSlope (p t.val) (q t.val) *
        triangularInputLayerEntropy (fun a => u a*2) (layerPhysicalNoisyLaw i (Ψ i) ε (ν i)) t) ≤
      (n : ℝ) * C + ∑ j : Fin K, triangularOutputEntropy (fun a => w a*2)
        (physicalCrossOutputLaw u w H Φ j ε ν).snd
  simp_rw [hout]
  exact hh

open Lean in
run_cmd do
  for decl in #[``layerLatentPast_prefix_sq, ``layered_flag_triangular_entropy, ``layered_physical_entropy] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
