import InfoTheory.PaperProofs.MimoIcConstantDofSupport.LayerComplementVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.RealFrameVolume
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ReceiveFullFrame
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal ProbabilityTheory BigOperators
set_option maxHeartbeats 800000

def receiveProjectionSplit {K M N L : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (x : Fin N × Bool → ℝ) :
    (∀ t : Fin L, Fin (flagOutputWidth p q t.val*2) → ℝ) ×
      (Fin ((N-Fintype.card (layerFrameIndex (flagOutputWidth p q) L))*2) → ℝ) :=
  layerComplementSplit (flagOutputWidth p q) L _ (fun a =>
    realFrameCoordinates (fun i => receiveFullFrame Φ j B (e.symm i)) x
      (finProdFinEquiv (e ((Equiv.sumProdDistrib _ _ _).symm a).1, ((Equiv.sumProdDistrib _ _ _).symm a).2)))

/-- The receive frame split maps Cartesian Lebesgue measure to the product
of unequal-layer and complement Lebesgue measures. -/
theorem receiveProjectionSplit_map {K M N L : ℕ} {p q : ℕ → DimensionPair M N}
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (j : Fin K) (B : Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L)) → Fin N → ℂ)
    (e : (layerFrameIndex (flagOutputWidth p q) L ⊕ Fin (N - Fintype.card (layerFrameIndex (flagOutputWidth p q) L))) ≃ Fin N)
    (hF : ∀ a b, ∑ z, star (receiveFullFrame Φ j B a z) * receiveFullFrame Φ j B b z = if a = b then (1 : ℂ) else 0) :
    (volume : Measure (Fin N × Bool → ℝ)).map (receiveProjectionSplit Φ j B e) =
      (Measure.pi (fun t : Fin L => (volume : Measure (Fin (flagOutputWidth p q t.val*2) → ℝ)))).prod
        (volume : Measure (Fin ((N-Fintype.card (layerFrameIndex (flagOutputWidth p q) L))*2) → ℝ)) := by
  let A := layerFrameIndex (flagOutputWidth p q) L
  let c := N - Fintype.card A
  let J := (A × Fin 2) ⊕ (Fin c × Fin 2)
  let E : J ≃ Fin (N*2) := (Equiv.sumProdDistrib A (Fin c) (Fin 2)).symm.trans
    ((Equiv.prodCongr e (Equiv.refl _)).trans finProdFinEquiv)
  let r : (Fin (N*2) → ℝ) → (J → ℝ) := fun x a => x (E a)
  let F : Fin N → Fin N → ℂ := fun i => receiveFullFrame Φ j B (e.symm i)
  have hFo : ∀ i k, ∑ z, star (F i z) * F k z = if i = k then (1 : ℂ) else 0 := by
    intro i k
    simpa only [F, e.symm.injective.eq_iff] using hF (e.symm i) (e.symm k)
  have hR : (volume : Measure (Fin N × Bool → ℝ)).map (realFrameCoordinates F) = volume :=
    (realFrameCoordinates_measurePreserving F hFo).map_eq
  have hr : (volume : Measure (Fin (N*2) → ℝ)).map r = (volume : Measure (J → ℝ)) := by
    rw [volume_pi, volume_pi]
    have h := Measure.pi_map_piCongrLeft E.symm (fun _ : J => (volume : Measure ℝ))
    convert h using 1
    congr 1
    funext x a
    simp [r, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hm : Measurable (realFrameCoordinates F) := (realFrameCoordinates_measurePreserving F hFo).measurable
  have hrm : Measurable r := by unfold r; fun_prop
  have hsm : Measurable (layerComplementSplit (flagOutputWidth p q) L c) := by
    unfold layerComplementSplit layerVolumeReindex; fun_prop
  rw [← layerComplementSplit_map (flagOutputWidth p q) L c, ← hr, ← hR,
    Measure.map_map hsm hrm, Measure.map_map (hsm.comp hrm) hm]
  rfl
open Lean in
run_cmd do
  for decl in #[``receiveProjectionSplit_map] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
