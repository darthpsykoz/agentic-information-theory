import InfoTheory.PaperProofs.MimoIcConstantDofSupport.PhysicalTriangular

/-! Physical cross-layer geometry from a top-first flag of configurations. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory ProbabilityTheory Filter Module
open scoped Classical ENNReal NNReal BigOperators
set_option maxHeartbeats 800000

/-- The two dimensions gained by each edge in a top-first flag. -/
def flagInputWidth {M N : ℕ} (p q : ℕ → DimensionPair M N) (t : ℕ) : ℕ :=
  (q t).1.val - (p t).1.val

def flagOutputWidth {M N : ℕ} (p q : ℕ → DimensionPair M N) (t : ℕ) : ℕ :=
  (q t).2.val - (p t).2.val

/-- Consecutive lower/upper configurations for top-first edge layers.
The cross-order condition says every later upper transmit space is contained
in each earlier lower space. -/
structure TopFirstEdgeFlag {K M N L : ℕ} (H : CrossLink K M N)
    (p q : ℕ → DimensionPair M N) where
  lower : Fin L → Configuration H
  upper : Fin L → Configuration H
  included : ∀ t, (lower t).Included (upper t)
  lower_uniform : ∀ t, (lower t).Uniform (p t.val)
  upper_uniform : ∀ t, (upper t).Uniform (q t.val)
  minimizes : ∀ t, (lower t).Minimizes (Configuration.edgeSlope (p t.val) (q t.val))
  upper_interference : ∀ t j, (upper t).W j = Configuration.interference H (upper t).V j
  input_strict : ∀ t : Fin L, (p t.val).1.val < (q t.val).1.val
  output_mono : ∀ t : Fin L, (p t.val).2.val ≤ (q t.val).2.val
  later_included : ∀ t v : Fin L, t < v → (upper v).Included (lower t)

/-- Frame analysis of a vector in the lower subspace is zero. -/
theorem realFrame_eq_zero_of_lower {d N : ℕ} (V W : Submodule ℂ (Fin N → ℂ))
    (Φ : Fin d → Fin N → ℂ) (hΦ : ∀ a, Φ a ∈ Configuration.orthogonalLayer V W)
    {x : Fin N → ℂ} (hx : x ∈ V) : realFrame Φ x = 0 := by
  change projectionRealVector (fun a => ∑ b, star (Φ a b) * x b) = 0
  have h : (fun a => ∑ b, star (Φ a b) * x b) = 0 := by
    funext a
    exact layer_frame_lower_orthogonal V W Φ hΦ a hx
  rw [h]
  ext a
  simp [projectionRealVector]

/-- Later transmit layers create no output in an earlier receive layer. -/
theorem physicalCrossLayerMap_eq_zero_of_flag {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q)
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (flagInputWidth p q t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hmΨ : ∀ i t a, Ψ i t a ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (j : Fin K) (t v : Fin L) (htv : t < v) :
    physicalCrossLayerMap (flagInputWidth p q) (flagOutputWidth p q) H Ψ Φ j t v = 0 := by
  classical
  apply LinearMap.ext
  intro x
  funext a
  simp only [physicalCrossLayerMap, LinearMap.sum_apply, LinearMap.comp_apply,
    layerSynthesizeLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.proj_apply,
    LinearMap.zero_apply, Pi.zero_apply, Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i hi
  have hx : synthesize (Ψ i v) (x i) ∈ (F.lower t).V i := by
    apply (F.later_included t v htv).1 i
    apply Configuration.orthogonalLayer_le
    exact synthesize_mem _ _ (hmΨ i v) _
  have hy : H j i (synthesize (Ψ i v) (x i)) ∈ (F.lower t).W j :=
    (F.lower t).feasible i j i.property (Submodule.mem_map_of_mem hx)
  change (realFrame (Φ j t) (H j i (synthesize (Ψ i v) (x i)))) a = 0
  rw [realFrame_eq_zero_of_lower _ _ _ (hmΦ j t) hy]
  rfl

/-- Each diagonal physical cross-layer map has the AJN edge geometry. -/
theorem physicalCrossLayerMap_diagonal_geometry {K M N L : ℕ} {H : CrossLink K M N}
    {p q : ℕ → DimensionPair M N} (F : TopFirstEdgeFlag (L := L) H p q) (hK : 0 < K)
    (Ψ : ∀ i : Fin K, ∀ t : Fin L, Fin (flagInputWidth p q t.val) → Fin M → ℂ)
    (Φ : ∀ j : Fin K, ∀ t : Fin L, Fin (flagOutputWidth p q t.val) → Fin N → ℂ)
    (hΨ : ∀ i t a b, ∑ z, star (Ψ i t a z) * Ψ i t b z = if a = b then (1 : ℂ) else 0)
    (hΦ : ∀ j t a b, ∑ z, star (Φ j t a z) * Φ j t b z = if a = b then (1 : ℂ) else 0)
    (hmΨ : ∀ i t a, Ψ i t a ∈ (F.lower t).orthogonalTransmit (F.upper t) i)
    (hmΦ : ∀ j t a, Φ j t a ∈ (F.lower t).orthogonalReceive (F.upper t) j)
    (t : Fin L) :
    AjnLayerGeometry (fun j => physicalCrossLayerMap (flagInputWidth p q) (flagOutputWidth p q) H Ψ Φ j t t)
      (fun _ => Configuration.edgeSlope (p t.val) (q t.val)) (fun _ => 1) := by
  classical
  have hs := Configuration.orthogonal_edge_product_subspaces (F.included t) (F.lower_uniform t)
    (F.upper_uniform t) (F.minimizes t) (F.upper_interference t)
  let e := fun i => frameCoordinateEquiv ((F.lower t).orthogonalTransmit (F.upper t) i)
    (Ψ i t) (hΨ i t) (hmΨ i t) (hs.1 i)
  let f := fun j => frameCoordinateEquiv ((F.lower t).orthogonalReceive (F.upper t) j)
    (Φ j t) (hΦ j t) (hmΦ j t) (hs.2.1 j)
  let B := fun j i => ((F.lower t).orthogonalCrossMap (F.upper t) j i).restrictScalars ℝ
  have hg := orthogonal_edge_frame_geometry (F.included t) (F.lower_uniform t) (F.upper_uniform t)
    (F.minimizes t) (F.upper_interference t) hK (F.input_strict t) (F.output_mono t)
    (fun i => Ψ i t) (fun j => Φ j t) (fun i => hΨ i t) (fun j => hΦ j t)
    (fun i => hmΨ i t) (fun j => hmΦ j t)
  change AjnLayerGeometry (coordinateCrossSum e f B) _ _ at hg
  have heq : (fun j => physicalCrossLayerMap (flagInputWidth p q) (flagOutputWidth p q) H Ψ Φ j t t) =
      coordinateCrossSum e f B := by
    funext j
    apply LinearMap.ext
    intro x
    funext a
    have hp := frame_coordinate_cross_physical (F.included t) (fun i => Ψ i t) (fun j => Φ j t)
      (fun i => hΨ i t) (fun j => hΦ j t) (fun i => hmΨ i t) (fun j => hmΦ j t)
      hs.1 hs.2.1 j x
    have hp' := congrFun hp a
    simpa [physicalCrossLayerMap, layerSynthesizeLinear, e, f, B] using hp'.symm
  rw [heq]
  exact hg

open Lean in
run_cmd do
  for decl in #[``realFrame_eq_zero_of_lower, ``physicalCrossLayerMap_eq_zero_of_flag,
      ``physicalCrossLayerMap_diagonal_geometry] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
