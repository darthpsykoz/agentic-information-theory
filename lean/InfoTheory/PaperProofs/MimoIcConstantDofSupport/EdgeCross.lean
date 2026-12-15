import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeFrames
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeDigitSums

/-! Physical projected cross links and their high-coordinate gains. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open MeasureTheory
open scoped Classical
variable {K M N a u m v : ℕ}

/-- Matrix coefficient after transmit synthesis and receive analysis. -/
def edgeCrossCoeff (Hc : CrossArray K M N) (j : Fin K) (i : {i : Fin K // i ≠ j})
    (Φ : Fin m → Fin N → ℂ) (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (k : Fin m) (l : Fin (a+u)) : ℂ :=
  ∑ t, star (Φ k t) * ∑ q, Hc ⟨(j,i.val,t,q),i.property.symm⟩ * Ψ i.val l q

/-- The first v rows and the upper u transmit columns. -/
def edgeHighGain (Hc : CrossArray K M N) (j : Fin K) (hvm : v ≤ m)
    (Φ : Fin m → Fin N → ℂ) (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (k : Fin v) (i : {i : Fin K // i ≠ j}) (l : Fin u) : ℂ :=
  edgeCrossCoeff Hc j i Φ Ψ (Fin.castLE hvm k) (Fin.natAdd a l)

/-- Exact matrix identity for physical interference after synthesis. -/
theorem projectedCross_synthesize_matrix (Hc : CrossArray K M N) (Hd : DirectArray K M N)
    (j : Fin K) (Φ : Fin m → Fin N → ℂ) (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (x : {i : Fin K // i ≠ j} → Fin ((a+u)*2) → ℝ) :
    projectedCross ((splitChannel K M N).symm (Hc,Hd)) j (realFrame Φ)
      (fun i => synthesize (Ψ i.val) (x i)) =
    projectionRealVector (fun k => ∑ i, ∑ l, edgeCrossCoeff Hc j i Φ Ψ k l *
      projectionComplexVector (x i) l) := by
  have hA (i : {i : Fin K // i ≠ j}) (t : Fin N) :
      (∑ q, (splitChannel K M N).symm (Hc,Hd) (j,i.val,t,q) *
        synthesize (Ψ i.val) (x i) q) =
      ∑ l, (∑ q, Hc ⟨(j,i.val,t,q),i.property.symm⟩ * Ψ i.val l q) *
        projectionComplexVector (x i) l := by
    simp only [splitChannel_cross Hc Hd j i.val i.property, synthesize,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  unfold projectedCross
  change projectionRealVector (fun k => ∑ t, star (Φ k t) *
    (∑ i : {i : Fin K // i ≠ j}, ∑ q,
      (splitChannel K M N).symm (Hc,Hd) (j,i.val,t,q) * synthesize (Ψ i.val) (x i) q)) = _
  simp only [hA, Finset.mul_sum, Finset.sum_mul, mul_assoc, edgeCrossCoeff]
  apply congrArg projectionRealVector
  funext k
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

/-- The low transmit block disappears and the upper receive tail is zero. -/
theorem projectedCross_synthesize_high (Hc : CrossArray K M N) (Hd : DirectArray K M N)
    (j : Fin K) (hvm : v ≤ m) (Φ : Fin m → Fin N → ℂ)
    (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (x : {i : Fin K // i ≠ j} → Fin ((a+u)*2) → ℝ)
    (hlo : ∀ i k (l : Fin a), edgeCrossCoeff Hc j i Φ Ψ k (Fin.castAdd u l) = 0)
    (hup : ∀ i (k : Fin m), v ≤ k.val → ∀ l, edgeCrossCoeff Hc j i Φ Ψ k l = 0) :
    projectedCross ((splitChannel K M N).symm (Hc,Hd)) j (realFrame Φ)
      (fun i => synthesize (Ψ i.val) (x i)) =
    projectionRealVector (fun k => if hk : k.val < v then
      ∑ i, ∑ l : Fin u, edgeHighGain Hc j hvm Φ Ψ ⟨k.val,hk⟩ i l *
        projectionComplexVector (x i) (Fin.natAdd a l) else 0) := by
  rw [projectedCross_synthesize_matrix]
  apply congrArg projectionRealVector
  funext k
  by_cases hk : k.val < v
  · simp only [hk, dite_true]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_add]
    simp only [hlo, zero_mul, Finset.sum_const_zero, zero_add, edgeHighGain]
    rfl
  · simp only [hk, dite_false]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro l _
    rw [hup i k (by omega) l, zero_mul]

/-- An index for all real and imaginary high-gain entries of all links. -/
abbrev edgeGainIndex (K v u : ℕ) :=
  Σ j : Fin K, {i : Fin K // i ≠ j} × Fin v × Fin u × Fin 2

def edgeGainEquiv (K v u : ℕ) : edgeGainIndex K v u ≃ Fin (Fintype.card (edgeGainIndex K v u)) :=
  Fintype.equivFin _

/-- A finite enumeration of all real and imaginary high-gain entries. -/
def edgeGainEnumeration (Hc : CrossArray K M N) (hvm : v ≤ m)
    (Φ : Fin K → Fin m → Fin N → ℂ) (Ψ : Fin K → Fin (a+u) → Fin M → ℂ) :
    Fin (Fintype.card (edgeGainIndex K v u)) → ℝ := fun t =>
  let q := (edgeGainEquiv K v u).symm t
  let z := edgeHighGain Hc q.1 hvm (Φ q.1) Ψ q.2.2.1 q.2.1 q.2.2.2.1
  if q.2.2.2.2 = 0 then z.re else z.im

theorem edgeHighGain_mem_enumeration (Hc : CrossArray K M N) (hvm : v ≤ m)
    (Φ : Fin K → Fin m → Fin N → ℂ) (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (j : Fin K) (i : {i : Fin K // i ≠ j}) (k : Fin v) (l : Fin u) :
    (edgeHighGain Hc j hvm (Φ j) Ψ k i l).re ∈ Set.range (edgeGainEnumeration Hc hvm Φ Ψ) ∧
    (edgeHighGain Hc j hvm (Φ j) Ψ k i l).im ∈ Set.range (edgeGainEnumeration Hc hvm Φ Ψ) := by
  constructor
  · refine ⟨edgeGainEquiv K v u ⟨j,i,k,l,0⟩,?_⟩
    unfold edgeGainEnumeration
    rw [Equiv.symm_apply_apply]
    rfl
  · refine ⟨edgeGainEquiv K v u ⟨j,i,k,l,1⟩,?_⟩
    unfold edgeGainEnumeration
    rw [Equiv.symm_apply_apply]
    rfl

private theorem edge_complex_real {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    projectionComplexVector (projectionRealVector x) i = x i := by
  apply Complex.ext
  · change projectionRealVector x (finProdFinEquiv (i,0)) = (x i).re
    simp [projectionRealVector]
  · change projectionRealVector x (finProdFinEquiv (i,1)) = (x i).im
    simp [projectionRealVector]

/-- Real quadrature coordinates assembled into complex scalars. -/
def edgeComplexify (n : ℕ) : (Fin (n*2) → ℝ) →ₗ[ℝ] (Fin n → ℂ) where
  toFun := projectionComplexVector
  map_add' x y := by
    funext i
    apply Complex.ext <;> simp [projectionComplexVector]
  map_smul' c x := by
    funext i
    apply Complex.ext <;> simp [projectionComplexVector, Complex.real_smul, Complex.mul_re, Complex.mul_im]

/-- Flattened, padded high-coordinate interference map. -/
def edgeHighLinear {ι : Type*} [Fintype ι] (B : Fin v → ι → Fin u → ℂ) :
    (Fin ((Fintype.card ι*u)*2) → ℝ) →ₗ[ℝ] (Fin (m*2) → ℝ) :=
  (realFrame (fun k q => star (if hk : k.val < v then
    B ⟨k.val,hk⟩ ((Fintype.equivFin ι).symm ((finProdFinEquiv (m := Fintype.card ι)
      (n := u)).symm q).1) ((finProdFinEquiv (m := Fintype.card ι) (n := u)).symm q).2
    else 0))).comp (edgeComplexify _)

/-- The flattening reads high transmit coordinates in user-major order. -/
def edgePackHigh {ι : Type*} [Fintype ι]
    (x : ι → Fin ((a+u)*2) → ℝ) : Fin ((Fintype.card ι*u)*2) → ℝ :=
  projectionRealVector (fun q =>
    let p := (finProdFinEquiv (m := Fintype.card ι) (n := u)).symm q
    projectionComplexVector (x ((Fintype.equivFin ι).symm p.1)) (Fin.natAdd a p.2))

/-- Applying the linear map to flattened high inputs is the padded matrix sum. -/
theorem edgeHighLinear_pack {ι : Type*} [Fintype ι]
    (B : Fin v → ι → Fin u → ℂ) (x : ι → Fin ((a+u)*2) → ℝ) :
    edgeHighLinear (m := m) B (edgePackHigh x) =
      projectionRealVector (fun k : Fin m => if hk : k.val < v then
        ∑ i, ∑ l : Fin u, B ⟨k.val,hk⟩ i l *
          projectionComplexVector (x i) (Fin.natAdd a l) else 0) := by
  change projectionRealVector (fun k => ∑ q, star (star (if hk : k.val < v then
      B ⟨k.val,hk⟩ ((Fintype.equivFin ι).symm ((finProdFinEquiv (m := Fintype.card ι)
        (n := u)).symm q).1) ((finProdFinEquiv (m := Fintype.card ι) (n := u)).symm q).2
      else 0)) * projectionComplexVector (edgePackHigh x) q) = _
  simp only [star_star, edgePackHigh, edge_complex_real]
  apply congrArg projectionRealVector
  funext k
  by_cases hk : k.val < v
  · simp only [hk, dite_true]
    rw [← (finProdFinEquiv (m := Fintype.card ι) (n := u)).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [← (Fintype.equivFin ι).sum_comp]
    simp
  · simp [hk]

/-- Physical projected interference is the linear image of high coordinates. -/
theorem projectedCross_eq_edgeHighLinear (Hc : CrossArray K M N) (Hd : DirectArray K M N)
    (j : Fin K) (hvm : v ≤ m) (Φ : Fin m → Fin N → ℂ)
    (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (x : {i : Fin K // i ≠ j} → Fin ((a+u)*2) → ℝ)
    (hlo : ∀ i k (l : Fin a), edgeCrossCoeff Hc j i Φ Ψ k (Fin.castAdd u l) = 0)
    (hup : ∀ i (k : Fin m), v ≤ k.val → ∀ l, edgeCrossCoeff Hc j i Φ Ψ k l = 0) :
    projectedCross ((splitChannel K M N).symm (Hc,Hd)) j (realFrame Φ)
      (fun i => synthesize (Ψ i.val) (x i)) =
    edgeHighLinear (edgeHighGain Hc j hvm Φ Ψ) (edgePackHigh x) := by
  rw [edgeHighLinear_pack]
  exact projectedCross_synthesize_high Hc Hd j hvm Φ Ψ x hlo hup

/-- The physical linear-map identity follows directly from the nested
configuration inclusions and adapted frame membership. -/
theorem projectedCross_eq_edgeHighLinear_of_configuration {b : ℕ}
    (Hc : CrossArray K M N) (Hd : DirectArray K M N) (j : Fin K) (hvm : v ≤ N-b)
    (Vlo Vup : Fin K → Submodule ℂ (Fin M → ℂ))
    (Wlo Wup : Fin K → Submodule ℂ (Fin N → ℂ))
    (Ψ : Fin K → Fin (a+u) → Fin M → ℂ) (Φ : Fin K → Fin (N-b) → Fin N → ℂ)
    (x : {i : Fin K // i ≠ j} → Fin ((a+u)*2) → ℝ)
    (hΨ : ∀ i k, Ψ i k ∈ Vup i)
    (hΨlo : ∀ i (k : Fin a), Ψ i (Fin.castAdd u k) ∈ Vlo i)
    (hΦlo : ∀ j w, w ∈ Wlo j → ∀ k, ∑ t, star (Φ j k t) * w t = 0)
    (hΦup : ∀ j w, w ∈ Wup j → ∀ k : Fin (N-b), v ≤ k.val →
      ∑ t, star (Φ j k t) * w t = 0)
    (hlo : ∀ i j (h : i ≠ j), (Vlo i).map (vertexCrossMap Hc j i h) ≤ Wlo j)
    (hup : ∀ i j (h : i ≠ j), (Vup i).map (vertexCrossMap Hc j i h) ≤ Wup j) :
    projectedCross ((splitChannel K M N).symm (Hc,Hd)) j (realFrame (Φ j))
      (fun i => synthesize (Ψ i.val) (x i)) =
    edgeHighLinear (edgeHighGain Hc j hvm (Φ j) Ψ) (edgePackHigh x) := by
  obtain ⟨hl,hh⟩ := edge_cross_coefficients Hc Vlo Vup Wlo Wup Ψ Φ hΨ hΨlo hΦlo hΦup hlo hup
  apply projectedCross_eq_edgeHighLinear Hc Hd j hvm (Φ j) Ψ x
  · intro i k l
    exact hl i.val j i.property k l
  · intro i k hk l
    exact hh i.val j i.property k hk l

open Lean in
run_cmd do
  for decl in #[``projectedCross_synthesize_matrix, ``projectedCross_synthesize_high, ``edgeHighGain_mem_enumeration, ``edge_complex_real, ``edgeHighLinear_pack, ``projectedCross_eq_edgeHighLinear, ``projectedCross_eq_edgeHighLinear_of_configuration] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
