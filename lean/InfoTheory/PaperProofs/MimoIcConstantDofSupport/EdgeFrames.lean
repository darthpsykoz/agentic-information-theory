import InfoTheory.PaperProofs.MimoIcConstantDofSupport.VertexInterference
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OrthogonalLayers

/-! Adapted orthonormal frames for the nested edge configurations. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Module
open scoped Classical
variable {M N a u b v : ℕ}

private def edgeCoordinates (n : ℕ) : (Fin n → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm

private theorem edge_inner (x y : Fin M → ℂ) :
    inner ℂ (edgeCoordinates M x) (edgeCoordinates M y) = ∑ k, star (x k) * y k := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

private theorem edge_layer_orthogonal (V W : Submodule ℂ (Fin M → ℂ))
    {x y : Fin M → ℂ} (hx : x ∈ V) (hy : y ∈ Configuration.orthogonalLayer V W) :
    ∑ k, star (y k) * x k = 0 := by
  change y ∈ (((V.map (edgeCoordinates M).toLinearMap)ᗮ ⊓
    W.map (edgeCoordinates M).toLinearMap).map (edgeCoordinates M).symm.toLinearMap) at hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [← edge_inner]
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact ((V.map (edgeCoordinates M).toLinearMap).mem_orthogonal' z).mp hz.1 _ ⟨x,hx,rfl⟩

/-- A frame for the upper subspace whose first block spans the lower one. -/
theorem exists_edge_nested_frame (V W : Submodule ℂ (Fin M → ℂ)) (hVW : V ≤ W)
    (hV : finrank ℂ V = a) (hW : finrank ℂ W = a+u) :
    ∃ Ψ : Fin (a+u) → Fin M → ℂ,
      (∀ i k, ∑ t, star (Ψ i t) * Ψ k t = if i = k then (1 : ℂ) else 0) ∧
      (∀ i, Ψ i ∈ W) ∧ Submodule.span ℂ (Set.range Ψ) = W ∧
      (∀ i : Fin a, Ψ (Fin.castAdd u i) ∈ V) ∧
      Submodule.span ℂ (Set.range fun i : Fin a => Ψ (Fin.castAdd u i)) = V := by
  let L := Configuration.orthogonalLayer V W
  have hL : finrank ℂ L = u := by
    rw [Configuration.orthogonalLayer_finrank hVW, hW, hV]
    omega
  obtain ⟨A,hA,hAm,hAs⟩ := exists_subspace_frame V hV
  obtain ⟨B,hB,hBm,hBs⟩ := exists_subspace_frame L hL
  let Ψ := Fin.append A B
  have hAB (i : Fin a) (j : Fin u) : ∑ t, star (A i t) * B j t = 0 := by
    have h := edge_layer_orthogonal V W (hAm i) (hBm j)
    have hh := congrArg star h
    simpa [map_sum, map_mul, mul_comm] using hh
  refine ⟨Ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
    · simpa [Ψ] using hA i k
    · have hne : Fin.castAdd u i ≠ Fin.natAdd a k := by
        intro he
        have hh := congrArg Fin.val he
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
        omega
      simpa [Ψ,hne] using hAB i k
    · have hne : Fin.natAdd a i ≠ Fin.castAdd u k := by
        intro he
        have hh := congrArg Fin.val he
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hh
        omega
      simpa [Ψ,hne] using edge_layer_orthogonal V W (hAm k) (hBm i)
    · simpa [Ψ] using hB i k
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa [Ψ] using hVW (hAm i)
    · simpa [Ψ] using Configuration.orthogonalLayer_le V W (hBm i)
  · apply le_antisymm
    · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (by
        intro i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simpa [Ψ] using hVW (hAm i)
        · simpa [Ψ] using Configuration.orthogonalLayer_le V W (hBm i)))
    · rw [← Configuration.orthogonalLayer_sup hVW]
      apply sup_le
      · rw [← hAs]
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact Submodule.subset_span ⟨Fin.castAdd u i, by simp [Ψ]⟩
      · change L ≤ _
        rw [← hBs]
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact Submodule.subset_span ⟨Fin.natAdd a i, by simp [Ψ]⟩
  · intro i
    simpa [Ψ] using hAm i
  · simpa [Ψ] using hAs

private def edgePerp (W : Submodule ℂ (Fin N → ℂ)) : Submodule ℂ (Fin N → ℂ) :=
  (W.map (edgeCoordinates N).toLinearMap)ᗮ.map (edgeCoordinates N).symm.toLinearMap

private theorem edgePerp_mem (W : Submodule ℂ (Fin N → ℂ)) (y : Fin N → ℂ) :
    y ∈ edgePerp W ↔ ∀ w ∈ W, ∑ t, star (y t) * w t = 0 := by
  let e := edgeCoordinates N
  let U := W.map e.toLinearMap
  have hm : y ∈ edgePerp W ↔ e y ∈ Uᗮ := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (e.apply_symm_apply x).symm ▸ hx
    · exact fun hy => ⟨e y, hy, e.symm_apply_apply y⟩
  rw [hm, Submodule.mem_orthogonal']
  constructor
  · intro h w hw
    rw [← edge_inner]
    exact h (e w) ⟨w,hw,rfl⟩
  · rintro h _ ⟨w,hw,rfl⟩
    exact (edge_inner y w).trans (h w hw)

private theorem edgePerp_rank (W : Submodule ℂ (Fin N → ℂ)) (hW : finrank ℂ W = b) :
    finrank ℂ (edgePerp W) = N-b := by
  let e := edgeCoordinates N
  let U := W.map e.toLinearMap
  have hU : finrank ℂ U = b := (e.finrank_map_eq W).trans hW
  have hd := U.finrank_add_finrank_orthogonal
  rw [hU, finrank_euclideanSpace_fin] at hd
  exact (e.symm.finrank_map_eq Uᗮ).trans (by omega)

/-- The receive frame is ordered with the quotient block first, followed by
vectors orthogonal to the upper receive subspace. -/
theorem exists_edge_receive_frame (Wlo Wup : Submodule ℂ (Fin N → ℂ))
    (hWU : Wlo ≤ Wup) (hlo : finrank ℂ Wlo = b) (hup : finrank ℂ Wup = b+v)
    (hbv : b+v ≤ N) :
    ∃ Φ : Fin (N-b) → Fin N → ℂ,
      (∀ i k, ∑ t, star (Φ i t) * Φ k t = if i = k then (1 : ℂ) else 0) ∧
      (∀ w ∈ Wlo, ∀ k, ∑ t, star (Φ k t) * w t = 0) ∧
      (∀ w ∈ Wup, ∀ k : Fin (N-b), v ≤ k.val →
        ∑ t, star (Φ k t) * w t = 0) ∧
      (∀ y, y ∈ Submodule.span ℂ (Set.range Φ) ↔ ∀ w ∈ Wlo,
        ∑ t, star (y t) * w t = 0) := by
  let Q := edgePerp Wup
  let R := edgePerp Wlo
  have hQR : Q ≤ R := by
    intro x hx
    apply (edgePerp_mem Wlo x).mpr
    exact fun w hw => (edgePerp_mem Wup x).mp hx w (hWU hw)
  have hQ : finrank ℂ Q = N-(b+v) := edgePerp_rank Wup hup
  have hR : finrank ℂ R = (N-(b+v))+v := by
    rw [show R = edgePerp Wlo from rfl, edgePerp_rank Wlo hlo]
    omega
  obtain ⟨A,hA,hAR,hAs,hAQ,hAqs⟩ := exists_edge_nested_frame Q R hQR hQ hR
  let e : Fin (N-b) ≃ Fin ((N-(b+v))+v) :=
    (finCongr (show N-b = v+(N-(b+v)) by omega)).trans finAddFlip
  let Φ := fun i => A (e i)
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · intro i k
    simpa [Φ, e.injective.eq_iff] using hA (e i) (e k)
  · intro w hw k
    exact (edgePerp_mem Wlo _).mp (hAR (e k)) w hw
  · intro w hw k hk
    have hk' : (e k).val < N-(b+v) := by
      dsimp [e]
      rw [finAddFlip_apply_mk_right] <;> simp_all <;> omega
    let q : Fin (N-(b+v)) := ⟨(e k).val,hk'⟩
    have heq : e k = Fin.castAdd v q := Fin.ext rfl
    have hmem : Φ k ∈ Q := by
      change A (e k) ∈ Q
      rw [heq]
      exact hAQ q
    exact (edgePerp_mem Wup _).mp hmem w hw
  · intro y
    have hrange : Set.range Φ = Set.range A := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨e i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨e.symm i, by simp [Φ]⟩
    rw [hrange,hAs]
    exact edgePerp_mem Wlo y

/-- For each off-diagonal physical cross-link, the lower transmit columns
vanish in every projected row, while all upper columns vanish beyond the first
v quotient rows. -/
theorem edge_cross_coefficients {K : ℕ} (Hc : CrossArray K M N)
    (Vlo Vup : Fin K → Submodule ℂ (Fin M → ℂ))
    (Wlo Wup : Fin K → Submodule ℂ (Fin N → ℂ))
    (Ψ : Fin K → Fin (a+u) → Fin M → ℂ)
    (Φ : Fin K → Fin (N-b) → Fin N → ℂ)
    (hΨ : ∀ i k, Ψ i k ∈ Vup i)
    (hΨlo : ∀ i (k : Fin a), Ψ i (Fin.castAdd u k) ∈ Vlo i)
    (hΦlo : ∀ j w, w ∈ Wlo j → ∀ k, ∑ t, star (Φ j k t) * w t = 0)
    (hΦup : ∀ j w, w ∈ Wup j → ∀ k : Fin (N-b), v ≤ k.val →
      ∑ t, star (Φ j k t) * w t = 0)
    (hlo : ∀ i j (h : i ≠ j), (Vlo i).map (vertexCrossMap Hc j i h) ≤ Wlo j)
    (hup : ∀ i j (h : i ≠ j), (Vup i).map (vertexCrossMap Hc j i h) ≤ Wup j) :
    (∀ i j (h : i ≠ j) (k : Fin (N-b)) (l : Fin a),
      ∑ t, star (Φ j k t) * (∑ q, Hc ⟨(j,i,t,q),h.symm⟩ * Ψ i (Fin.castAdd u l) q) = 0) ∧
    (∀ i j (h : i ≠ j) (k : Fin (N-b)), v ≤ k.val → ∀ l : Fin (a+u),
      ∑ t, star (Φ j k t) * (∑ q, Hc ⟨(j,i,t,q),h.symm⟩ * Ψ i l q) = 0) := by
  constructor
  · intro i j h k l
    have hm := hlo i j h (Submodule.mem_map_of_mem (hΨlo i l))
    exact hΦlo j _ hm k
  · intro i j h k hk l
    have hm := hup i j h (Submodule.mem_map_of_mem (hΨ i l))
    exact hΦup j _ hm k hk

open Lean in
run_cmd do
  for decl in #[``edge_inner, ``edge_layer_orthogonal, ``exists_edge_nested_frame, ``edgePerp_mem, ``edgePerp_rank, ``exists_edge_receive_frame, ``edge_cross_coefficients] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
