import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Finite-input projection geometry for the covert second-order expansion. -/

open scoped BigOperators InnerProductSpace Topology
open Set Filter

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {I : Type*} [Fintype I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Linear combination of active directions with the given composition. -/
def mix (u : I → H) : (I → ℝ) →ₗ[ℝ] H where
  toFun b := ∑ i, b i • u i
  map_add' b b' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r b := by simp [smul_smul, Finset.smul_sum]

/-- The objective is the dot product with the active divergence vector. -/
noncomputable def objective (d : I → ℝ) : (I → ℝ) →ₗ[ℝ] ℝ := mix d

/-- Nonnegative compositions with unit objective. -/
def unitSlice (d : I → ℝ) : Set (I → ℝ) :=
  {b | (∀ i, 0 ≤ b i) ∧ objective d b = 1}

/-- The image of the unit-objective slice under the active-direction map. -/
def shiftSet (u : I → H) (d : I → ℝ) : Set H := mix u '' unitSlice d

/-- The optimal composition face is given by finitely many linear inequalities
and equalities in the coefficient space. -/
def compositionFace (u : I → H) (d : I → ℝ) (c : ℝ) (g : H) (s : ℝ) :
    Set (I → ℝ) :=
  {b | (∀ i, 0 ≤ b i) ∧ mix u b = s • g ∧ objective d b = s / c}

omit [Fintype I] in
private theorem closed_nonnegative :
    IsClosed {b : I → ℝ | ∀ i, 0 ≤ b i} := by
  rw [show {b : I → ℝ | ∀ i, 0 ≤ b i} =
    ⋂ i : I, {b : I → ℝ | 0 ≤ b i} by ext b; simp]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)

omit [Fintype I] in
private theorem convex_nonnegative :
    Convex ℝ {b : I → ℝ | ∀ i, 0 ≤ b i} := by
  intro b hb b' hb' a a' ha ha' _
  exact fun i => add_nonneg (mul_nonneg ha (hb i)) (mul_nonneg ha' (hb' i))

private theorem closed_slice (d : I → ℝ) : IsClosed (unitSlice d) :=
  closed_nonnegative.inter
    (isClosed_eq (objective d).continuous_of_finiteDimensional continuous_const)

private theorem convex_slice (d : I → ℝ) : Convex ℝ (unitSlice d) := by
  exact convex_nonnegative.inter ((convex_singleton (1 : ℝ)).linear_preimage (objective d))

private theorem slice_nonempty (d : I → ℝ) (hd : ∃ i, 0 < d i) :
    (unitSlice d).Nonempty := by
  classical
  obtain ⟨i, hi⟩ := hd
  let b : I → ℝ := fun j => if j = i then (d i)⁻¹ else 0
  refine ⟨b, ?_, ?_⟩
  · intro j
    simp [b, inv_nonneg.mpr hi.le, apply_ite]
  · change (∑ j, b j * d j) = 1
    rw [Finset.sum_eq_single i]
    · simp [b, hi.ne']
    · intro j _ hji
      simp [b, hji]
    · simp

private theorem projection_support {K : Set H} (Kne : K.Nonempty) (Kcomplete : IsComplete K)
    (Kconvex : Convex ℝ K) :
    ∃ p ∈ K, (∀ x ∈ K, ‖p‖ ≤ ‖x‖) ∧
      (∀ x ∈ K, ‖x‖ ≤ ‖p‖ → x = p) ∧ (∀ x ∈ K, ‖p‖ ^ 2 ≤ ⟪p, x⟫_ℝ) := by
  obtain ⟨p, hp, hproj⟩ := exists_norm_eq_iInf_of_complete_convex Kne Kcomplete Kconvex (0 : H)
  have hsup : ∀ x ∈ K, ‖p‖ ^ 2 ≤ ⟪p, x⟫_ℝ := by
    intro x hx
    have h := (norm_eq_iInf_iff_real_inner_le_zero Kconvex hp).mp hproj x hx
    simp only [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  refine ⟨p, hp, ?_, ?_, hsup⟩
  · intro x hx
    simpa using hproj.le.trans
      (ciInf_le ⟨0, fun _ ⟨_, hv⟩ => hv ▸ norm_nonneg _⟩ (⟨x, hx⟩ : K))
  · intro x hx hxp
    have hsub := norm_sub_sq_real x p
    rw [real_inner_comm] at hsub
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hxp 2
    have hzero : ‖x - p‖ ^ 2 = 0 := by
      nlinarith [hsup x hx, sq_nonneg ‖x - p‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hzero))

private theorem separator [Nonempty I] (u : I → H)
    (hu : 0 ∉ convexHull ℝ (range u)) :
    ∃ h : H, ∃ a : ℝ, 0 < a ∧ (∀ i, a ≤ ⟪h, u i⟫_ℝ) := by
  let K := convexHull ℝ (range u)
  have hc : IsCompact K := (finite_range u).isCompact_convexHull ℝ
  have hne : K.Nonempty := Set.range_nonempty u |>.mono (subset_convexHull ℝ _)
  obtain ⟨h, hh, _, _, hsup⟩ :=
    projection_support hne hc.isComplete (convex_convexHull ℝ _)
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr (fun he => hu (he ▸ hh))
  exact ⟨h, ‖h‖ ^ 2, pow_pos hpos _, fun i => hsup (u i) (subset_convexHull ℝ _ ⟨i, rfl⟩)⟩

private theorem sep_bound {u : I → H} {h : H} {a : ℝ}
    (hu : ∀ i, a ≤ ⟪h, u i⟫_ℝ) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) :
    a * (∑ i, |b i|) ≤ ⟪h, mix u b⟫_ℝ ∧ ⟪h, mix u b⟫_ℝ ≤ ‖h‖ * ‖mix u b‖ := by
  refine ⟨?_, real_inner_le_norm _ _⟩
  change a * (∑ i, |b i|) ≤ ⟪h, ∑ i, b i • u i⟫_ℝ
  rw [Finset.mul_sum, inner_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_of_nonneg (hb i), real_inner_smul_right, mul_comm a]
    exact mul_le_mul_of_nonneg_left (hu i) (hb i)

private theorem coeff_le {u : I → H} {h : H} {a : ℝ}
    (ha : 0 < a) (hu : ∀ i, a ≤ ⟪h, u i⟫_ℝ) {b : I → ℝ} (hb : ∀ i, 0 ≤ b i)
    {R : ℝ} (hR : ‖mix u b‖ ≤ R) (i : I) :
    b i ≤ ‖h‖ * R / a := by
  have hbound := sep_bound hu hb
  apply (le_div_iff₀ ha).mpr
  calc
    b i * a = a * b i := mul_comm _ _
    _ ≤ a * ∑ j, |b j| := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      rw [← abs_of_nonneg (hb i)]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
    _ ≤ ‖h‖ * ‖mix u b‖ := hbound.1.trans hbound.2
    _ ≤ ‖h‖ * R := mul_le_mul_of_nonneg_left hR (norm_nonneg _)

private theorem closed_shift {u : I → H} {d : I → ℝ} {h : H} {a : ℝ}
    (ha : 0 < a) (hu : ∀ i, a ≤ ⟪h, u i⟫_ℝ) : IsClosed (shiftSet u d) := by
  rw [← isSeqClosed_iff_isClosed]
  intro x y hx hlim
  choose b hb hmap using hx
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto x hlim)
  let box := (univ : Set I).pi (fun _ => Icc 0 (‖h‖ * R / a))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hmem n : b n ∈ box := fun i _ =>
    ⟨(hb n).1 i, coeff_le ha hu (hb n).1 (by simpa only [hmap n] using hR (x n) (mem_range_self n)) i⟩
  obtain ⟨p, _, f, hmono, hp⟩ := hbox.tendsto_subseq hmem
  refine ⟨p, (closed_slice d).mem_of_tendsto hp (Eventually.of_forall fun n => hb (f n)), ?_⟩
  have hs : Tendsto (fun n => mix u (b (f n))) atTop (𝓝 (mix u p)) :=
    (mix u).continuous_of_finiteDimensional.continuousAt.tendsto.comp hp
  simp_rw [hmap] at hs
  exact tendsto_nhds_unique hs (hlim.comp hmono.tendsto_atTop)

private theorem normalized_support {u : I → H} {d : I → ℝ}
    (hd : ∀ i, 0 ≤ d i) {p : H} (hp : p ∈ shiftSet u d)
    (hsup : ∀ x ∈ shiftSet u d, ‖p‖ ^ 2 ≤ ⟪p, x⟫_ℝ) :
    ∀ b : I → ℝ, (∀ i, 0 ≤ b i) → ‖p‖ ^ 2 * objective d b ≤ ⟪p, mix u b⟫_ℝ := by
  intro b hb
  have hdb : 0 ≤ objective d b := Finset.sum_nonneg fun i _ => mul_nonneg (hb i) (hd i)
  rcases hdb.eq_or_lt with hz | hpos
  · obtain ⟨a, ha, rfl⟩ := hp
    have hnew : mix u (a + b) ∈ shiftSet u d :=
      ⟨a + b, ⟨fun i => add_nonneg (ha.1 i) (hb i), by
        rw [map_add, ha.2, ← hz, add_zero]⟩, rfl⟩
    have h := hsup _ hnew
    rw [map_add, inner_add_right, real_inner_self_eq_norm_sq] at h
    rw [← hz, mul_zero]
    linarith
  · have hnew : mix u ((objective d b)⁻¹ • b) ∈ shiftSet u d :=
      ⟨_, ⟨fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (hb i), by
        change objective d ((objective d b)⁻¹ • b) = 1
        rw [map_smul]
        exact inv_mul_cancel₀ hpos.ne'⟩, rfl⟩
    have h := hsup _ hnew
    rw [map_smul, real_inner_smul_right, ← div_eq_inv_mul] at h
    exact (le_div_iff₀ hpos).mp h

/-- All four clauses of the projection proposition, expressed in Hilbert coordinates. -/
def ProjectionGeometry (u : I → H) (d : I → ℝ) : Prop :=
  (∃ (h : H) (a : ℝ), 0 < a ∧ (∀ i, a ≤ ⟪h, u i⟫_ℝ) ∧
    ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      a * (∑ i, |b i|) ≤ ⟪h, mix u b⟫_ℝ ∧ ⟪h, mix u b⟫_ℝ ≤ ‖h‖ * ‖mix u b‖) ∧
  IsClosed (shiftSet u d) ∧ Convex ℝ (shiftSet u d) ∧
  ∃ (c : ℝ) (g : H), 0 < c ∧ ‖g‖ = 1 ∧ c • g ∈ shiftSet u d ∧
    (∀ p ∈ shiftSet u d, c ≤ ‖p‖ ∧ (‖p‖ = c → p = c • g)) ∧
    (∀ b : I → ℝ, (∀ i, 0 ≤ b i) → c * objective d b ≤ ⟪g, mix u b⟫_ℝ) ∧
    ∀ s : ℝ, 0 < s → (compositionFace u d c g s).Nonempty ∧
      IsCompact (compositionFace u d c g s) ∧ Convex ℝ (compositionFace u d c g s)

theorem projectionGeometry [CompleteSpace H] (u : I → H) (d : I → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hd' : ∃ i, 0 < d i) (hu : 0 ∉ convexHull ℝ (range u)) :
    ProjectionGeometry u d := by
  let : Nonempty I := ⟨hd'.choose⟩
  obtain ⟨h, a, ha, hsep⟩ := separator u hu
  have hclosed := closed_shift (d := d) ha hsep
  have hconvex := (convex_slice d).linear_image (mix u)
  change Convex ℝ (shiftSet u d) at hconvex
  obtain ⟨p, hp, hmin, huniq, hsup⟩ :=
    projection_support ((slice_nonempty d hd').image _) hclosed.isComplete hconvex
  have hne : p ≠ 0 := by
    intro hp0
    obtain ⟨b, hb, he⟩ := hp
    have h := sep_bound hsep hb.1
    rw [he, hp0, inner_zero_right] at h
    have hsum : (∑ i, |b i|) ≤ 0 := nonpos_of_mul_nonpos_right h.1 ha
    have hbzero i : b i = 0 := by
      have hle := Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ i)
      rw [abs_of_nonneg (hb.1 i)] at hle
      exact le_antisymm (hle.trans hsum) (hb.1 i)
    have : b = 0 := funext hbzero
    simp [this, unitSlice] at hb
  let c := ‖p‖
  let g : H := c⁻¹ • p
  have hc : 0 < c := norm_pos_iff.mpr hne
  have hg : ‖g‖ = 1 := by
    simp [g, norm_smul, c, norm_ne_zero_iff.mpr hne]
  have hcg : c • g = p := by simp [g, smul_smul, hc.ne']
  refine ⟨⟨h, a, ha, hsep, fun _ hb => sep_bound hsep hb⟩, hclosed, hconvex,
    c, g, hc, hg, hcg.symm ▸ hp, fun x hx => ⟨hmin x hx, fun he => hcg.symm ▸ huniq x hx he.le⟩, ?_, ?_⟩
  · intro b hb
    rw [show ⟪g, mix u b⟫_ℝ = ⟪p, mix u b⟫_ℝ / c by
      simp [g, real_inner_smul_left, div_eq_inv_mul]]
    apply (le_div_iff₀ hc).mpr
    have h := normalized_support hd hp hsup b hb
    convert h using 1
    dsimp [c]
    ring
  · intro s hs
    let F := compositionFace u d c g s
    have hF : F = {b : I → ℝ | ∀ i, 0 ≤ b i} ∩
      ((mix u) ⁻¹' {s • g} ∩ (objective d) ⁻¹' {s / c}) := rfl
    have hFclosed : IsClosed F := by
      rw [hF]
      exact closed_nonnegative.inter
        ((isClosed_singleton.preimage (mix u).continuous_of_finiteDimensional).inter
        (isClosed_singleton.preimage (objective d).continuous_of_finiteDimensional))
    have hFconvex : Convex ℝ F := by
      rw [hF]
      exact convex_nonnegative.inter
        (((convex_singleton _).linear_preimage _).inter ((convex_singleton _).linear_preimage _))
    obtain ⟨b, hb, hbp⟩ := hp
    have hex : (s / c) • b ∈ F := by
      refine ⟨fun i => mul_nonneg (div_nonneg hs.le hc.le) (hb.1 i), ?_, ?_⟩
      · rw [map_smul, hbp, ← hcg, smul_smul, div_mul_cancel₀ _ hc.ne']
      · simp [hb.2]
    refine ⟨⟨_, hex⟩, ?_, hFconvex⟩
    apply (isCompact_univ_pi fun _ : I => isCompact_Icc (a := (0 : ℝ))
      (b := ‖h‖ * s / a)).of_isClosed_subset hFclosed
    intro b' hb' i _
    have hnorm : ‖mix u b'‖ ≤ s := by rw [hb'.2.1, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.le, hg, mul_one]
    exact ⟨hb'.1 i, coeff_le ha hsep hb'.1 hnorm i⟩

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
