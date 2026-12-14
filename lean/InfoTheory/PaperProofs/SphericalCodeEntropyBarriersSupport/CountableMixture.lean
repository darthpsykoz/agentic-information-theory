import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.Transport

/-! The countable collision-entropy bound underlying Theorem 3(b). -/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure Set Real Filter
open scoped ENNReal InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- The event of a strict inner-product conflict. -/
def conflict (s : ℝ) : Set (E × E) := {z | s < ⟪z.1, z.2⟫_ℝ}

private theorem conflict_measurable (s : ℝ) : MeasurableSet (conflict (E := E) s) :=
  (continuous_inner : Continuous (fun z : E × E => ⟪z.1, z.2⟫_ℝ)).measurable
    measurableSet_Ioi

/-- The weighted sum of the component measures. -/
noncomputable def mixture {ι : Type*} (P : ι → Measure E) (w : ι → ℝ≥0∞) : Measure E :=
  Measure.sum (fun i => w i • P i)

private theorem mixture_probability {ι : Type*} (P : ι → Measure E)
    [∀ i, IsProbabilityMeasure (P i)] (w : ι → ℝ≥0∞) (hw : ∑' i, w i = 1) :
    IsProbabilityMeasure (mixture P w) := by
  refine ⟨?_⟩
  simpa [mixture, Measure.sum_apply _ MeasurableSet.univ, smul_apply] using hw

/-- The exact countable diagonal lower bound on the product of a mixture law. -/
theorem mixture_diagonal {ι : Type*} [Countable ι] (P : ι → Measure E)
    [∀ i, IsProbabilityMeasure (P i)] (w : ι → ℝ≥0∞) (s : ℝ) :
    (∑' i, w i ^ 2 * (P i).prod (P i) (conflict s)) ≤
      (mixture P w).prod (mixture P w) (conflict s) := by
  rw [mixture, Measure.prod_sum, Measure.sum_apply _ (conflict_measurable s)]
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, Measure.smul_apply,
    smul_eq_mul, ← mul_assoc]
  simpa only [pow_two] using
    (tsum_comp_le_tsum_of_injective
      (fun i j h => congrArg Prod.fst h : Function.Injective (fun i : ι => (i, i)))
      (fun (p : ι × ι) => w p.2 * w p.1 * (P p.1).prod (P p.2) (conflict s)))

/-- Collision mass of the mixing weights. -/
noncomputable def collisionWeight {ι : Type*} (w : ι → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i, w i ^ 2

private theorem collisionWeight_le_one {ι : Type*} (w : ι → ℝ≥0∞)
    (hw : ∑' i, w i = 1) : collisionWeight w ≤ 1 := by
  rw [← hw]
  unfold collisionWeight
  apply tsum_le_tsum
  intro i
  have wi : w i ≤ 1 := hw ▸ le_tsum w i
  change w i ^ 2 ≤ w i
  rw [pow_two]
  exact mul_le_of_le_one_right zero_le wi

private theorem collisionWeight_pos {ι : Type*} (w : ι → ℝ≥0∞) (hw : ∑' i, w i = 1) :
    0 < collisionWeight w := by
  by_contra! h
  have h0 : collisionWeight w = 0 := le_antisymm h zero_le
  have hz (i : ι) : w i = 0 := by
    have hle : w i ^ 2 ≤ collisionWeight w := le_tsum (fun j => w j ^ 2) i
    have hi : w i ^ 2 = 0 := le_antisymm (h0 ▸ hle) zero_le
    exact eq_zero_of_pow_eq_zero hi
  simp [hz] at hw

/-- Conflict rate in nats per coordinate. -/
noncomputable def conflictRate (n : ℕ) (s : ℝ) (P : Measure E) : ℝ :=
  -log ((P.prod P (conflict s)).toReal) / n

/-- Order-two Rényi entropy of the mixing weights in nats. -/
noncomputable def mixingRenyi {ι : Type*} (w : ι → ℝ≥0∞) : ℝ :=
  -log (collisionWeight w).toReal

/-- The finite normalized conflict bound prior to taking the asymptotic limit in Theorem 3(b). -/
theorem mixture_conflictRate_le {ι : Type*} [Countable ι] {n : ℕ} (hn : 0 < n)
    (P : ι → Measure E) [∀ i, IsProbabilityMeasure (P i)] (w : ι → ℝ≥0∞)
    (hw : ∑' i, w i = 1) (s L : ℝ)
    (hpos : ∀ i, 0 < (P i).prod (P i) (conflict s))
    (hL : ∀ i, conflictRate n s (P i) ≤ L) :
    conflictRate n s (mixture P w) ≤ L + mixingRenyi w / n := by
  letI := mixture_probability P w hw
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let c := exp (-(n : ℝ) * L)
  have hc : 0 < c := exp_pos _
  have hp (i : ι) : ENNReal.ofReal c ≤ (P i).prod (P i) (conflict s) := by
    have hfin : (P i).prod (P i) (conflict s) ≠ ⊤ := measure_ne_top _ _
    have hp' := ENNReal.toReal_pos (hpos i).ne' hfin
    have hLi := (div_le_iff₀ hn').mp (hL i)
    have hlog : -(n : ℝ) * L ≤ log ((P i).prod (P i) (conflict s)).toReal := by
      unfold conflictRate at hLi
      linarith only [hLi]
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (by simpa [c, exp_log hp'] using exp_le_exp.mpr hlog)
  have hmix : collisionWeight w * ENNReal.ofReal c ≤
      (mixture P w).prod (mixture P w) (conflict s) := by
    unfold collisionWeight
    rw [← ENNReal.tsum_mul_right]
    exact (tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (hp i) zero_le).trans
      (mixture_diagonal P w s)
  have hwfin : collisionWeight w ≠ ⊤ := (collisionWeight_le_one w hw).trans_lt ENNReal.one_lt_top |>.ne
  have hwpos := ENNReal.toReal_pos (collisionWeight_pos w hw).ne' hwfin
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hmix
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at hreal
  have hlog := log_le_log (mul_pos hwpos hc) hreal
  rw [log_mul hwpos.ne' hc.ne', show log c = -(n : ℝ) * L from log_exp _] at hlog
  unfold conflictRate mixingRenyi
  apply (div_le_iff₀ hn').mpr
  rw [add_mul, div_mul_cancel₀ _ hn'.ne']
  linarith only [hlog]

/-- An eventually uniform component rate bound persists after mixing with sublinear
collision entropy. The statement uses the epsilon characterization of the limsup. -/
theorem mixture_barrier {F ι : ℕ → Type*} [∀ n, Countable (ι n)]
    [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]
    [∀ n, MeasurableSpace (F n)] [∀ n, BorelSpace (F n)] [∀ n, SecondCountableTopology (F n)]
    (P : ∀ n, ι n → Measure (F n)) [∀ n i, IsProbabilityMeasure (P n i)]
    (w : ∀ n, ι n → ℝ≥0∞) (hw : ∀ n, ∑' i, w n i = 1) (s L : ℝ)
    (hpos : ∀ᶠ n in atTop, ∀ i, 0 < (P n i).prod (P n i) (conflict s))
    (hcomponents : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i, conflictRate n s (P n i) ≤ L + δ)
    (hweight : Tendsto (fun n => mixingRenyi (w n) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop, conflictRate n s (mixture (P n) (w n)) ≤ L + δ := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := by positivity
  have hsmall : ∀ᶠ n in atTop, mixingRenyi (w n) / (n : ℝ) < δ / 2 :=
    hweight.eventually (eventually_lt_nhds hhalf)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hcomponents (δ / 2) hhalf, hsmall, hpos]
    with n hn h₁ h₂ hp
  linarith only [mixture_conflictRate_le hn (P n) (w n) (hw n) s (L + δ / 2) hp h₁, h₂]

/-- In a separable Euclidean or Hilbert space, every sphere law has positive conflict probability. -/
theorem conflict_pos_of_unit (P : Measure E) [IsProbabilityMeasure P] {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s < 1) (hP : ∀ᵐ x ∂P, ‖x‖ = 1) :
    0 < P.prod P (conflict s) := by
  let U : Set E := {x | ‖x‖ = 1}
  let ε := (1 - s) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨T, hT, hD⟩ := TopologicalSpace.exists_countable_dense (α := E)
  letI : Countable T := hT.to_subtype
  let B : T → Set E := fun y => Metric.ball y.val ε ∩ U
  have hcov : (⋃ y, B y) = U := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy⟩ := mem_iUnion.mp hx
      exact hy.2
    · intro hx
      obtain ⟨y, hy, hdist⟩ := hD.exists_dist_lt x hε
      exact mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨by simpa only [Metric.mem_ball, dist_comm] using hdist, hx⟩⟩
  have hUne : P U ≠ 0 := by
    have hU : P U = P Set.univ := by
      simpa only [Set.univ_inter] using
        (measure_inter_conull (μ := P) (s := Set.univ) (t := U) (ae_iff.mp hP))
    rw [hU, measure_univ]
    exact one_ne_zero
  have hball : ∃ y, 0 < P (B y) := by
    by_contra! h
    apply hUne
    rw [← hcov, measure_iUnion_null_iff]
    exact fun y => le_antisymm (h y) zero_le
  obtain ⟨y, hy⟩ := hball
  have hsub : B y ×ˢ B y ⊆ conflict s := by
    intro z hz
    have hza : dist z.1 y.val < ε := hz.1.1
    have hzb : dist z.2 y.val < ε := hz.2.1
    have hd : ‖z.1 - z.2‖ < 1 - s := by
      rw [← dist_eq_norm]
      have h := dist_triangle z.1 y.val z.2
      rw [dist_comm y.val z.2] at h
      dsimp [ε] at hza hzb
      linarith only [hza, hzb, h]
    have hx : ‖z.1‖ = 1 := hz.1.2
    have hy' : ‖z.2‖ = 1 := hz.2.2
    have hnorm := norm_sub_sq_real z.1 z.2
    have hsq := pow_lt_pow_left₀ hd (norm_nonneg _) (by simp : (2 : ℕ) ≠ 0)
    have hsqp : (1 - s) ^ 2 ≤ 1 - s := by
      have h := mul_nonneg hs₀ (sub_nonneg.mpr hs₁.le)
      nlinarith only [h]
    change s < ⟪z.1, z.2⟫_ℝ
    rw [hx, hy'] at hnorm
    linarith only [hnorm, hsq, hsqp, hs₁]
  have hmass : 0 < P.prod P (B y ×ˢ B y) := by rw [Measure.prod_prod]; exact ENNReal.mul_pos hy.ne' hy.ne'
  exact hmass.trans_le (measure_mono hsub)

/-- Theorem 3(b) for countable mixtures of sphere laws. -/
theorem spherical_mixture_barrier {F ι : ℕ → Type*} [∀ n, Countable (ι n)]
    [∀ n, NormedAddCommGroup (F n)] [∀ n, InnerProductSpace ℝ (F n)]
    [∀ n, MeasurableSpace (F n)] [∀ n, BorelSpace (F n)] [∀ n, SecondCountableTopology (F n)]
    (P : ∀ n, ι n → Measure (F n)) [∀ n i, IsProbabilityMeasure (P n i)]
    (w : ∀ n, ι n → ℝ≥0∞) (hw : ∀ n, ∑' i, w n i = 1)
    (s : ℝ) (hs₀ : 0 < s) (hs₁ : s < 1)
    (hsphere : ∀ n, 2 ≤ n → ∀ i, ∀ᵐ x ∂P n i, ‖x‖ = 1)
    (hcomponents : ∀ δ > 0, ∀ᶠ n in atTop, ∀ i,
      conflictRate n s (P n i) ≤ gaussianRate s + δ)
    (hweight : Tendsto (fun n => mixingRenyi (w n) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ δ > 0, ∀ᶠ n in atTop,
      conflictRate n s (mixture (P n) (w n)) ≤ gaussianRate s + δ :=
  mixture_barrier P w hw s (gaussianRate s)
    ((eventually_ge_atTop (2 : ℕ)).mono fun n hn i =>
      conflict_pos_of_unit (P n i) hs₀.le hs₁ (hsphere n hn i)) hcomponents hweight

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
