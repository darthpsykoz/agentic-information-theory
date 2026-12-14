import InfoTheory.Bridge.UniversalCoding
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Finite likelihood identities used by the hypergraph recovery criterion. -/

open Finset Set BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

/-- Exact finite Bayes decomposition in nats, the first step of Theorem 1. -/
theorem finite_kl_decomposition {I G : Type*} [Fintype I] [Fintype G]
    (prior : ProbDist I) (conditional : I → ProbDist G) (null : ProbDist G)
    (h : ∀ i, 0 < prior.pmf i → AbsCont (conditional i) null) :
    Real.log 2 * klDivergence (Bridge.bayesMixture prior conditional) null =
      (∑ i, prior.pmf i * (Real.log 2 * klDivergence (conditional i) null)) -
        Real.log 2 * mutualInfo (Bridge.jointPrior prior conditional) := by
  have h' := Bridge.bayes_kl_decomposition prior conditional null h
  have hs : (∑ i, prior.pmf i * (Real.log 2 * klDivergence (conditional i) null)) =
      Real.log 2 * ∑ i, prior.pmf i * klDivergence (conditional i) null := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs, h']
  ring

/-- The nats Bernoulli divergence in Theorem 1's edge-revealing argument. -/
noncomputable def bernoulliKL (u v : ℝ) : ℝ :=
  u * Real.log (u / v) + (1 - u) * Real.log ((1 - u) / (1 - v))

theorem bernoulliKL_le_chiSquare {u v : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) :
    bernoulliKL u v ≤ (u - v) ^ 2 / (v * (1 - v)) := by
  have ha := Real.log_le_sub_one_of_pos (div_pos hu hv)
  have hb := Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr hu') (sub_pos.mpr hv'))
  unfold bernoulliKL
  calc
    _ ≤ u * (u / v - 1) + (1 - u) * ((1 - u) / (1 - v) - 1) :=
      add_le_add (mul_le_mul_of_nonneg_left ha hu.le)
        (mul_le_mul_of_nonneg_left hb (by linarith))
    _ = _ := by
      field_simp
      ring

/-- The per-vertex edge-likelihood divergence, with `p` the probability of
a monochromatic edge and `s` the signal degree. -/
noncomputable def edgeLikelihood (d : ℕ) (p s b : ℝ) : ℝ :=
  let a := b + s / p
  let c := b + s
  (p * a * Real.log (a / c) + (1 - p) * b * Real.log (b / c)) / d

private noncomputable def edgeLikelihoodExpanded (d : ℕ) (p s b : ℝ) : ℝ :=
  let a := b + s / p
  let c := b + s
  (p * (a * Real.log a) + (1 - p) * (b * Real.log b) - c * Real.log c) / d

private theorem edgeLikelihood_eq_expanded (d : ℕ) {p s b : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hb : 0 < b) :
    edgeLikelihood d p s b = edgeLikelihoodExpanded d p s b := by
  have ha : 0 < b + s / p := by positivity
  have hc : 0 < b + s := by positivity
  have hsum : p * (b + s / p) + (1 - p) * b = b + s := by
    field_simp
    ring
  unfold edgeLikelihood edgeLikelihoodExpanded
  dsimp only
  rw [Real.log_div ha.ne' hc.ne', Real.log_div hb.ne' hc.ne']
  congr 1
  calc
    _ = p * ((b + s / p) * Real.log (b + s / p)) + (1 - p) * (b * Real.log b) -
        (p * (b + s / p) + (1 - p) * b) * Real.log (b + s) := by ring
    _ = _ := by rw [hsum]

private theorem hasDerivAt_edgeLikelihood (d : ℕ) {p s b : ℝ}
    (hp : 0 < p) (hs : 0 < s) (hb : 0 < b) :
    HasDerivAt (edgeLikelihood d p s)
      ((p * (Real.log (b + s / p) - Real.log (b + s)) +
        (1 - p) * (Real.log b - Real.log (b + s))) / d) b := by
  have ha : 0 < b + s / p := by positivity
  have hc : 0 < b + s := by positivity
  have h₁ : HasDerivAt (fun x : ℝ => (x + s / p) * Real.log (x + s / p))
      (Real.log (b + s / p) + 1) b := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_mul_log ha.ne').comp b ((hasDerivAt_id b).add_const (s / p))
  have h₂ : HasDerivAt (fun x : ℝ => (x + s) * Real.log (x + s))
      (Real.log (b + s) + 1) b := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_mul_log hc.ne').comp b ((hasDerivAt_id b).add_const s)
  have hcalc :
      HasDerivAt (edgeLikelihoodExpanded d p s)
        ((p * (Real.log (b + s / p) - Real.log (b + s)) +
          (1 - p) * (Real.log b - Real.log (b + s))) / d) b := by
    convert (((h₁.const_mul p).add ((Real.hasDerivAt_mul_log hb.ne').const_mul
      (1 - p))).sub h₂).div_const (d : ℝ) using 1 <;> first | rfl | ring
  apply hcalc.congr_of_eventuallyEq
  filter_upwards [(IsOpen.mem_nhds isOpen_Ioi hb : Ioi (0 : ℝ) ∈ nhds b)] with x hx
  exact edgeLikelihood_eq_expanded d hp hs hx

/-- The strict monotonicity of Proposition 2(a), with `p = q^{-(d-1)}`
specialized in `edgeLikelihood_strictAnti_background`. -/
theorem edgeLikelihood_strictAnti {d : ℕ} (hd : 0 < d) {p s : ℝ}
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) :
    StrictAntiOn (edgeLikelihood d p s) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi _) (fun b hb =>
    (hasDerivAt_edgeLikelihood d hp hs hb).continuousAt.continuousWithinAt) ?_
  intro b hb
  have hb' : 0 < b := interior_subset hb
  rw [(hasDerivAt_edgeLikelihood d hp hs hb').deriv]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have ha : 0 < b + s / p := by positivity
  have hc : 0 < b + s := by positivity
  rw [← Real.log_div ha.ne' hc.ne', ← Real.log_div hb'.ne' hc.ne']
  have hstep : s < s / p :=
    (lt_div_iff₀ hp).mpr (by nlinarith [mul_pos hs (sub_pos.mpr hp')])
  have hn : (b + s / p) / (b + s) ≠ 1 := by
    intro he
    have he' := (div_eq_iff hc.ne').mp he
    linarith
  have h₁ := Real.log_lt_sub_one_of_pos (div_pos ha hc) hn
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hb' hc)
  calc
    _ < p * ((b + s / p) / (b + s) - 1) + (1 - p) * (b / (b + s) - 1) :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hp)
        (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp'.le))
    _ = 0 := by
      field_simp
      ring

/-- For each allowed uniformity and community count, the per-vertex
likelihood divergence strictly decreases with background degree. -/
theorem edgeLikelihood_strictAnti_background {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (edgeLikelihood d ((q : ℝ) ^ (d - 1))⁻¹ s) (Ioi 0) := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hpow : (1 : ℝ) < (q : ℝ) ^ (d - 1) :=
    one_lt_pow₀ hq' (by omega)
  exact edgeLikelihood_strictAnti (by omega) (by positivity) (inv_lt_one_of_one_lt₀ hpow) hs

/-- At fixed signal degree above the percolation threshold, the likelihood
divergence under `K ≤ 1` has its unique maximum at the KS boundary. -/
theorem edgeLikelihood_maximized_at_ks_boundary {d q : ℕ} (hd : 3 ≤ d) (hq : 2 ≤ q)
    {s b : ℝ} (hs : 1 / ((d - 1 : ℕ) : ℝ) < s) (hb : 0 < b)
    (hK : ((d - 1 : ℕ) : ℝ) * s ^ 2 / (b + s) ≤ 1) :
    let p := ((q : ℝ) ^ (d - 1))⁻¹
    let b₀ := ((d - 1 : ℕ) : ℝ) * s ^ 2 - s
    edgeLikelihood d p s b ≤ edgeLikelihood d p s b₀ ∧
      (edgeLikelihood d p s b = edgeLikelihood d p s b₀ ↔ b = b₀) := by
  intro p b₀
  have hk : 0 < ((d - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d - 1 by omega)
  have hs' : 0 < s := (by positivity : 0 < 1 / ((d - 1 : ℕ) : ℝ)).trans hs
  have hmul : 1 < s * ((d - 1 : ℕ) : ℝ) := (div_lt_iff₀ hk).mp hs
  have hb₀ : 0 < b₀ := by
    dsimp [b₀]
    nlinarith only [mul_pos hs' (sub_pos.mpr hmul)]
  have hle : b₀ ≤ b := by
    dsimp [b₀]
    linarith [(div_le_iff₀ (by positivity : 0 < b + s)).mp hK]
  rcases hle.lt_or_eq with hlt | he
  · have hneg := edgeLikelihood_strictAnti_background hd hq hs' hb₀ hb hlt
    exact ⟨hneg.le, ⟨fun h => (hneg.ne h).elim, fun h => (hlt.ne h.symm).elim⟩⟩
  · simp [he]

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
