import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCovering
import Mathlib.Probability.Moments.MGFAnalytic

/-! Exponential total-variation decay above the mutual information. -/

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n : ℕ} {s t J : ℝ}

private theorem tilt {f : U → ℝ} (h : 1 ∈ interior (integrableExpSet f μ))
    (hn : (∫ x, exp (f x) ∂μ) = 1) (hs : (∫ x, f x * exp (f x) ∂μ) < s) :
    0 < s ∧ ∃ θ : ℝ, 0 < θ ∧ Integrable (fun x => exp ((1+θ)*f x)) μ ∧
      mgf f μ (1+θ) ≤ exp (θ*s) := by
  have hi : Integrable (fun x => exp (f x)) μ := by
    simpa using integrable_of_mem_integrableExpSet (interior_subset h)
  have hf : Integrable (fun x => f x * exp (f x)) μ := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 1
  constructor
  · have hc : (∫ x, exp (f x) - 1 ∂μ) ≤ ∫ x, f x * exp (f x) ∂μ := by
      apply integral_mono (hi.sub (integrable_const 1)) hf
      intro x
      simp only [Pi.sub_apply]
      have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-f x)) (exp_pos (f x)).le
      rw [← exp_add, neg_add_cancel, exp_zero] at he
      linarith
    rw [integral_sub hi (integrable_const _), hn] at hc
    simpa using hc.trans_lt hs
  have hd : HasDerivAt (mgf f μ) (∫ x, f x * exp (f x) ∂μ) 1 := by
    simpa using hasDerivAt_mgf h
  have he : ∀ᶠ θ : ℝ in 𝓝[>] 0, 1+θ ∈ integrableExpSet f μ :=
    (show Tendsto (fun θ : ℝ => 1+θ) (𝓝[>] 0) (𝓝 1) by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).add
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)))
      (mem_interior_iff_mem_nhds.mp h)
  obtain ⟨θ, hθ, hint, hsl⟩ := (eventually_mem_nhdsWithin.and
    (he.and (hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hs)))).exists
  change 0 < θ at hθ
  refine ⟨θ,hθ,hint,?_⟩
  have h1 : mgf f μ 1 = 1 := by simpa [mgf] using hn
  change θ⁻¹ * (mgf f μ (1+θ) - mgf f μ 1) < s at hsl
  rw [h1, inv_mul_lt_iff₀ hθ] at hsl
  linarith [add_one_le_exp (θ*s)]

/-- The sum of single-letter log likelihood ratios of an independent block. -/
noncomputable def blockLog (f : V × U → ℝ) (p : (Fin n → V) × (Fin n → U)) : ℝ :=
  ∑ i, f (p.1 i, p.2 i)

private theorem block_mgf {f : V × U → ℝ} (n : ℕ)
    (ht : Integrable (fun p => exp (t * f p)) (ν.prod μ)) :
    Integrable (fun p => exp (t * blockLog f p)) ((books ν n).prod (books μ n)) ∧
    (∫ p, exp (t * blockLog f p) ∂(books ν n).prod (books μ n)) = mgf f (ν.prod μ) t ^ n := by
  have he := measurePreserving_arrowProdEquivProdArrow V U (Fin n)
    (fun _ => ν) (fun _ => μ)
  unfold books
  rw [← he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _),
      ← he.integral_comp']
  change Integrable (fun w : Fin n → V × U => exp (t * ∑ i, f (w i))) _ ∧
    (∫ w : Fin n → V × U, exp (t * ∑ i, f (w i)) ∂Measure.pi (fun _ => ν.prod μ)) = _
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine ⟨Integrable.fintype_prod (f := fun _ p => exp (t*f p)) (fun _ => ht), ?_⟩
  rw [integral_fintype_prod_eq_pow (fun p => exp (t*f p)), Fintype.card_fin]
  rfl


private theorem tail_bound {f : V × U → ℝ} {θ : ℝ} (n : ℕ)
    (hi : Integrable (fun p => exp (f p)) (ν.prod μ))
    (hθ : 0 < θ) (ht : Integrable (fun p => exp ((1+θ)*f p)) (ν.prod μ))
    (hmg : mgf f (ν.prod μ) (1+θ) ≤ exp (θ*s)) :
    (∫ p, exp (blockLog f p) - min (exp (blockLog f p)) (exp (n*t))
      ∂(books ν n).prod (books μ n)) ≤ exp (-(n:ℝ) * (θ*(t-s))) := by
  have hi' : Integrable (fun p => exp (1*f p)) (ν.prod μ) := by simpa using hi
  have hb := (block_mgf n hi').1
  simp only [one_mul] at hb
  obtain ⟨hint,heq⟩ := block_mgf n ht
  calc
    _ ≤ ∫ p, exp (-θ*(n*t)) * exp ((1+θ)*blockLog f p)
        ∂(books ν n).prod (books μ n) := by
      apply integral_mono (hb.sub (hb.inf (integrable_const _))) (hint.const_mul _)
      intro p
      change exp (blockLog f p) - min (exp (blockLog f p)) (exp (n*t)) ≤
        exp (-θ*(n*t)) * exp ((1+θ)*blockLog f p)
      rcases le_total (blockLog f p) (↑n*t) with h|h
      · rw [min_eq_left (Real.exp_le_exp.mpr h), sub_self]
        positivity
      · refine (sub_le_self _ (le_min (exp_pos _).le (exp_pos _).le)).trans ?_
        rw [← exp_add, exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left h hθ.le]
    _ ≤ _ := by
      rw [integral_const_mul, heq]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mgf_pos ht).le hmg n)
        (exp_pos _).le).trans ?_
      rw [← Real.exp_nat_mul, ← exp_add]
      exact le_of_eq (congrArg exp (by ring))

private theorem floor_bound (n : ℕ) (hJ : 0 < J) (t : ℝ) :
    0 < ⌊exp (n*J)⌋₊ ∧
    Real.sqrt (exp (n*t) / ⌊exp (n*J)⌋₊) / 2 ≤ exp (-(n:ℝ)*((J-t)/2)) := by
  have h : 1 ≤ exp (n*J) := one_le_exp_iff.mpr (by positivity)
  have hm : 1 ≤ ⌊exp (n*J)⌋₊ := (Nat.one_le_floor_iff _).mpr h
  have hm' : (1 : ℝ) ≤ ⌊exp (n*J)⌋₊ := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < ⌊exp (n*J)⌋₊ := by linarith
  refine ⟨hm, (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_⟩
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, (div_le_iff₀ hm0).mpr ?_⟩
  rw [mul_pow, ← exp_nat_mul]
  have he : exp (n*t) = exp (2 * (-(n:ℝ)*((J-t)/2))) * exp (n*J) := by
    rw [← exp_add]; congr 1; ring
  rw [he]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left (show exp (n*J) ≤ 4 * (⌊exp (n*J)⌋₊ : ℝ)
    by linarith [Nat.lt_floor_add_one (exp (n*J))]) (exp_pos (2 * (-(n:ℝ)*((J-t)/2)))).le]


/-- Exponential soft covering for a memoryless likelihood ratio exp(f)
whose moment generating function is finite on a neighborhood of order one.
The threshold integral is the mutual information in nats. -/
theorem iid_soft_covering {f : V × U → ℝ} (hf : Measurable f)
    (hn : ∀ y, (∫ x, exp (f (y,x)) ∂μ) = 1)
    (hm : 1 ∈ interior (integrableExpSet f (ν.prod μ)))
    (hJ : (∫ p, f p * exp (f p) ∂ν.prod μ) < J) :
    ∃ β : ℝ, 0 < β ∧ ∀ n : ℕ, expectedTV (books μ n) (books ν n) ⌊exp (n*J)⌋₊
      (fun p => exp (blockLog f p)) ≤ 2 * exp (-(n:ℝ)*β) := by
  have hi : Integrable (fun p => exp (f p)) (ν.prod μ) := by
    simpa using integrable_of_mem_integrableExpSet (interior_subset hm)
  have h1 : (∫ p, exp (f p) ∂ν.prod μ) = 1 := by
    rw [integral_prod _ hi]
    simp [hn]
  obtain ⟨s,his,hs⟩ := exists_between hJ
  obtain ⟨t,hst,ht⟩ := exists_between hs
  obtain ⟨hs0,θ,hθ,hint,hmg⟩ := tilt hm h1 his
  let β := min (θ*(t-s)) ((J-t)/2)
  refine ⟨β, lt_min (mul_pos hθ (sub_pos.mpr hst)) (half_pos (sub_pos.mpr ht)), ?_⟩
  intro n
  let L := fun p : (Fin n → V) × (Fin n → U) => exp (blockLog f p)
  let Z := fun p => min (L p) (exp (n*t))
  have hl : Measurable L := by unfold L blockLog; fun_prop
  have he (y : Fin n → V) : (∫ x, L (y,x) ∂books μ n) = 1 := by
    unfold L blockLog books
    simp_rw [Real.exp_sum]
    rw [integral_fintype_prod_eq_prod (E := fun _ : Fin n => U) (fun i x => exp (f (y i,x)))]
    simp [hn]
  have hl' (y : Fin n → V) : Integrable (fun x => L (y,x)) (books μ n) := by
    by_contra h
    simpa [integral_undef h] using he y
  obtain ⟨hm',hflo⟩ := floor_bound n (hs0.trans hs) t
  have hh := soft_covering_bound (ν := books ν n) (Z := Z) hm' hl hl' he
    (hl.min measurable_const) (fun p => le_min (exp_pos _).le (exp_pos _).le)
    (fun p => min_le_right _ _) (fun p => min_le_left _ _) (exp_pos _).le
  refine hh.trans ((add_le_add (tail_bound n hi hθ hint hmg) hflo).trans ?_)
  rw [two_mul]
  exact add_le_add (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) (by simp)))
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_right _ _) (by simp)))


run_cmd do
  for result in #[``iid_soft_covering] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
