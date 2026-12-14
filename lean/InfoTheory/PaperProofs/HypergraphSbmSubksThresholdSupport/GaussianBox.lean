import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The Gaussian entropy integral and deterministic concavity-box bound. -/

open Finset MeasureTheory ProbabilityTheory Set BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q N : ℕ}

/-- Standard normal law and its cumulative distribution function. -/
noncomputable def standardGaussian : Measure ℝ := gaussianReal 0 1

noncomputable def gaussianCDF (x : ℝ) : ℝ := cdf standardGaussian x

noncomputable def softmax (z : Fin q → ℝ) (i : Fin q) : ℝ :=
  Real.exp (z i) / ∑ j, Real.exp (z j)

noncomputable def softmaxEntropy (z : Fin q → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (softmax z i)

/-- The first score has mean `μ` and all scores have variance `μ`,
given independent standard normal inputs. -/
noncomputable def gaussianLogits (μ : ℝ) (g : Fin q → ℝ) (i : Fin q) : ℝ :=
  (if i.val = 0 then μ else 0) + Real.sqrt μ * g i

noncomputable def gaussianEntropy (q : ℕ) (μ : ℝ) : ℝ :=
  ∫ g, softmaxEntropy (gaussianLogits μ g) ∂Measure.pi (fun _ : Fin q => standardGaussian)

noncomputable def gridStep (B : ℝ) (N : ℕ) : ℝ := 2 * B / N

noncomputable def gridEdge (B : ℝ) (N j : ℕ) : ℝ := -B + j * gridStep B N

noncomputable def gridMidpoint (B : ℝ) (N j : ℕ) : ℝ :=
  (gridEdge B N j + gridEdge B N (j + 1)) / 2

noncomputable def normalBinMass (B : ℝ) (N j : ℕ) : ℝ :=
  gaussianCDF (gridEdge B N (j + 1)) - gaussianCDF (gridEdge B N j)

private noncomputable def gaussianBox (B : ℝ) (t : Fin q → Fin N) : Set (Fin q → ℝ) :=
  univ.pi (fun i => Ioc (gridEdge B N (t i).val) (gridEdge B N ((t i).val + 1)))

/-- Weights with the largest logit subtracted, as in the manuscript. -/
noncomputable def boxWeight (z : Fin q → ℝ) (i : Fin q) : ℝ :=
  Real.exp (z i - sSup (range z))

noncomputable def boxLower (z : Fin q → ℝ) (δ : ℝ) (i : Fin q) : ℝ :=
  boxWeight z i / (boxWeight z i + Real.exp δ * ((∑ j, boxWeight z j) - boxWeight z i))

noncomputable def boxUpper (z : Fin q → ℝ) (δ : ℝ) (i : Fin q) : ℝ :=
  (Real.exp δ * boxWeight z i) /
    (Real.exp δ * boxWeight z i + ((∑ j, boxWeight z j) - boxWeight z i))

noncomputable def boxEntropy (z : Fin q → ℝ) (δ : ℝ) : ℝ :=
  ∑ i, min (Real.negMulLog (boxLower z δ i)) (Real.negMulLog (boxUpper z δ i))

private noncomputable def odds (z : Fin q → ℝ) (i : Fin q) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, Real.exp (z j - z i)

private theorem odds_nonneg (z : Fin q → ℝ) (i : Fin q) : 0 ≤ odds z i :=
  Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)

private theorem softmax_eq_one_div_odds (z : Fin q → ℝ) (i : Fin q) :
    softmax z i = 1 / (1 + odds z i) := by
  have hsum := Finset.sum_erase_add Finset.univ (fun j => Real.exp (z j)) (Finset.mem_univ i)
  have hexp : Real.exp (z i) ≠ 0 := Real.exp_ne_zero _
  unfold softmax odds
  simp_rw [Real.exp_sub]
  rw [← Finset.sum_div, ← hsum]
  have hd : 0 ≤ ∑ j ∈ Finset.univ.erase i, Real.exp (z j) :=
    Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
  field_simp
  exact add_comm _ _

private theorem sum_boxWeight_sub (z : Fin q → ℝ) (i : Fin q) :
    (∑ j, boxWeight z j) - boxWeight z i = boxWeight z i * odds z i := by
  have hsum := Finset.sum_erase_add Finset.univ (boxWeight z) (Finset.mem_univ i)
  rw [← hsum, add_sub_cancel_right, odds, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [boxWeight, ← Real.exp_add]

private theorem boxLower_eq_one_div_odds (z : Fin q → ℝ) (δ : ℝ) (i : Fin q) :
    boxLower z δ i = 1 / (1 + Real.exp δ * odds z i) := by
  unfold boxLower
  rw [sum_boxWeight_sub]
  have hw : 0 < boxWeight z i := Real.exp_pos _
  have ho := odds_nonneg z i
  field_simp

private theorem boxUpper_eq_one_div_odds (z : Fin q → ℝ) (δ : ℝ) (i : Fin q) :
    boxUpper z δ i = 1 / (1 + Real.exp (-δ) * odds z i) := by
  unfold boxUpper
  rw [sum_boxWeight_sub, Real.exp_neg]
  have hw : 0 < boxWeight z i := Real.exp_pos _
  have ho := odds_nonneg z i
  field_simp

private theorem odds_bounds (z m : Fin q → ℝ) (δ : ℝ)
    (h : ∀ j, |z j - m j| ≤ δ / 2) (i : Fin q) :
    Real.exp (-δ) * odds m i ≤ odds z i ∧ odds z i ≤ Real.exp δ * odds m i := by
  unfold odds
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor <;> (apply Finset.sum_le_sum; intro j _; rw [← Real.exp_add])
  · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h j)).1, (abs_le.mp (h i)).2])
  · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h j)).2, (abs_le.mp (h i)).1])

private theorem boxEntropy_le (z m : Fin q → ℝ) (δ : ℝ)
    (h : ∀ i, |z i - m i| ≤ δ / 2) :
    boxEntropy m δ ≤ softmaxEntropy z := by
  unfold boxEntropy softmaxEntropy
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hl, hu⟩ := odds_bounds z m δ h i
  have hz := odds_nonneg z i
  have hm := odds_nonneg m i
  rw [boxLower_eq_one_div_odds, boxUpper_eq_one_div_odds, softmax_eq_one_div_odds]
  refine Real.concaveOn_negMulLog.min_le_of_mem_Icc ?_ ?_ ⟨?_, ?_⟩
  · change 0 ≤ 1 / (1 + Real.exp δ * odds m i)
    positivity
  · change 0 ≤ 1 / (1 + Real.exp (-δ) * odds m i)
    positivity
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem softmax_mem_unit (z : Fin q → ℝ) (i : Fin q) : softmax z i ∈ Set.Icc 0 1 := by
  rw [softmax_eq_one_div_odds]
  have hz := odds_nonneg z i
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private theorem softmaxEntropy_nonneg (z : Fin q → ℝ) : 0 ≤ softmaxEntropy z :=
  Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (softmax_mem_unit z i).1
    (softmax_mem_unit z i).2

private theorem softmaxEntropy_le_card (z : Fin q → ℝ) : softmaxEntropy z ≤ q := by
  calc
    _ ≤ ∑ _ : Fin q, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      (Real.negMulLog_le_one_sub_self (softmax_mem_unit z i).1).trans (by
        linarith [(softmax_mem_unit z i).1])
    _ = _ := by simp

private theorem continuous_softmaxEntropy {α : Type*} [TopologicalSpace α]
    {f : α → Fin q → ℝ} (hf : ∀ i, Continuous (fun x => f x i)) :
    Continuous (fun x => softmaxEntropy (f x)) := by
  unfold softmaxEntropy softmax
  apply continuous_finsetSum _
  intro i _
  apply Real.continuous_negMulLog.comp
  refine (Real.continuous_exp.comp (hf i)).div
    (continuous_finsetSum _ (fun j _ => Real.continuous_exp.comp (hf j))) ?_
  intro x
  exact ne_of_gt (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩)

private theorem continuous_gaussianEntropyIntegrand (q : ℕ) (μ : ℝ) :
    Continuous (fun g : Fin q → ℝ => softmaxEntropy (gaussianLogits μ g)) := by
  apply continuous_softmaxEntropy
  intro i
  unfold gaussianLogits
  fun_prop

/-- The standard Gaussian representation gives exactly the product law of
the shifted first score and the unshifted remaining scores in the paper. -/
theorem gaussianEntropy_eq_integral_gaussianReal (q : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    gaussianEntropy q μ =
      ∫ z, softmaxEntropy z ∂Measure.pi (fun i : Fin q =>
        gaussianReal (if i.val = 0 then μ else 0) μ.toNNReal) := by
  let : IsProbabilityMeasure standardGaussian := by unfold standardGaussian; infer_instance
  let coord (i : Fin q) (x : ℝ) := (if i.val = 0 then μ else 0) + Real.sqrt μ * x
  have hc (i : Fin q) : Measurable (coord i) := by unfold coord; fun_prop
  have hcoord (i : Fin q) : standardGaussian.map (coord i) =
      gaussianReal (if i.val = 0 then μ else 0) μ.toNNReal := by
    let m := if i.val = 0 then μ else 0
    change (gaussianReal 0 1).map ((m + ·) ∘ (Real.sqrt μ * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1
    apply NNReal.eq
    exact (Real.sq_sqrt hμ).trans (Real.coe_toNNReal _ hμ).symm
  let ν := Measure.pi (fun _ : Fin q => standardGaussian)
  have hm : Measurable (gaussianLogits μ : (Fin q → ℝ) → Fin q → ℝ) :=
    Measurable.of_eval fun i => (hc i).comp (measurable_pi_apply i)
  have hmap : ν.map (gaussianLogits μ) = Measure.pi (fun i : Fin q =>
      gaussianReal (if i.val = 0 then μ else 0) μ.toNNReal) := by
    change ν.map (fun g i => coord i (g i)) = _
    rw [Measure.pi_map_pi (fun i => (hc i).aemeasurable)]
    simp_rw [hcoord]
  have hc' : Continuous (softmaxEntropy : (Fin q → ℝ) → ℝ) :=
    continuous_softmaxEntropy (fun i => continuous_apply i)
  rw [← hmap, integral_map hm.aemeasurable hc'.aestronglyMeasurable]
  rfl

private theorem measurableSet_gaussianBox (B : ℝ) (t : Fin q → Fin N) :
    MeasurableSet (gaussianBox B t) :=
  MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ioc)

private theorem pairwiseDisjoint_gaussianBox {B : ℝ} (hB : 0 < B) (hN : 0 < N) :
    Pairwise (fun s t : Fin q → Fin N => Disjoint (gaussianBox B s) (gaussianBox B t)) := by
  intro s t hst
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ t i := by
    by_contra! he
    exact hst (funext he)
  rw [Set.disjoint_left]
  intro g hs ht
  have hsg := hs i (Set.mem_univ i)
  have htg := ht i (Set.mem_univ i)
  have hstep : 0 < gridStep B N := by unfold gridStep; positivity
  have hmono : Monotone (gridEdge B N) := fun a b hab => by
    unfold gridEdge
    gcongr
  have key (a b : Fin N) (hx : g i ∈ Ioc (gridEdge B N a.val) (gridEdge B N (a.val + 1)))
      (hy : g i ∈ Ioc (gridEdge B N b.val) (gridEdge B N (b.val + 1)))
      (hab : a < b) : False :=
    (not_lt_of_ge (hx.2.trans (hmono (show a.val + 1 ≤ b.val by omega)))) hy.1
  rcases lt_or_gt_of_ne hi with hab | hab
  · exact key (s i) (t i) hsg htg hab
  · exact key (t i) (s i) htg hsg hab

private theorem gaussianBox_logit_close {B μ : ℝ} {t : Fin q → Fin N} {g : Fin q → ℝ}
    (hg : g ∈ gaussianBox B t) (i : Fin q) :
    |gaussianLogits μ g i - gaussianLogits μ (fun j => gridMidpoint B N (t j).val) i| ≤
      (gridStep B N * Real.sqrt μ) / 2 := by
  have hi : g i ∈ Ioc (gridEdge B N (t i).val) (gridEdge B N ((t i).val + 1)) :=
    hg i (Set.mem_univ i)
  have hw : gridEdge B N ((t i).val + 1) - gridEdge B N (t i).val = gridStep B N := by
    simp only [gridEdge, Nat.cast_add, Nat.cast_one]
    ring
  have hg' : |g i - gridMidpoint B N (t i).val| ≤ gridStep B N / 2 := by
    rw [abs_le]
    unfold gridMidpoint
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  unfold gaussianLogits
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt μ * (gridStep B N / 2) :=
      mul_le_mul_of_nonneg_left hg' (Real.sqrt_nonneg _)
    _ = _ := by ring

private theorem normalBinMass_eq {B : ℝ} (hB : 0 < B) (hN : 0 < N) (j : ℕ) :
    normalBinMass B N j = standardGaussian.real (Ioc (gridEdge B N j) (gridEdge B N (j + 1))) := by
  let : IsProbabilityMeasure standardGaussian := by unfold standardGaussian; infer_instance
  have hstep : 0 < gridStep B N := by unfold gridStep; positivity
  have hmono : gridEdge B N j ≤ gridEdge B N (j + 1) := by
    unfold gridEdge
    gcongr
    omega
  have he := (cdf standardGaussian).measure_Ioc (gridEdge B N j) (gridEdge B N (j + 1))
  rw [ProbabilityTheory.measure_cdf] at he
  rw [measureReal_def, he,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((monotone_cdf standardGaussian) hmono))]
  rfl

private theorem gaussianBox_mass {B : ℝ} (hB : 0 < B) (hN : 0 < N)
    (t : Fin q → Fin N) :
    (Measure.pi (fun _ : Fin q => standardGaussian)).real (gaussianBox B t) =
      ∏ i, normalBinMass B N (t i).val := by
  let : IsProbabilityMeasure standardGaussian := by unfold standardGaussian; infer_instance
  unfold gaussianBox
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp_rw [normalBinMass_eq hB hN, measureReal_def]

/-- Lemma 2, for the stated grid and Gaussian softmax law. The product boxes
are represented by half-open intervals so that each input belongs to at most
one box; their masses are the stated differences of Gaussian CDF values. -/
theorem gaussian_box_lower_bound (d q N : ℕ) (_hd : 3 ≤ d) (_hq : 2 ≤ q)
    (hN : 0 < N) (K₀ B : ℝ) (_hK : 0 < K₀) (hB : 0 < B) :
    let μ := K₀ * (q : ℝ) ^ (d - 1) / (d - 1 : ℕ)
    let δ := gridStep B N * Real.sqrt μ
    (∑ t : Fin q → Fin N, (∏ i, normalBinMass B N (t i).val) *
      boxEntropy (gaussianLogits μ (fun i => gridMidpoint B N (t i).val)) δ) ≤
      gaussianEntropy q μ := by
  classical
  intro μ δ
  let : IsProbabilityMeasure standardGaussian := by unfold standardGaussian; infer_instance
  let ν := Measure.pi (fun _ : Fin q => standardGaussian)
  let f (g : Fin q → ℝ) := softmaxEntropy (gaussianLogits μ g)
  let cost (t : Fin q → Fin N) :=
    boxEntropy (gaussianLogits μ (fun i => gridMidpoint B N (t i).val)) δ
  let term (t : Fin q → Fin N) := (gaussianBox B t).indicator (fun _ => cost t)
  have hf : Integrable f ν := by
    apply Integrable.mono' (integrable_const (q : ℝ))
      (continuous_gaussianEntropyIntegrand q μ).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (softmaxEntropy_nonneg _)]
      exact softmaxEntropy_le_card _
  have ht (t : Fin q → Fin N) : Integrable (term t) ν :=
    (integrable_const _).indicator (measurableSet_gaussianBox B t)
  have hpoint (g : Fin q → ℝ) : (∑ t, term t g) ≤ f g := by
    by_cases hx : ∃ t : Fin q → Fin N, g ∈ gaussianBox B t
    · obtain ⟨t, hgt⟩ := hx
      rw [Finset.sum_eq_single t]
      · change (gaussianBox B t).indicator (fun _ => cost t) g ≤ f g
        rw [Set.indicator_of_mem hgt]
        exact boxEntropy_le _ _ δ (gaussianBox_logit_close hgt)
      · intro t' _ hne
        have hg' : g ∉ gaussianBox B t' := fun ht' =>
          Set.disjoint_left.mp (pairwiseDisjoint_gaussianBox hB hN hne) ht' hgt
        exact Set.indicator_of_notMem hg' _
      · simp
    · push Not at hx
      have hz : ∀ t, term t g = 0 := fun t => Set.indicator_of_notMem (hx t) _
      simp only [hz, Finset.sum_const_zero]
      exact softmaxEntropy_nonneg _
  have hi := integral_mono (integrable_finsetSum Finset.univ (fun t _ => ht t)) hf hpoint
  rw [integral_finsetSum _ (fun t _ => ht t)] at hi
  change _ ≤ ∫ g, f g ∂ν
  refine le_trans (le_of_eq ?_) hi
  apply Finset.sum_congr rfl
  intro t _
  rw [show (∫ g, term t g ∂ν) = (∫ g in gaussianBox B t, cost t ∂ν) from
    integral_indicator (measurableSet_gaussianBox B t)]
  rw [setIntegral_const, smul_eq_mul, gaussianBox_mass hB hN]

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
