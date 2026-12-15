import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Input truncation and the toward-zero finite mesh from Lemma 3. -/

open MeasureTheory Set
open scoped ENNReal

namespace InfoTheory.PaperProofs.FadingBcStochasticOrders

/-- Replace an outlying input by zero. -/
noncomputable def fadingTruncate (L : ℝ) (x : ℂ) : ℂ :=
  if ‖x‖ ≤ L then x else 0

theorem fadingTruncate_measurable (L : ℝ) : Measurable (fadingTruncate L) := by
  unfold fadingTruncate
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_id measurable_const

theorem fadingTruncate_norm_le {L : ℝ} (hL : 0 ≤ L) (x : ℂ) :
    ‖fadingTruncate L x‖ ≤ min L ‖x‖ := by
  unfold fadingTruncate
  split_ifs with h <;> simp [h, hL, le_min_iff, norm_nonneg]

/-- The true power-outage probability of the input truncation in Lemma 3. -/
theorem fadingTruncate_tail_le (ν : Measure ℂ) [IsProbabilityMeasure ν]
    {L P : ℝ} (hL : 0 < L) (hν : Integrable (fun x : ℂ => ‖x‖ ^ 2) ν)
    (hP : (∫ x, ‖x‖ ^ 2 ∂ν) ≤ P) :
    ν {x | L < ‖x‖} ≤ ENNReal.ofReal (P/L^2) := by
  have hmeas : Measurable (fun x : ℂ => ENNReal.ofReal (‖x‖ ^ 2)) := by fun_prop
  have hthresh : ENNReal.ofReal (L^2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hL)).ne'
  calc
    _ ≤ ν {x | ENNReal.ofReal (L^2) ≤ ENNReal.ofReal (‖x‖ ^ 2)} := by
      apply measure_mono
      intro x hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hL.le (le_of_lt hx) 2)
    _ ≤ (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂ν) / ENNReal.ofReal (L^2) :=
      meas_ge_le_lintegral_div hmeas.aemeasurable hthresh ENNReal.ofReal_ne_top
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hν (.of_forall fun x => sq_nonneg _),
        ← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hL)]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hP (sq_nonneg _))

/-- Integer mesh index obtained by rounding the magnitude down and restoring
the sign. This rounds negative as well as positive coordinates toward zero. -/
noncomputable def fadingMeshIndex (d r : ℝ) : ℤ :=
  if 0 ≤ r then (⌊|r| / d⌋₊ : ℤ) else -(⌊|r| / d⌋₊ : ℤ)

theorem fadingMeshIndex_measurable (d : ℝ) : Measurable (fadingMeshIndex d) := by
  have hdiv : Measurable (fun r : ℝ => |r|/d) := by fun_prop
  have h : Measurable (fun r : ℝ => (⌊|r|/d⌋₊ : ℤ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℤ))).comp hdiv.nat_floor
  exact Measurable.ite measurableSet_Ici h h.neg

private theorem fadingMeshIndex_bounds {d r : ℝ} (hd : 0 < d) :
    |d*(fadingMeshIndex d r : ℝ)| ≤ |r| ∧ |r-d*(fadingMeshIndex d r : ℝ)| < d := by
  let n := ⌊|r|/d⌋₊
  let a := d*(n : ℝ)
  have hn : (n : ℝ) ≤ |r|/d := Nat.floor_le (div_nonneg (abs_nonneg _) hd.le)
  have hlt : |r|/d < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hale : a ≤ |r| := by
    simpa only [a, mul_comm] using (le_div_iff₀ hd).mp hn
  have hast : |r|-a < d := by
    have h := (div_lt_iff₀ hd).mp hlt
    dsimp [a]
    linarith only [h]
  by_cases hr : 0 ≤ r
  · simp only [fadingMeshIndex, ite_eq_left hr, Int.cast_natCast]
    change |a| ≤ |r| ∧ |r-a| < d
    rw [abs_of_nonneg hr] at hale hast ⊢
    rw [abs_of_nonneg ha]
    exact ⟨hale, by rwa [abs_of_nonneg (sub_nonneg.mpr hale)]⟩
  · simp only [fadingMeshIndex, ite_eq_right hr, Int.cast_neg, Int.cast_natCast, mul_neg]
    change |-a| ≤ |r| ∧ |r - -a| < d
    rw [abs_of_nonpos (le_of_not_ge hr)] at hale hast ⊢
    rw [abs_neg, abs_of_nonneg ha, sub_neg_eq_add, abs_of_nonpos (by linarith only [hale])]
    exact ⟨hale, by linarith only [hast]⟩

/-- The complex mesh with step `η/2` prescribed in Lemma 3. -/
noncomputable def fadingMeshRound (η : ℝ) (x : ℂ) : ℂ :=
  Complex.mk ((η/2)*(fadingMeshIndex (η/2) x.re : ℝ))
    ((η/2)*(fadingMeshIndex (η/2) x.im : ℝ))

theorem fadingMeshRound_measurable (η : ℝ) : Measurable (fadingMeshRound η) := by
  unfold fadingMeshRound
  have hr := ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp
    ((fadingMeshIndex_measurable (η/2)).comp Complex.measurable_re)).const_mul (η/2)
  have hi := ((measurable_of_countable (fun i : ℤ => (i : ℝ))).comp
    ((fadingMeshIndex_measurable (η/2)).comp Complex.measurable_im)).const_mul (η/2)
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp (hr.prodMk hi)

/-- Rounding toward zero does not raise the norm, and the displacement is
bounded by the printed `η/√2` constant, including near the grid boundary. -/
theorem fadingMeshRound_norm_bounds {η : ℝ} (hη : 0 < η) (x : ℂ) :
    ‖fadingMeshRound η x‖ ≤ ‖x‖ ∧ ‖x - fadingMeshRound η x‖ ≤ η / Real.sqrt 2 := by
  have hd : 0 < η/2 := by positivity
  have ⟨hre, hdre⟩ := fadingMeshIndex_bounds (r := x.re) hd
  have ⟨him, hdim⟩ := fadingMeshIndex_bounds (r := x.im) hd
  let z := fadingMeshRound η x
  have h₁ : z.re^2 ≤ x.re^2 := (sq_le_sq).mpr hre
  have h₂ : z.im^2 ≤ x.im^2 := (sq_le_sq).mpr him
  have h₃ : (x.re-z.re)^2 ≤ (η/2)^2 := (sq_le_sq).mpr
    (hdre.le.trans_eq (abs_of_nonneg hd.le).symm)
  have h₄ : (x.im-z.im)^2 ≤ (η/2)^2 := (sq_le_sq).mpr
    (hdim.le.trans_eq (abs_of_nonneg hd.le).symm)
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg x)
    change ‖z‖^2 ≤ ‖x‖^2
    simp only [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [h₁, h₂]
  · apply le_of_sq_le_sq _ (by positivity)
    change ‖x-z‖^2 ≤ (η/Real.sqrt 2)^2
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      div_pow, Real.sq_sqrt (by norm_num)]
    nlinarith only [h₃, h₄]

/-- A finite list of candidate mesh points in the disk. -/
noncomputable def fadingMeshAlphabet (η L : ℝ) : Finset ℂ := by
  classical
  let d := η/2
  let M := (⌊L/d⌋₊ : ℤ)
  exact (Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).image
    (fun i : ℤ × ℤ => Complex.mk (d*i.1) (d*i.2)) |>.filter (fun x => ‖x‖ ≤ L)

theorem fadingMeshRound_mem_alphabet {η L : ℝ} (hη : 0 < η) {x : ℂ} (hx : ‖x‖ ≤ L) :
    fadingMeshRound η x ∈ fadingMeshAlphabet η L := by
  classical
  let d := η/2
  let M := (⌊L/d⌋₊ : ℤ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hInt (r : ℝ) (hr : |r| ≤ L) : fadingMeshIndex d r ∈ Finset.Icc (-M) M := by
    have h : (⌊|r|/d⌋₊ : ℤ) ≤ M := by
      change (⌊|r|/d⌋₊ : ℤ) ≤ (⌊L/d⌋₊ : ℤ)
      exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right hr hd.le)
    have hn : (0 : ℤ) ≤ ⌊|r|/d⌋₊ := by positivity
    have hM : 0 ≤ M := by dsimp [M]; positivity
    unfold fadingMeshIndex
    simp only [Finset.mem_Icc]
    split_ifs <;> constructor <;> omega
  unfold fadingMeshAlphabet
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_image.mpr ⟨(fadingMeshIndex d x.re, fadingMeshIndex d x.im), ?_, rfl⟩,
    (fadingMeshRound_norm_bounds hη x).1.trans hx⟩
  exact Finset.mem_product.mpr ⟨hInt _ (Complex.abs_re_le_norm x |>.trans hx),
    hInt _ (Complex.abs_im_le_norm x |>.trans hx)⟩

/-- The law obtained by the prescribed clipping and mesh quantization is
supported by the finite disk alphabet and preserves the same mean power cap. -/
theorem fadingMeshRound_truncate_law (ν : Measure ℂ) {η L P : ℝ}
    (hη : 0 < η) (hL : 0 ≤ L) (hν : Integrable (fun x : ℂ => ‖x‖ ^ 2) ν)
    (hP : (∫ x, ‖x‖ ^ 2 ∂ν) ≤ P) :
    let Q := ν.map (fadingMeshRound η ∘ fadingTruncate L)
    (∀ᵐ x ∂Q, x ∈ fadingMeshAlphabet η L) ∧
      Integrable (fun x : ℂ => ‖x‖ ^ 2) Q ∧ (∫ x, ‖x‖ ^ 2 ∂Q) ≤ P := by
  intro Q
  let f := fadingMeshRound η ∘ fadingTruncate L
  have hf : Measurable f := (fadingMeshRound_measurable η).comp (fadingTruncate_measurable L)
  have hmem (x : ℂ) : f x ∈ fadingMeshAlphabet η L :=
    fadingMeshRound_mem_alphabet hη ((fadingTruncate_norm_le hL x).trans (min_le_left _ _))
  have hnorm (x : ℂ) : ‖f x‖ ≤ ‖x‖ := (fadingMeshRound_norm_bounds hη _).1.trans
    ((fadingTruncate_norm_le hL x).trans (min_le_right _ _))
  have hsq (x : ℂ) : ‖f x‖ ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm x) _
  have hm : Measurable (fun x : ℂ => ‖x‖ ^ 2) := by fun_prop
  have hin : Integrable (fun x => ‖f x‖ ^ 2) ν := hν.mono'
    (hm.comp hf).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hsq x)
  refine ⟨(ae_map_iff hf.aemeasurable (fadingMeshAlphabet η L).measurableSet).mpr
    (.of_forall hmem), (integrable_map_measure hm.aestronglyMeasurable hf.aemeasurable).mpr hin, ?_⟩
  change (∫ x, ‖x‖ ^ 2 ∂ν.map f) ≤ P
  rw [integral_map hf.aemeasurable hm.aestronglyMeasurable]
  exact (integral_mono hin hν hsq).trans hP

theorem fadingMeshRound_distance_lt {η : ℝ} (hη : 0 < η) (x : ℂ) :
    ‖x - fadingMeshRound η x‖ < η := by
  apply (fadingMeshRound_norm_bounds hη x).2.trans_lt
  exact (div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))).mpr
    ((lt_mul_iff_one_lt_right hη).mpr (Real.one_lt_sqrt_two))

open Lean in
run_cmd do
  for result in #[``fadingTruncate_measurable, ``fadingTruncate_norm_le, ``fadingTruncate_tail_le,
      ``fadingMeshRound_measurable, ``fadingMeshRound_norm_bounds, ``fadingMeshRound_mem_alphabet,
      ``fadingMeshRound_distance_lt, ``fadingMeshRound_truncate_law] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.FadingBcStochasticOrders
