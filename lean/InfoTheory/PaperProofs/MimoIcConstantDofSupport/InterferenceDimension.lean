import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ExactDimension
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.EdgeParameters
import Mathlib.Analysis.SpecificLimits.Basic

/-! Quantized entropy of vector digit series in Proposition 2. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Filter MeasureTheory Finset
open scoped Topology Classical

variable {α : Type} [Fintype α] {n : ℕ} {ρ : ℝ}

def digitSeries (ρ : ℝ) (d : α → Fin n → ℝ) (w : ℕ → α) (i : Fin n) :=
  ∑' q : ℕ, ρ ^ q * d (w q) i

theorem digit_series_summable (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (d : α → Fin n → ℝ)
    (w : ℕ → α) (i : Fin n) :
    Summable (fun q : ℕ => ρ ^ q * d (w q) i) ∧
      |digitSeries ρ d w i| ≤ (1-ρ)⁻¹ * ‖d‖ := by
  have hs := (summable_geometric_of_lt_one hr.1.le hr.2).mul_right ‖d‖
  have hb (q : ℕ) : ‖ρ ^ q * d (w q) i‖ ≤ ρ ^ q * ‖d‖ := by
    rw [norm_mul,Real.norm_of_nonneg (pow_nonneg hr.1.le _)]
    exact mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (d (w q)) i).trans (norm_le_pi_norm d _)) (pow_nonneg hr.1.le _)
  refine ⟨.of_norm_bounded hs hb,?_⟩
  rw [← tsum_geometric_of_lt_one hr.1.le hr.2, ← tsum_mul_right]
  have ht := Summable.of_nonneg_of_le (fun q => norm_nonneg _) hb hs
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum hb hs)

theorem digit_series_prefix (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (d : α → Fin n → ℝ)
    (w : ℕ → α) (k : ℕ) (i : Fin n) :
    (1 / ρ)^k * digitSeries ρ d w i =
      (1 / ρ)^k * (∑ q ∈ range k, ρ ^ q * d (w q) i) + digitSeries ρ d (fun q => w (q+k)) i := by
  have hs := (digit_series_summable hr d w i).1
  unfold digitSeries
  rw [← hs.sum_add_tsum_nat_add k,mul_add,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro q
  rw [pow_add,one_div,inv_pow]
  have hn := hr.1.ne'
  field_simp

theorem compact_digit_support {μ : Measure (Fin n → ℝ)}
    (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (d : α → Fin n → ℝ)
    (h : ∀ᵐ x ∂μ, ∃ w : ℕ → α, x = digitSeries ρ d w) :
    IsCompact μ.support := by
  apply (isCompact_closedBall (0 : Fin n → ℝ) ((1-ρ)⁻¹ * ‖d‖)).of_isClosed_subset
    Measure.isClosed_support
  apply Measure.support_subset_of_isClosed Metric.isClosed_closedBall
  filter_upwards [h] with x hx
  obtain ⟨w,rfl⟩ := hx
  rw [Metric.mem_closedBall,dist_zero_right]
  have hpos := sub_pos.mpr hr.2
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (digit_series_summable hr d w i).2


theorem digit_series_cell_count (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (d : α → Fin n → ℝ) :
    ∃ B : ℕ, 0 < B ∧ ∀ k : ℕ, ∃ s : Finset (Fin n → ℤ),
      (∀ w, latticeFloor ((1/ρ)^k) (digitSeries ρ d w) ∈ s) ∧
      s.card ≤ (Fintype.card α)^k * B := by
  let R := (1-ρ)⁻¹ * ‖d‖
  let L := ⌈R+1⌉₊
  let I := Finset.Icc (-(L:ℤ)) (L:ℤ)
  have hi : I.Nonempty := ⟨0,Finset.mem_Icc.mpr (by omega)⟩
  refine ⟨I.card^n,pow_pos (card_pos.mpr hi) _,?_⟩
  intro k
  let partialSum (p : Fin k → α) (i : Fin n) :=
    (1/ρ)^k * ∑ q : Fin k, ρ ^ q.val * d (p q) i
  let cells (z : (Fin k → α) × (Fin n → ↥I)) (i : Fin n) :=
    ⌊partialSum z.1 i⌋ + (z.2 i).val
  refine ⟨univ.image cells,?_,Finset.card_image_le.trans (by simp)⟩
  intro w
  let p (q : Fin k) := w q.val
  let x := latticeFloor ((1/ρ)^k) (digitSeries ρ d w)
  have hm (i : Fin n) : x i - ⌊partialSum p i⌋ ∈ I := by
    let y := (1/ρ)^k * digitSeries ρ d w i
    have he : y = partialSum p i + digitSeries ρ d (fun q => w (q+k)) i := by
      unfold y partialSum p
      rw [digit_series_prefix hr d w k i,← Fin.sum_univ_eq_sum_range (fun q => ρ^q * d (w q) i)]
    have hh : |digitSeries ρ d (fun q => w (q+k)) i| ≤ R :=
      (digit_series_summable hr d _ i).2
    obtain ⟨hl,hu⟩ := abs_le.mp hh
    have hL : R+1 ≤ (L:ℝ) := Nat.le_ceil _
    have hy : -(L:ℝ) ≤ (⌊y⌋:ℝ) - (⌊partialSum p i⌋:ℝ) ∧
        (⌊y⌋:ℝ) - (⌊partialSum p i⌋:ℝ) ≤ (L:ℝ) := by
      constructor <;> linarith only [hl,hu,he,hL,Int.floor_le y,Int.lt_floor_add_one y,
        Int.floor_le (partialSum p i),Int.lt_floor_add_one (partialSum p i)]
    apply mem_Icc.mpr
    change -(L:ℤ) ≤ ⌊y⌋ - ⌊partialSum p i⌋ ∧ ⌊y⌋ - ⌊partialSum p i⌋ ≤ (L:ℤ)
    exact_mod_cast hy
  refine mem_image.mpr ⟨(p,fun i => ⟨_,hm i⟩),mem_univ _,?_⟩
  funext i
  change ⌊partialSum p i⌋ + (x i - ⌊partialSum p i⌋) = x i
  omega


theorem digit_series_entropy {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (d : α → Fin n → ℝ)
    (h : ∀ᵐ x ∂μ, ∃ w : ℕ → α, x = digitSeries ρ d w) :
    ∃ C : ℝ, ∀ k : ℕ, floorQuantizedEntropy ((1/ρ)^k) μ ≤
      k * Real.log (Fintype.card α) + C := by
  obtain ⟨B,hB,hc⟩ := digit_series_cell_count hr d
  refine ⟨Real.log 2 + Real.log B,fun k => ?_⟩
  obtain ⟨s,hs,hcard⟩ := hc k
  have ha : ∀ᵐ x ∂μ, latticeFloor ((1/ρ)^k) x ∈ s := by
    filter_upwards [h] with x hx
    obtain ⟨w,rfl⟩ := hx
    exact hs w
  obtain ⟨x,hx⟩ := ha.exists
  have hn : s.Nonempty := ⟨latticeFloor ((1/ρ)^k) x,hx⟩
  have hprob : μ (latticeFloor ((1/ρ)^k) ⁻¹' (s : Set (Fin n → ℤ))) = 1 := by
    apply Eq.trans _ (measure_univ (μ := μ))
    apply measure_congr
    filter_upwards [ha] with y hy
    exact iff_of_true hy (Set.mem_univ y)
  have hh := floorQuantizedEntropy_partition_upper μ _ ha (Finset.Subset.refl _) hn
  have hl := Real.log_le_log (show 0 < (s.card : ℝ) by exact_mod_cast hn.card_pos)
    (show (s.card:ℝ) ≤ (Fintype.card α:ℝ)^k * B by exact_mod_cast hcard)
  have hα : 0 < Fintype.card α := by
    obtain ⟨_,w,_⟩ := h.exists
    exact Fintype.card_pos_iff.mpr ⟨w 0⟩
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hl
  simp only [hprob,ENNReal.toReal_one,sub_self,zero_mul,add_zero] at hh
  linarith

/-- The upper dimension bound for the realified interference in Case E.
The proof only needs an almost sure digit expansion and exact dimensionality. -/
theorem digit_series_dimension {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] {β : ℝ}
    (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (d : α → Fin n → ℝ)
    (h : ∀ᵐ x ∂μ, ∃ w : ℕ → α, x = digitSeries ρ d w)
    (hd : IsExactDimensional μ β) :
    β ≤ Real.log (Fintype.card α) / Real.log (1/ρ) := by
  obtain ⟨C,hC⟩ := digit_series_entropy hr d h
  have hρ : 1 < 1/ρ := (one_lt_div hr.1).mpr hr.2
  have hp := Real.log_pos hρ
  have ht := (floorQuantizedEntropy_tendsto_exactDimension μ (compact_digit_support hr d h) hd).comp
    (tendsto_pow_atTop_atTop_of_one_lt hρ)
  have hu := (tendsto_const_nhds (x := Real.log (Fintype.card α))).add
    (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [add_zero] at hu
  apply (le_div_iff₀ hp).mpr
  apply le_of_tendsto_of_tendsto (ht.mul_const (Real.log (1/ρ))) hu
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  change floorQuantizedEntropy ((1/ρ)^k) μ / Real.log ((1/ρ)^k) * Real.log (1/ρ) ≤ _
  rw [Real.log_pow]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  field_simp
  linarith only [hC k]


theorem interference_dimension_bound {v C Q p : ℕ}
    {μ : Measure (Fin (2*v) → ℝ)} [IsProbabilityMeasure μ] {β : ℝ}
    (hr : ρ ∈ Set.Ioo (0:ℝ) 1) (s : Finset ℝ) (hs : s.card ≤ (2*C*Q+1)^p)
    (h : ∀ᵐ x ∂μ, ∃ w : ℕ → Fin (2*v) → ↥s, ∀ i,
      x i = ∑' q : ℕ, ρ^q * (w q i).val)
    (hd : IsExactDimensional μ β) :
    β ≤ 2*(v:ℝ)*p*Real.log (2*(C:ℝ)*Q+1) / Real.log (1/ρ) := by
  let d (a : Fin (2*v) → ↥s) (i : Fin (2*v)) := (a i).val
  have he : ∀ᵐ x ∂μ, ∃ w, x = digitSeries ρ d w := by
    filter_upwards [h] with x hx
    obtain ⟨w,hw⟩ := hx
    exact ⟨w,funext hw⟩
  apply (digit_series_dimension hr d he hd).trans
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg ((one_lt_div hr.1).mpr hr.2).le)
  obtain ⟨_,w,_⟩ := he.exists
  have hn := Fintype.card_pos_iff.mpr (show Nonempty (Fin (2*v) → ↥s) from ⟨w 0⟩)
  have hc : Fintype.card (Fin (2*v) → ↥s) ≤ ((2*C*Q+1)^p)^(2*v) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_left hs _
  have hh := Real.log_le_log (show (0:ℝ) < Fintype.card (Fin (2*v) → ↥s) by exact_mod_cast hn)
    (Nat.cast_le.mpr hc)
  push_cast at hh
  rw [Real.log_pow,Real.log_pow] at hh
  push_cast at hh
  exact hh.trans_eq (by ring)


/-- The same alphabet works at every receiver. The law need not have
independent digits for the upper bound. -/
theorem edge_interference_slack {r : ℕ} (e : Fin r → ℝ) (n₀ v : ℕ)
    {u a θ ε : ℝ} (hu : 0 < u) (hθ : θ < 1)
    (hε : 0 < ε) (he : ε < θ)
    (h : ∀ A : Finset ℝ, ∀ [Nonempty ↥A], HochmanAnalytic ↥A) :
    ∃ (l Q : ℕ) (b : Module.Basis (Fin (gainDimension e l)) ℚ (gainSpan e l))
        (ρ t : ℝ), 2 ≤ Q ∧ (∀ i, (b i : ℝ) ∈ gainMonomials e l) ∧
      ρ ∈ Set.Ioo (0:ℝ) 1 ∧ θ - ε < t ∧ t < θ ∧
      lowerHausdorffDim (alphabetLaw (gainDigits b Q) ρ) = ENNReal.ofReal t ∧
      ∀ (μ : Measure (Fin (2*v) → ℝ)) [IsProbabilityMeasure μ] (β : ℝ),
        (∀ᵐ x ∂μ, ∃ w : ℕ → Fin (2*v) → ↥(signedGainDigitSums e b n₀ Q),
          ∀ i, x i = ∑' q : ℕ, ρ^q * (w q i).val) →
        IsExactDimensional μ β → 2*a + 2*u*t + β < 2*(a + θ*(u+v)) := by
  obtain ⟨l,Q,C,b,ρ,t,hQ,hb,hc,hr,ht,ht',_,hd,hs⟩ :=
    edge_parameters (a := a) e n₀ hu (Nat.cast_nonneg v) hθ hε he h
  refine ⟨l,Q,b,ρ,t,hQ,hb,hr,ht,ht',hd,?_⟩
  intro μ _ β hw hβ
  exact hs β (interference_dimension_bound hr _ hc hw hβ)


run_cmd do
  for result in #[``digit_series_summable, ``digit_series_prefix, ``compact_digit_support, ``digit_series_cell_count, ``digit_series_entropy, ``digit_series_dimension, ``interference_dimension_bound, ``edge_interference_slack] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
