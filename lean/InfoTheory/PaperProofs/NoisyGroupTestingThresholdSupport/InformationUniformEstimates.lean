import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.ReferenceInformationDensity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Uniform test expectations and support-count estimates for the global converse. -/

open Set MeasureTheory Filter
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- The actual empty-pool probability equals the manuscript's falling product. -/
theorem rowAvoidProbability_eq_emptyPool {n k : ℕ} (hk : k ≤ n) (R : Finset (Fin n)) :
    rowAvoidProbability k R = emptyPoolProbability n k R.card := by
  let r := R.card
  have hr : r ≤ n := by simpa [r] using R.card_le_univ
  rw [rowAvoidProbability, completionSample_avoids, Finset.card_sdiff_of_subset (Finset.subset_univ R),
    Finset.card_univ, Fintype.card_fin]
  change ((n-r).choose k : ℝ)/(n.choose k : ℝ) = emptyPoolProbability n k r
  by_cases h : k ≤ n-r
  · have hfact (l : ℕ) :
        (l.descFactorial k : ℝ) = (k.factorial : ℝ)*(l.choose k : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose l k
    have hnchoose : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
    have hfac : 0 < (k.factorial : ℝ) := by positivity
    calc
      _ = ((n-r).descFactorial k : ℝ)/(n.descFactorial k : ℝ) := by rw [hfact,hfact]; field_simp
      _ = ∏ j ∈ Finset.range k, ((n-r-j : ℕ) : ℝ)/((n-j : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
          Nat.cast_prod, Nat.cast_prod, Finset.prod_div_distrib]
      _ = _ := by
        unfold emptyPoolProbability
        apply Finset.prod_congr rfl
        intro j hj
        have hjk := Finset.mem_range.mp hj
        have hjlt : (j : ℝ) < n := by exact_mod_cast hjk.trans_le hk
        rw [Nat.cast_sub (hjk.le.trans h), Nat.cast_sub hr, Nat.cast_sub (hjk.le.trans hk)]
        field_simp [(sub_pos.mpr hjlt).ne']
        ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Nat.cast_zero, zero_div]
    symm
    unfold emptyPoolProbability
    apply Finset.prod_eq_zero (Finset.mem_range.mpr (lt_of_not_ge h))
    have hnr : (0 : ℝ) < r := by
      have hr' : 0 < r := by omega
      exact_mod_cast hr'
    rw [Nat.cast_sub hr]
    have hdiff : (n : ℝ)-((n : ℝ)-r) = r := by ring
    rw [hdiff, div_self hnr.ne', sub_self]

private theorem binaryEntropy_continuous : Continuous binaryEntropy := by
  have h : Continuous (fun x : ℝ => 1-x) := continuous_const.sub continuous_id
  convert Real.continuous_mul_log.neg.sub (Real.continuous_mul_log.comp h) using 1
  funext x
  simp [binaryEntropy]

/-- Uniform approximation of the actual expected row information by (I(x))
throughout the paper's trimmed row-size range. -/
theorem uniformTestInformation_mean {θ p : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Finset (Fin n),
      let k := ⌊(n : ℝ)^θ⌋₊
      ((R.card : ℝ) ≤ 4*n*Real.log n/k) →
      |binaryEntropy (testReferenceZero k p R)-binaryEntropy p -
        rowInformation p (normalizedPool n k R.card)| < ε := by
  have hcont := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc p (1-p)) binaryEntropy_continuous.continuousOn
  obtain ⟨δ,hδ,hU⟩ := Metric.uniformContinuousOn_iff.mp hcont ε hε
  have hβ : (0 : ℝ) < 1-2*p := by linarith [hp.2]
  have hβ' : (1-2*p) ≤ 1 := by linarith [hp.1]
  filter_upwards [uniformEmptyPoolProbability θ hθ.1 hθ.2 δ hδ, eventually_ge_atTop (1 : ℕ)] with
    n hn hn₁ R k hR
  have hk : k ≤ n := by
    apply Nat.floor_le_of_le
    have h : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h hθ.2.le
  let u := testReferenceZero k p R
  let x := normalizedPool n k R.card
  let v := p+(1-2*p)*Real.exp (-x)
  have hu : u ∈ Icc p (1-p) := testReferenceZero_range hk hp R
  have hx : 0 ≤ x := by dsimp [x, normalizedPool]; positivity
  have hv₀ : 0 ≤ Real.exp (-x) := Real.exp_nonneg _
  have hv₁ : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have hv : v ∈ Icc p (1-p) := by
    dsimp [v]
    exact ⟨by linarith [mul_nonneg hβ.le hv₀], by linarith [mul_le_mul_of_nonneg_left hv₁ hβ.le]⟩
  have hd : dist u v < δ := by
    rw [Real.dist_eq]
    have heq : u-v = (1-2*p)*(emptyPoolProbability n k R.card-Real.exp (-x)) := by
      dsimp [u,v,testReferenceZero]
      rw [rowAvoidProbability_eq_emptyPool hk]
      ring
    rw [heq, abs_mul, abs_of_nonneg hβ.le]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hβ')
    exact hn R.card hR
  have he := hU u hu v hv hd
  rw [Real.dist_eq] at he
  change |binaryEntropy u - binaryEntropy p - (binaryEntropy v - binaryEntropy p)| < ε
  rw [show binaryEntropy u-binaryEntropy p-(binaryEntropy v-binaryEntropy p) =
    binaryEntropy u-binaryEntropy v by ring]
  exact he

/-- A bound on the revealed-bit entropy at sparsity (k/n). -/
theorem revealedEntropy_le {n k : ℕ} (hk₀ : 0 < k) (hk : k < n) (hL : 1 ≤ Real.log n) :
    binaryEntropy ((k : ℝ)/n) ≤ 2*((k : ℝ)/n)*Real.log n := by
  let q := (k : ℝ)/n
  have hn : (0 : ℝ) < n := by exact_mod_cast (hk₀.trans hk)
  have hq : q ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by exact_mod_cast hk₀) hn, (div_lt_one hn).mpr (by exact_mod_cast hk)⟩
  have hq' : (1 : ℝ)/n ≤ q := div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hk₀) hn.le
  have hlog : -Real.log q ≤ Real.log n := by
    have hl := Real.log_le_log (div_pos one_pos hn) hq'
    rw [Real.log_div one_ne_zero hn.ne', Real.log_one, zero_sub] at hl
    linarith
  have hlog' : -(1-q)*Real.log (1-q) ≤ q := by
    have hp := sub_pos.mpr hq.2
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at he
    have hh := mul_le_mul_of_nonneg_left he hp.le
    have hx : (1-q)*((1-q)⁻¹-1) = q := by field_simp [hp.ne']; ring
    rw [hx] at hh
    linarith
  change -q * Real.log q - (1-q) * Real.log (1-q) ≤ 2*q*Real.log n
  have h₁ := mul_le_mul_of_nonneg_left hlog hq.1.le
  have h₂ := mul_le_mul_of_nonneg_left hL hq.1.le
  nlinarith only [h₁,h₂,hlog']

/-- A sharp enough lower bound on the support count, using its exact
descending factorial product. -/
theorem supportCount_pow_le_choose {n k : ℕ} (hk₀ : 0 < k) (hk : k ≤ n) :
    ((n : ℝ)/k)^k ≤ (n.choose k : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk₀
  have hNk : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hfact (l : ℕ) :
      (l.descFactorial k : ℝ) = (k.factorial : ℝ)*(l.choose k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose l k
  have hfac : 0 < (k.factorial : ℝ) := by positivity
  calc
    _ = ∏ _j ∈ Finset.range k, ((n : ℝ)/k) := by simp [div_pow]
    _ ≤ ∏ j ∈ Finset.range k, ((n-j : ℕ) : ℝ)/((k-j : ℕ) : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro j hj
      have hjt := Finset.mem_range.mp hj
      have hj' : (j : ℝ) < k := by exact_mod_cast hjt
      rw [Nat.cast_sub (hjt.le.trans hk), Nat.cast_sub hjt.le]
      apply (div_le_div_iff₀ hk' (sub_pos.mpr hj')).mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hNk)]
    _ = (n.descFactorial k : ℝ)/(k.descFactorial k : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
        Nat.cast_prod, Finset.prod_div_distrib]
    _ = _ := by rw [hfact,hfact,Nat.choose_self,Nat.cast_one,mul_one]; field_simp

/-- For the paper's floor sparsity, the exact log support count is at least
((1-	heta) klog n). -/
theorem logSupportCount_lower {θ : ℝ} {n : ℕ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hn : 1 ≤ n) :
    let k := ⌊(n : ℝ)^θ⌋₊
    (1-θ)*k*Real.log n ≤ Real.log (n.choose k : ℝ) := by
  intro k
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk₀ : 0 < k := Nat.floor_pos.mpr (Real.one_le_rpow hn₁ hθ.1.le)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk₀
  have hkp : (k : ℝ) ≤ (n : ℝ)^θ := Nat.floor_le (by positivity)
  have hk : k ≤ n := by
    apply Nat.floor_le_of_le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁ hθ.2.le
  have hlog := Real.log_le_log (pow_pos (div_pos hn₀ hkpos) k) (supportCount_pow_le_choose hk₀ hk)
  rw [Real.log_pow, Real.log_div hn₀.ne' hkpos.ne'] at hlog
  have hy := Real.log_le_log hkpos hkp
  rw [Real.log_rpow hn₀] at hy
  calc
    _ ≤ (k : ℝ)*(Real.log n-Real.log k) := by nlinarith [mul_le_mul_of_nonneg_left hy hkpos.le]
    _ ≤ _ := hlog

open Lean in
run_cmd do
  for decl in #[``rowAvoidProbability_eq_emptyPool, ``uniformTestInformation_mean,
      ``revealedEntropy_le, ``supportCount_pow_le_choose, ``logSupportCount_lower] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
