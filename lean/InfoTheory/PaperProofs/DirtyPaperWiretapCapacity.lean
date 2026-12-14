import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Benchmark
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.Comparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Piecewise
import Mathlib.Tactic

/-! Scalar optimization for the degraded Gaussian dirty-paper wiretap channel. -/

open Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- Feasible raw second moments of the signal plus state. -/
def feasible (P Q : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.sqrt p.1 ∧
    p.1 + Q - 2 * p.2 * Real.sqrt Q ≤ P}

/-- The possible first coordinates of the feasible moment pairs. -/
noncomputable def momentInterval (P Q : ℝ) : Set ℝ :=
  Icc (max (Real.sqrt Q - Real.sqrt P) 0 ^ 2) ((Real.sqrt Q + Real.sqrt P) ^ 2)

/-- The least feasible correlation for a fixed signal-plus-state power. -/
noncomputable def minCorrelation (P Q v : ℝ) : ℝ :=
  max (v + Q - P) 0 / (2 * Real.sqrt Q)

noncomputable def residual (p : ℝ × ℝ) : ℝ := p.1 - p.2 ^ 2
noncomputable def tradeoff (B : ℝ) (p : ℝ × ℝ) : ℝ := p.2 * Real.sqrt (p.1 + B) - p.1
noncomputable def penalty (B : ℝ) (p : ℝ × ℝ) : ℝ :=
  (max (tradeoff B p) 0) ^ 2 / (B - 2 * tradeoff B p)

noncomputable def gaussianRate (A u : ℝ) : ℝ := Real.log (1 + u / A) / 2
noncomputable def wiretapRate (A B u : ℝ) : ℝ := gaussianRate A u - gaussianRate B u

/-- The two-branch optimization objective in nats per use. -/
noncomputable def phi (A B : ℝ) (p : ℝ × ℝ) : ℝ :=
  if tradeoff B p ≤ A then wiretapRate A B p.1 - wiretapRate A B (penalty B p)
  else gaussianRate A (residual p)

variable {A B P Q : ℝ}

theorem feasible_iff (hP : 0 ≤ P) (hQ : 0 < Q) {v k : ℝ} :
    (v, k) ∈ feasible P Q ↔ v ∈ momentInterval P Q ∧
      minCorrelation P Q v ≤ k ∧ k ≤ Real.sqrt v := by
  have hsqQ := Real.sq_sqrt hQ.le
  have hsqP := Real.sq_sqrt hP
  have hp := Real.sqrt_nonneg P
  have hq := Real.sqrt_pos.2 hQ
  have hden : 0 < 2 * Real.sqrt Q := by positivity
  constructor
  · rintro ⟨hv, hk, hkv, hpow⟩
    have hs := Real.sq_sqrt hv
    have hx := Real.sqrt_nonneg v
    have hmul := mul_le_mul_of_nonneg_right hkv hq.le
    have hz : (Real.sqrt v - Real.sqrt Q)^2 ≤ (Real.sqrt P)^2 := by nlinarith
    have hlo : Real.sqrt Q - Real.sqrt P ≤ Real.sqrt v := by
      by_contra! h
      have h' : Real.sqrt P < Real.sqrt Q - Real.sqrt v := by linarith
      nlinarith [sq_lt_sq' (by linarith : -(Real.sqrt Q - Real.sqrt v) < Real.sqrt P) h']
    have hhi : Real.sqrt v ≤ Real.sqrt Q + Real.sqrt P := by
      by_contra! h
      have h' : Real.sqrt P < Real.sqrt v - Real.sqrt Q := by linarith
      nlinarith [sq_lt_sq' (by linarith : -(Real.sqrt v - Real.sqrt Q) < Real.sqrt P) h']
    have hm : max (Real.sqrt Q - Real.sqrt P) 0 ≤ Real.sqrt v := max_le hlo hx
    change v ∈ Icc _ _ ∧ _ ∧ _
    refine ⟨⟨?_, ?_⟩, (div_le_iff₀ hden).2 (max_le ?_ ?_), hkv⟩
    · nlinarith [pow_le_pow_left₀ (le_max_right (Real.sqrt Q - Real.sqrt P) 0) hm 2]
    · nlinarith [pow_le_pow_left₀ hx hhi 2]
    · linarith
    · positivity
  · rintro ⟨⟨hlo, hhi⟩, hmin, hkv⟩
    have hv : 0 ≤ v := (sq_nonneg _).trans hlo
    have hk : 0 ≤ k := (div_nonneg (le_max_right _ _) hden.le).trans hmin
    have hpow := (div_le_iff₀ hden).1 hmin
    refine ⟨hv, hk, hkv, ?_⟩
    linarith [le_max_left (v + Q - P) 0]

theorem minCorrelation_feasible (hP : 0 ≤ P) (hQ : 0 < Q) {v : ℝ}
    (hv : v ∈ momentInterval P Q) :
    (v, minCorrelation P Q v) ∈ feasible P Q := by
  rcases hv with ⟨hlo, hhi⟩
  have hq := Real.sqrt_pos.2 hQ
  have hp := Real.sqrt_nonneg P
  have hsqQ := Real.sq_sqrt hQ.le
  have hsqP := Real.sq_sqrt hP
  have hv : 0 ≤ v := (sq_nonneg _).trans hlo
  have hsqv := Real.sq_sqrt hv
  have hlow : Real.sqrt Q - Real.sqrt P ≤ Real.sqrt v := by
    apply (le_max_left _ _).trans
    exact (sq_le_sq₀ (le_max_right _ _) (Real.sqrt_nonneg v)).1 (by rw [hsqv]; exact hlo)
  have hhigh : Real.sqrt v ≤ Real.sqrt Q + Real.sqrt P :=
    (sq_le_sq₀ (Real.sqrt_nonneg v) (by positivity)).1 (by rw [hsqv]; exact hhi)
  have hs : (Real.sqrt v - Real.sqrt Q)^2 ≤ (Real.sqrt P)^2 :=
    sq_le_sq' (by linarith) (by linarith)
  apply (feasible_iff hP hQ).2
  refine ⟨⟨hlo, hhi⟩, le_rfl, (div_le_iff₀ (by positivity)).2 (max_le ?_ ?_)⟩
  · nlinarith
  · positivity

theorem residual_nonneg {p : ℝ × ℝ} (hp : p ∈ feasible P Q) : 0 ≤ residual p := by
  rcases hp with ⟨hv, hk, hkv, -⟩
  unfold residual
  nlinarith [pow_le_pow_left₀ hk hkv 2, Real.sq_sqrt hv]

theorem denominator_pos {p : ℝ × ℝ} (hB : 0 < B) (hp : p ∈ feasible P Q) :
    0 < B - 2 * tradeoff B p := by
  have hres := residual_nonneg hp
  rcases hp with ⟨hv, -, hkv, -⟩
  have hroot : p.2 < Real.sqrt (p.1 + B) :=
    hkv.trans_lt (Real.sqrt_lt_sqrt hv (by linarith))
  have heq : B - 2 * tradeoff B p =
      (Real.sqrt (p.1 + B) - p.2)^2 + residual p := by
    unfold tradeoff residual
    nlinarith [Real.sq_sqrt (show 0 ≤ p.1 + B by positivity)]
  rw [heq]
  positivity

private theorem gaussianRate_mono (hA : 0 < A) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gaussianRate A x ≤ gaussianRate A y := by
  unfold gaussianRate
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (by gcongr)) (by norm_num)

private theorem wiretapRate_log (hA : 0 < A) (hB : 0 < B) {v : ℝ} (hv : 0 ≤ v) :
    wiretapRate A B v = Real.log ((1 + v / A) / (1 + v / B)) / 2 := by
  unfold wiretapRate gaussianRate
  rw [← sub_div, Real.log_div (by positivity) (by positivity)]

private theorem wiretapRate_mono (hA : 0 < A) (hAB : A < B) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) : wiretapRate A B x ≤ wiretapRate A B y := by
  have hB : 0 < B := hA.trans hAB
  have hy : 0 ≤ y := hx.trans hxy
  rw [wiretapRate_log hA hB hx, wiretapRate_log hA hB hy]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp [hA.ne', hB.ne']
  nlinarith [mul_nonneg (sub_nonneg.2 hAB.le) (sub_nonneg.2 hxy)]

/-- The two scalar rate formulas agree on the switching boundary, including zero residual. -/
theorem phi_branches_eq (hA : 0 < A) (hAB : A < B) {p : ℝ × ℝ}
    (hp : p ∈ feasible P Q) (hw : tradeoff B p = A) :
    wiretapRate A B p.1 - wiretapRate A B (penalty B p) = gaussianRate A (residual p) := by
  have hB := hA.trans hAB
  have hv := hp.1
  have hden : 0 < B - 2*A := hw ▸ denominator_pos hB hp
  have hr := residual_nonneg hp
  have hd : 0 ≤ penalty B p := by unfold penalty; positivity [denominator_pos hB hp]
  have hsq := Real.sq_sqrt (show 0 ≤ p.1 + B by positivity)
  have hcov : p.2 * Real.sqrt (p.1 + B) = p.1 + A := by unfold tradeoff at hw; linarith
  have hcovsq : p.2^2 * (p.1 + B) = (p.1 + A)^2 := by
    rw [← hcov, mul_pow, hsq]
  have hres : (residual p) * (p.1 + B) = (B - 2*A)*p.1 - A^2 := by
    unfold residual
    linear_combination -hcovsq
  rw [wiretapRate_log hA hB hv, wiretapRate_log hA hB hd, gaussianRate, ← sub_div]
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 2
  have hdb : penalty B p = A^2 / (B-2*A) := by
    rw [penalty, hw, max_eq_left hA.le]
  rw [hdb]
  have hBA : 0 < B - A := sub_pos.2 hAB
  have hV : 0 < p.1 + B := by positivity
  have hvRatio : (1 + p.1 / A) / (1 + p.1 / B) =
      B * (p.1 + A) / (A * (p.1 + B)) := by
    rw [show 1 + p.1 / B = (p.1 + B) / B by field_simp <;> ring]
    field_simp
    ring
  have hdRatio : (1 + (A^2 / (B-2*A))/A) / (1 + (A^2 / (B-2*A))/B) =
      B / (B-A) := by
    have hn : 1 + (A^2 / (B-2*A))/A = (B-A) / (B-2*A) := by
      rw [div_div, show A^2 / ((B-2*A)*A) = A / (B-2*A) by field_simp]
      apply (eq_div_iff hden.ne').2
      rw [add_mul, div_mul_cancel₀ _ hden.ne']
      ring
    have hd' : 1 + (A^2 / (B-2*A))/B = (B-A)^2 / ((B-2*A)*B) := by
      rw [div_div]
      apply (eq_div_iff (mul_pos hden hB).ne').2
      rw [add_mul, div_mul_cancel₀ _ (mul_pos hden hB).ne']
      ring
    rw [hn, hd']
    have hden' : B - A*2 ≠ 0 := by linarith
    field_simp [hden.ne', hden', hBA.ne', hB.ne']
  rw [hvRatio, hdRatio]
  have hh : (A + residual p) * (p.1 + B) = (p.1 + A) * (B-A) := by
    linear_combination hres
  calc
    _ = (p.1+A)*(B-A)/(A*(p.1+B)) := by
      field_simp [hBA.ne', hA.ne', hV.ne', hB.ne']
    _ = ((A + residual p) * (p.1 + B)) / (A*(p.1+B)) := by rw [hh]
    _ = _ := by field_simp [hA.ne', hV.ne']

private theorem continuous_tradeoff : Continuous (tradeoff B) := by
  unfold tradeoff
  fun_prop

private theorem continuous_residual : Continuous residual := by
  unfold residual
  fun_prop

private theorem continuous_penalty (hB : 0 < B) :
    ContinuousOn (penalty B) (feasible P Q) := by
  unfold penalty
  exact ((continuous_tradeoff.max continuous_const).pow 2).continuousOn.div
    (continuous_const.sub (continuous_const.mul continuous_tradeoff)).continuousOn
    (fun _ hp => (denominator_pos hB hp).ne')

private theorem continuousOn_gaussianRate (hA : 0 < A) :
    ContinuousOn (gaussianRate A) (Ici 0) := by
  unfold gaussianRate
  refine (ContinuousOn.log (by fun_prop) ?_).div_const _
  intro x hx
  change 0 ≤ x at hx
  positivity

theorem continuousOn_phi (hA : 0 < A) (hAB : A < B) :
    ContinuousOn (phi A B) (feasible P Q) := by
  unfold phi
  have hB := hA.trans hAB
  apply ContinuousOn.if
  · intro p hp
    apply phi_branches_eq hA hAB hp.1
    have hm := continuous_tradeoff.frontier_preimage_subset (Iic A) hp.2
    exact frontier_Iic_subset A hm
  · apply ContinuousOn.mono _ inter_subset_left
    have hH : ContinuousOn (wiretapRate A B) (Ici 0) :=
      (continuousOn_gaussianRate hA).sub (continuousOn_gaussianRate hB)
    have hm : MapsTo Prod.fst (feasible P Q) (Ici 0) := fun _ hp => hp.1
    exact (hH.comp continuous_fst.continuousOn hm).sub
      (hH.comp (continuous_penalty hB) (fun _ hp =>
        div_nonneg (sq_nonneg _) (denominator_pos hB hp).le))
  · apply ContinuousOn.mono _ inter_subset_left
    exact (continuousOn_gaussianRate hA).comp continuous_residual.continuousOn
      (fun _ hp => residual_nonneg hp)

private theorem phi_left_antitone {v k₁ k₂ : ℝ} (hA : 0 < A) (hAB : A < B)
    (h₁ : (v, k₁) ∈ feasible P Q) (h₂ : (v, k₂) ∈ feasible P Q)
    (h : k₁ ≤ k₂) :
    wiretapRate A B v - wiretapRate A B (penalty B (v, k₂)) ≤
      wiretapRate A B v - wiretapRate A B (penalty B (v, k₁)) := by
  have hB := hA.trans hAB
  have hw : tradeoff B (v, k₁) ≤ tradeoff B (v, k₂) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) _
  have hden₁ := denominator_pos hB h₁
  have hden₂ := denominator_pos hB h₂
  apply sub_le_sub_left (wiretapRate_mono hA hAB
    (div_nonneg (sq_nonneg _) hden₁.le) ?_) _
  unfold penalty
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ hw) 2)
    hden₂ (by linarith)

private theorem phi_right_antitone {v k₁ k₂ : ℝ} (hA : 0 < A)
    (h₁ : (v, k₁) ∈ feasible P Q) (h₂ : (v, k₂) ∈ feasible P Q)
    (h : k₁ ≤ k₂) :
    gaussianRate A (residual (v, k₂)) ≤ gaussianRate A (residual (v, k₁)) := by
  exact gaussianRate_mono hA (residual_nonneg h₂)
    (sub_le_sub_left (pow_le_pow_left₀ h₁.2.1 h 2) _)

/-- The rate is weakly decreasing in the feasible correlation at every fixed power. -/
theorem antitone_phi {v k₁ k₂ : ℝ} (hA : 0 < A) (hAB : A < B)
    (h₁ : (v, k₁) ∈ feasible P Q) (h₂ : (v, k₂) ∈ feasible P Q)
    (h : k₁ ≤ k₂) : phi A B (v, k₂) ≤ phi A B (v, k₁) := by
  have hB := hA.trans hAB
  have hw : tradeoff B (v, k₁) ≤ tradeoff B (v, k₂) :=
    sub_le_sub_right (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)) _
  unfold phi
  split_ifs with h₃ h₄ h₄
  · exact phi_left_antitone hA hAB h₁ h₂ h
  · exact (h₄ (hw.trans h₃)).elim
  · have hs : 0 < Real.sqrt (v + B) := Real.sqrt_pos.2 (by have := h₁.1; positivity)
    let k := (A + v) / Real.sqrt (v + B)
    have hwk : tradeoff B (v, k) = A := by
      change k * Real.sqrt (v+B) - v = A
      rw [show k * Real.sqrt (v+B) = A+v from div_mul_cancel₀ _ hs.ne']
      ring
    have hk₁ : k₁ ≤ k := (le_div_iff₀ hs).2 (by unfold tradeoff at h₄; linarith)
    have hk₂ : k ≤ k₂ := (div_le_iff₀ hs).2 (by unfold tradeoff at h₃; linarith)
    have hf : (v, k) ∈ feasible P Q :=
      ⟨h₁.1, h₁.2.1.trans hk₁, hk₂.trans h₂.2.2.1,
        h₁.2.2.2.trans' (by have := mul_le_mul_of_nonneg_right hk₁ (Real.sqrt_nonneg Q); linarith)⟩
    exact (phi_right_antitone hA hf h₂ hk₂).trans
      ((phi_branches_eq hA hAB hf hwk).ge.trans (phi_left_antitone hA hAB h₁ hf hk₁))
  · exact phi_right_antitone hA h₁ h₂ h

/-- Both optimizations in Lemma 5 attain their equal maxima at the same point. -/
theorem exists_phi_maximizer (hP : 0 ≤ P) (hQ : 0 < Q) (hA : 0 < A) (hAB : A < B) :
    ∃ v ∈ momentInterval P Q,
      IsMaxOn (fun u => phi A B (u, minCorrelation P Q u)) (momentInterval P Q) v ∧
      IsMaxOn (phi A B) (feasible P Q) (v, minCorrelation P Q v) := by
  have hne : (momentInterval P Q).Nonempty := by
    apply nonempty_Icc.2
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith [Real.sqrt_nonneg P])
      (by positivity)) 2
  have hc : Continuous (fun v => (v, minCorrelation P Q v)) := by
    unfold minCorrelation
    fun_prop
  have hmaps : MapsTo (fun v => (v, minCorrelation P Q v)) (momentInterval P Q) (feasible P Q) :=
    fun _ => minCorrelation_feasible hP hQ
  obtain ⟨v, hv, hm⟩ := isCompact_Icc.exists_isMaxOn hne ((continuousOn_phi hA hAB).comp
    hc.continuousOn hmaps)
  refine ⟨v, hv, hm, ?_⟩
  intro p hp
  have hh := (feasible_iff (v := p.1) (k := p.2) hP hQ).1 hp
  exact (antitone_phi hA hAB (minCorrelation_feasible hP hQ hh.1) hp hh.2.1).trans (hm hh.1)


private theorem benchmark_minCorrelation {v : ℝ} (hv : 0 ≤ v) :
    minCorrelation 1 1 v = v/2 := by
  simp [minCorrelation, max_eq_left hv]

private theorem benchmark_tradeoff_lt {v : ℝ} (hv : v ∈ Icc 0 4) :
    tradeoff 2 (v, minCorrelation 1 1 v) < 1 := by
  have hv0 : 0 ≤ v := hv.1
  have hv2 : 0 ≤ v+2 := by positivity
  have hsq : (v/2 * Real.sqrt (v+2))^2 < (v+1)^2 := by
    rw [mul_pow, Real.sq_sqrt hv2]
    have hk := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hv.1 hv2) (sub_nonpos.mpr hv.2)
    nlinarith only [hk]
  have hbound := (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  unfold tradeoff
  rw [benchmark_minCorrelation hv.1]
  linarith

private theorem benchmark_phi_low {v : ℝ} (hv : v ∈ Icc 0 2) :
    phi 1 2 (v, minCorrelation 1 1 v) = wiretapRate 1 2 v := by
  have hw : tradeoff 2 (v, minCorrelation 1 1 v) ≤ 0 := by
    have hs : Real.sqrt (v+2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [hv.2]⟩
    unfold tradeoff
    rw [benchmark_minCorrelation hv.1]
    nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hs)]
  have hb : tradeoff 2 (v, minCorrelation 1 1 v) ≤ 1 := hw.trans (by norm_num)
  simp [phi, hb, penalty, max_eq_right hw, wiretapRate, gaussianRate]

/-- The scalar objective under the exact substitution in the benchmark theorem. -/
theorem benchmark_phi_substitution {x : ℝ} (hx : x ∈ Icc 0 (Real.sqrt 6-2)) :
    phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 = benchmarkBits x := by
  let v := benchmarkV x
  let z := benchmarkZ x
  let g := 2-2*x-x^2
  have h0 : 0 ≤ x := hx.1
  have hhalf : x ≤ 1/2 := hx.2.trans (by
    have h : Real.sqrt 6 ≤ (5/2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith)
  have h2 : 0 ≤ x+2 := by positivity
  have hv2 : 0 ≤ v := by dsimp [v,benchmarkV]; positivity
  have hv4 : v ≤ 4 := by
    have hs := pow_le_pow_left₀ h2 (by linarith [hx.2] : x+2 ≤ Real.sqrt 6) 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hs
    dsimp [v,benchmarkV]
    nlinarith only [hs]
  have hsqrt : Real.sqrt (v+2) = x+2 := by
    rw [show v+2 = (x+2)^2 by dsimp [v,benchmarkV]; ring, Real.sqrt_sq_eq_abs, abs_of_nonneg h2]
  let p : ℝ × ℝ := (v, minCorrelation 1 1 v)
  have hw : tradeoff 2 p = z/2 := by
    dsimp [p,tradeoff]
    rw [benchmark_minCorrelation hv2, hsqrt]
    dsimp [z,benchmarkZ]
    ring
  have hz₀ : 0 ≤ z := mul_nonneg hv2 h0
  have Hlt : tradeoff 2 p < 1 := benchmark_tradeoff_lt ⟨hv2,hv4⟩
  have hz₂ : z < 2 := by linarith
  have hden : 0 < 8-4*z := by linarith
  have h4z : 0 < 4-z := by linarith
  let d := z^2/(8-4*z)
  have hd₀ : 0 ≤ d := div_nonneg (sq_nonneg _) hden.le
  have hpen : penalty 2 p = d := by
    unfold penalty
    rw [hw, max_eq_left (by positivity)]
    dsimp [d]
    rw [show 8-4*z = 4*(2-2*(z/2)) by ring, ← div_div]
    congr 1
    ring
  have hQ : 0 < 8-4*z+z^2 := benchmarkQ_pos x
  have heV : (1+v/1)/(1+v/2) = 2*(1+v)/(2+v) := by
    field_simp [show 0 < 2+v by positivity]
  have heD : (1+d/1)/(1+d/2) = 2*(8-4*z+z^2)/(4-z)^2 := by
    have h2den : 0 < (8-4*z)*2 := by positivity
    have hn : 1+d/1 = (8-4*z+z^2)/(8-4*z) := by
      rw [div_one, (eq_div_iff hden.ne')]
      dsimp [d]
      rw [add_mul, div_mul_cancel₀ _ hden.ne']
      ring
    have hd : 1+d/2 = (4-z)^2/((8-4*z)*2) := by
      apply (eq_div_iff h2den.ne').mpr
      dsimp [d]
      rw [div_div, add_mul, div_mul_cancel₀ _ h2den.ne']
      ring
    rw [hn, hd, div_div_div_comm]
    have hc : (8-4*z)/((8-4*z)*2) = (1/2 : ℝ) := by
      rw [← div_div, div_self hden.ne']
    rw [hc]
    field_simp [h4z.ne']
  have hR : ((1+v/1)/(1+v/2))/((1+d/1)/(1+d/2)) = benchmarkRatio x := by
    rw [heV,heD]
    have eV : 2+v = (x+2)^2 := by dsimp [v,benchmarkV]; ring
    have eZ : 4-z = (x+2)*g := by dsimp [z,g,benchmarkZ,benchmarkV,v]; ring
    unfold benchmarkRatio benchmarkP benchmarkQ
    change _ = (1+v)*g^2/(8-4*z+z^2)
    rw [eV,eZ]
    field_simp [hQ.ne',show 0 < x+2 by positivity]
  change phi 1 2 p / Real.log 2 = _
  unfold phi
  rw [ite_eq_left Hlt.le, hpen, wiretapRate_log (by norm_num) (by norm_num) hv2,
    wiretapRate_log (by norm_num) (by norm_num) hd₀, ← sub_div,
    ← Real.log_div (by positivity) (by positivity), hR, benchmarkBits]
  ring

/-- The scalar maximization in Theorem 3, with the exact reported decimal bracket. -/
theorem benchmark_scalar_max {x : ℝ} (hx : x ∈ Ioo 0 (1/5)) (hf : benchmarkF x = 0) :
    benchmarkV x ∈ momentInterval 1 1 ∧
    IsMaxOn (fun v => phi 1 2 (v, minCorrelation 1 1 v) / Real.log 2)
      (momentInterval 1 1) (benchmarkV x) ∧
    (3157933583 / 10^10 : ℝ) <
      phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 ∧
    phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2 <
      3157933584 / 10^10 := by
  obtain ⟨hx', hm⟩ := benchmark_ratio_unique_max hx hf
  have hI : momentInterval 1 1 = Icc 0 4 := by norm_num [momentInterval]
  have hhalf : Real.sqrt 6-2 ≤ (1/2 : ℝ) := by
    have hs : Real.sqrt 6 ≤ (5/2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith
  have hV : benchmarkV x ∈ Icc 0 4 := by
    have hs := pow_le_pow_left₀ (by linarith [hx'.1] : 0 ≤ x+2)
      (by linarith [hx'.2] : x+2 ≤ Real.sqrt 6) 2
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)] at hs
    unfold benchmarkV
    exact ⟨by positivity [hx'.1],by nlinarith only [hs]⟩
  have hbits (y : ℝ) (hy : y ∈ Icc 0 (Real.sqrt 6-2)) : benchmarkBits y ≤ benchmarkBits x := by
    by_cases h : y = x
    · simp [h]
    unfold benchmarkBits
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (benchmarkRatio_pos ⟨hy.1,hy.2.trans hhalf⟩) (hm y hy h).le)
      (by positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)])
  refine ⟨hI ▸ hV, ?_, ?_⟩
  · intro v hv
    rw [hI] at hv
    change phi 1 2 (v, minCorrelation 1 1 v) / Real.log 2 ≤
      phi 1 2 (benchmarkV x, minCorrelation 1 1 (benchmarkV x)) / Real.log 2
    rw [benchmark_phi_substitution hx']
    by_cases hv' : v ≤ 2
    · have h2 : (2 : ℝ) ∈ Icc 0 2 := by norm_num [mem_Icc]
      have hzero : (0 : ℝ) ∈ Icc 0 (Real.sqrt 6-2) := ⟨le_rfl,hx'.1.trans hx'.2⟩
      have he : benchmarkBits 0 = wiretapRate 1 2 2 / Real.log 2 := by
        rw [← benchmark_phi_substitution hzero]
        norm_num [benchmarkV, benchmark_phi_low h2]
      rw [benchmark_phi_low ⟨hv.1,hv'⟩]
      exact (div_le_div_of_nonneg_right (wiretapRate_mono (by norm_num) (by norm_num) hv.1 hv')
        (Real.log_nonneg (by norm_num))).trans (he ▸ hbits 0 hzero)
    · let y := Real.sqrt (v+2)-2
      have hy : y ∈ Icc 0 (Real.sqrt 6-2) := ⟨by
        have hs : (2 : ℝ) ≤ Real.sqrt (v+2) :=
          (Real.le_sqrt (by norm_num) (by linarith [hv.1])).mpr (by linarith)
        dsimp [y]
        linarith, by dsimp [y]; linarith [Real.sqrt_le_sqrt (show v+2 ≤ 6 by linarith [hv.2])]⟩
      have hy' : benchmarkV y = v := by
        dsimp [benchmarkV,y]
        nlinarith only [Real.sq_sqrt (show 0 ≤ v+2 by linarith [hv.1])]
      rw [← hy', benchmark_phi_substitution hy]
      exact hbits y hy
  · rw [benchmark_phi_substitution hx']
    exact benchmark_bits_bracket hx hf

run_cmd do
  for result in #[``feasible_iff, ``minCorrelation_feasible, ``residual_nonneg,
      ``denominator_pos, ``phi_branches_eq, ``continuousOn_phi, ``antitone_phi,
      ``exists_phi_maximizer, ``mmse_comparison, ``interior_endpoint_comparison,
      ``benchmarkRatio_deriv, ``benchmark_unique_root, ``benchmark_ratio_unique_max,
      ``benchmark_bits_bracket, ``benchmark_phi_substitution, ``benchmark_scalar_max] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
