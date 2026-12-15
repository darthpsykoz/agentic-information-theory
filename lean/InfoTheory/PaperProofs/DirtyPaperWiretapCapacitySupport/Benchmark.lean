import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! The degree-nine critical point and numerical certificate for the wiretap benchmark. -/

open Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

def benchmarkV (x : ℝ) : ℝ := x^2 + 4*x + 2

def benchmarkZ (x : ℝ) : ℝ := benchmarkV x * x

def benchmarkP (x : ℝ) : ℝ := (1 + benchmarkV x) * (2 - 2*x - x^2)^2

def benchmarkQ (x : ℝ) : ℝ := 8 - 4*benchmarkZ x + benchmarkZ x^2

def benchmarkF (x : ℝ) : ℝ :=
  16 - 80*x - 104*x^2 - 112*x^3 + 76*x^4 + 320*x^5 +
    266*x^6 + 96*x^7 + 16*x^8 + x^9

noncomputable def benchmarkRatio (x : ℝ) : ℝ := benchmarkP x / benchmarkQ x

noncomputable def benchmarkBits (x : ℝ) : ℝ := Real.log (benchmarkRatio x) / (2*Real.log 2)

theorem benchmarkQ_pos (x : ℝ) : 0 < benchmarkQ x := by
  unfold benchmarkQ
  nlinarith only [sq_nonneg (benchmarkZ x - 2)]

private theorem benchmarkF_deriv (x : ℝ) :
    HasDerivAt benchmarkF
      (-80 - 208*x - 336*x^2 + 304*x^3 + 1600*x^4 + 1596*x^5 +
        672*x^6 + 128*x^7 + 9*x^8) x := by
  have h := hasDerivAt_id x
  have hf := ((((((((hasDerivAt_const x (16 : ℝ)).sub (h.const_mul 80)).sub
    ((h.pow 2).const_mul 104)).sub ((h.pow 3).const_mul 112)).add
    ((h.pow 4).const_mul 76)).add ((h.pow 5).const_mul 320)).add
    ((h.pow 6).const_mul 266)).add ((h.pow 7).const_mul 96)).add ((h.pow 8).const_mul 16)
  convert hf.add (h.pow 9) using 1
  · funext y
    simp [benchmarkF, id, Pi.add_apply, Pi.sub_apply]
  · norm_num [id]
    ring

private theorem benchmarkF_strictAnti : StrictAntiOn benchmarkF (Icc 0 (1/2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (benchmarkF_deriv x).continuousAt.continuousWithinAt)
  intro x hx
  have hx' := interior_subset hx
  have h₀ : 0 ≤ x := hx'.1
  have h₁ : x ≤ 1/2 := hx'.2
  have hp (n : ℕ) : x^(n+2) ≤ x^2 * (1/2)^n := by
    rw [pow_add, mul_comm (x^n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ n) (sq_nonneg x)
  have hs : x^2 ≤ x/2 := by nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  rw [(benchmarkF_deriv x).deriv]
  have h3 := hp 1
  have h4 := hp 2
  have h5 := hp 3
  have h6 := hp 4
  have h7 := hp 5
  have h8 := hp 6
  norm_num at h3 h4 h5 h6 h7 h8
  nlinarith only [h3,h4,h5,h6,h7,h8,hs,h₀,h₁]

private theorem benchmarkP_deriv (x : ℝ) :
    HasDerivAt benchmarkP (-8 - 56*x + 12*x^2 + 76*x^3 + 40*x^4 + 6*x^5) x := by
  have h := hasDerivAt_id x
  have hv := ((h.pow 2).add (h.const_mul 4)).add_const 2
  have hg := ((hasDerivAt_const x (2 : ℝ)).sub (h.const_mul 2)).sub (h.pow 2)
  convert (hv.const_add 1).mul (hg.pow 2) using 1
  · rfl
  · simp [id]
    ring

private theorem benchmarkQ_deriv (x : ℝ) :
    HasDerivAt benchmarkQ (-8 - 24*x + 36*x^2 + 80*x^3 + 40*x^4 + 6*x^5) x := by
  have h := hasDerivAt_id x
  have hz := (((h.pow 2).add (h.const_mul 4)).add_const 2).mul h
  convert ((hasDerivAt_const x (8 : ℝ)).sub (hz.const_mul 4)).add (hz.pow 2) using 1
  · rfl
  · simp [id]
    ring

/-- Exact derivative of the benchmark rational function, including positive denominator. -/
theorem benchmarkRatio_deriv (x : ℝ) :
    HasDerivAt benchmarkRatio (2*benchmarkF x / benchmarkQ x^2) x := by
  convert (benchmarkP_deriv x).div (benchmarkQ_deriv x) (benchmarkQ_pos x).ne' using 1
  · rfl
  · congr 1
    unfold benchmarkF benchmarkP benchmarkQ benchmarkZ benchmarkV
    ring

private noncomputable def tightLo : ℝ := 16139590717671 / 10^14
private noncomputable def tightHi : ℝ := 16139590717672 / 10^14

/-- The printed degree-nine equation has exactly one root in the stated interval. -/
theorem benchmark_unique_root : ∃! x ∈ Ioo 0 (1/5), benchmarkF x = 0 := by
  have hLo : 0 < benchmarkF tightLo := by norm_num [benchmarkF,tightLo]
  have hHi : benchmarkF tightHi < 0 := by norm_num [benchmarkF,tightHi]
  have hI : 0 ∈ Icc (benchmarkF tightHi) (benchmarkF tightLo) := ⟨hHi.le, hLo.le⟩
  obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' (by norm_num [tightLo,tightHi])
    (fun x _ => (benchmarkF_deriv x).continuousAt.continuousWithinAt) hI
  have hx' : x ∈ Ioo 0 (1/5) := ⟨
    (by norm_num [tightLo] : 0 < tightLo).trans_le hx.1,
    hx.2.trans_lt (by norm_num [tightHi])⟩
  refine ⟨x, ⟨hx',hz⟩, ?_⟩
  rintro y ⟨hy, hzero⟩
  apply benchmarkF_strictAnti.injOn ⟨hy.1.le,hy.2.le.trans (by norm_num)⟩
    ⟨hx'.1.le,hx'.2.le.trans (by norm_num)⟩
  rw [hzero, hz]

/-- The stationary point uniquely maximizes the rational objective across the
benchmark's entire substitution interval. -/
theorem benchmark_ratio_unique_max {x : ℝ} (hx : x ∈ Ioo 0 (1/5))
    (hf : benchmarkF x = 0) :
    x ∈ Icc 0 (Real.sqrt 6 - 2) ∧
    ∀ y ∈ Icc 0 (Real.sqrt 6 - 2), y ≠ x → benchmarkRatio y < benchmarkRatio x := by
  have hL : (1/5 : ℝ) < Real.sqrt 6 - 2 := by
    have h : (11/5 : ℝ) < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  have hU : Real.sqrt 6 - 2 ≤ (1/2 : ℝ) := by
    have h : Real.sqrt 6 ≤ (5/2 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    linarith
  have hx' : x ∈ Icc 0 (Real.sqrt 6 - 2) := ⟨hx.1.le,hx.2.le.trans hL.le⟩
  have hA : StrictMonoOn benchmarkRatio (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun y _ => (benchmarkRatio_deriv y).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    have hp := benchmarkF_strictAnti ⟨hy.1.le,(hy.2.le.trans hx'.2).trans hU⟩
      ⟨hx'.1,hx'.2.trans hU⟩ hy.2
    rw [hf] at hp
    rw [(benchmarkRatio_deriv y).deriv]
    exact div_pos (mul_pos (by norm_num) hp) (pow_pos (benchmarkQ_pos y) 2)
  have hB : StrictAntiOn benchmarkRatio (Icc x (Real.sqrt 6 - 2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun y _ => (benchmarkRatio_deriv y).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Icc] at hy
    have hn := benchmarkF_strictAnti ⟨hx'.1,hx'.2.trans hU⟩
      ⟨hx'.1.trans hy.1.le,hy.2.le.trans hU⟩ hy.1
    rw [hf] at hn
    rw [(benchmarkRatio_deriv y).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hn) (by positivity [benchmarkQ_pos y])
  refine ⟨hx', fun y hy hne => ?_⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact hA ⟨hy.1,h.le⟩ ⟨hx'.1,le_rfl⟩ h
  · exact hB ⟨le_rfl,hx'.2⟩ ⟨h.le,hy.2⟩ h


private theorem root_in_tight_bracket {x : ℝ} (hx : x ∈ Ioo 0 (1/5))
    (hf : benchmarkF x = 0) : x ∈ Ioo tightLo tightHi := by
  have hx' : x ∈ Icc 0 (1/2) := ⟨hx.1.le,hx.2.le.trans (by norm_num)⟩
  have hl : tightLo ∈ Icc 0 (1/2) := by norm_num [tightLo,mem_Icc]
  have hh : tightHi ∈ Icc 0 (1/2) := by norm_num [tightHi,mem_Icc]
  have hl' : 0 < benchmarkF tightLo := by norm_num [benchmarkF,tightLo]
  have hh' : benchmarkF tightHi < 0 := by norm_num [benchmarkF,tightHi]
  exact ⟨(benchmarkF_strictAnti.lt_iff_gt hx' hl).mp (by rw [hf]; exact hl'),
    (benchmarkF_strictAnti.lt_iff_gt hh hx').mp (by rw [hf]; exact hh')⟩

private theorem benchmark_rat_bracket {x : ℝ} (hx : x ∈ Ioo 0 (1/5))
    (hf : benchmarkF x = 0) :
    (154926798540 / 10^11 : ℝ) < benchmarkRatio x ∧
      benchmarkRatio x < (154926798560 / 10^11 : ℝ) := by
  obtain ⟨hl,hh⟩ := root_in_tight_bracket hx hf
  let g (u : ℝ) := 2-2*u-u^2
  have hlo : 0 ≤ tightLo := by norm_num [tightLo]
  have hx₀ := hx.1.le
  have hhi := hx₀.trans hh.le
  have hL : tightLo^2 ≤ x^2 := pow_le_pow_left₀ hlo hl.le _
  have hH : x^2 ≤ tightHi^2 := pow_le_pow_left₀ hx₀ hh.le _
  have hvL : benchmarkV tightLo ≤ benchmarkV x := by unfold benchmarkV; linarith [hl.le]
  have hvH : benchmarkV x ≤ benchmarkV tightHi := by unfold benchmarkV; linarith [hh.le]
  have hv₀ : 0 ≤ benchmarkV tightLo := by unfold benchmarkV; positivity
  have hvx : 0 ≤ benchmarkV x := hv₀.trans hvL
  have hzL : benchmarkZ tightLo ≤ benchmarkZ x :=
    mul_le_mul hvL hl.le hlo hvx
  have hzH : benchmarkZ x ≤ benchmarkZ tightHi :=
    mul_le_mul hvH hh.le hx₀ (hvx.trans hvH)
  have hgL : g x ≤ g tightLo := by dsimp [g]; linarith [hl.le]
  have hgH : g tightHi ≤ g x := by dsimp [g]; linarith [hh.le]
  have hg₀ : 0 ≤ g tightHi := by norm_num [g,tightHi]
  have hz₂ : benchmarkZ tightHi ≤ 2 := by norm_num [benchmarkZ,benchmarkV,tightHi]
  have hQ (u : ℝ) : benchmarkQ u = (2-benchmarkZ u)^2+4 := by unfold benchmarkQ; ring
  have hqL : benchmarkQ x ≤ benchmarkQ tightLo := by
    rw [hQ,hQ]
    exact add_le_add_left (pow_le_pow_left₀ (sub_nonneg.mpr (hzH.trans hz₂))
      (sub_le_sub_left hzL 2) 2) 4
  have hqH : benchmarkQ tightHi ≤ benchmarkQ x := by
    rw [hQ,hQ]
    exact add_le_add_left (pow_le_pow_left₀ (sub_nonneg.mpr hz₂) (sub_le_sub_left hzH 2) 2) 4
  let nlo := (1+benchmarkV tightLo)*g tightHi^2
  let nhi := (1+benchmarkV tightHi)*g tightLo^2
  have hnL : nlo ≤ benchmarkP x :=
    mul_le_mul (add_le_add_right hvL 1) (pow_le_pow_left₀ hg₀ hgH 2) (sq_nonneg _) (by positivity)
  have hnH : benchmarkP x ≤ nhi :=
    mul_le_mul (add_le_add_right hvH 1) (pow_le_pow_left₀ (hg₀.trans hgH) hgL 2)
      (sq_nonneg _) (by positivity [hvx.trans hvH])
  have hp₀ : 0 ≤ benchmarkP x := by unfold benchmarkP; positivity
  have lowComp : nlo / benchmarkQ tightLo ≤ benchmarkRatio x := calc
    _ ≤ benchmarkP x / benchmarkQ tightLo :=
      div_le_div_of_nonneg_right hnL (benchmarkQ_pos _).le
    _ ≤ _ := div_le_div_of_nonneg_left hp₀ (benchmarkQ_pos _) hqL
  have highComp : benchmarkRatio x ≤ nhi / benchmarkQ tightHi := calc
    _ ≤ benchmarkP x / benchmarkQ tightHi :=
      div_le_div_of_nonneg_left hp₀ (benchmarkQ_pos _) hqH
    _ ≤ _ := div_le_div_of_nonneg_right hnH (benchmarkQ_pos _).le
  exact ⟨(by norm_num [nlo,g,benchmarkQ,benchmarkZ,benchmarkV,tightLo,tightHi] :
    (154926798540 / 10^11 : ℝ) < nlo/benchmarkQ tightLo).trans_le lowComp,
    highComp.trans_lt (by norm_num [nhi,g,benchmarkQ,benchmarkZ,benchmarkV,tightLo,tightHi])⟩

private theorem benchmark_log2_bounds :
    (69314718055994 / 10^14 : ℝ) < Real.log 2 ∧ Real.log 2 < 69314718055995 / 10^14 := by
  have h₁ := Real.sum_range_le_log_div (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 19
  have h₂ := Real.sum_range_sub_log_div_le (x := (1/3 : ℝ)) (by norm_num) 19
  rw [abs_le] at h₂
  norm_num [Finset.sum_range_succ] at h₁ h₂
  exact ⟨by linarith, by linarith [h₂.2]⟩

private theorem benchmark_log_lower :
    (43778255189387 / 10^14 : ℝ) < Real.log (154926798540 / 10^11) := by
  let r : ℝ := 154926798540 / 10^11
  let t := (r-1)/(r+1)
  have h := Real.sum_range_le_log_div (x := t) (by norm_num [t,r]) (by norm_num [t,r]) 19
  rw [show (1+t)/(1-t) = r by norm_num [t,r]] at h
  norm_num [t,r,Finset.sum_range_succ] at h
  linarith

private theorem benchmark_log_upper :
    Real.log (154926798560 / 10^11) < (43778255202297 / 10^14 : ℝ) := by
  let r : ℝ := 154926798560 / 10^11
  let t := (r-1)/(r+1)
  have h := Real.sum_range_sub_log_div_le (x := t) (by norm_num [t,r]) 19
  rw [show (1+t)/(1-t) = r by norm_num [t,r], abs_le] at h
  norm_num [t,r,Finset.sum_range_succ] at h
  linarith [h.2]

theorem benchmarkRatio_pos {x : ℝ} (hx : x ∈ Icc 0 (1/2)) :
    0 < benchmarkRatio x := by
  have hsq := pow_le_pow_left₀ hx.1 hx.2 2
  have hg : 0 < 2-2*x-x^2 := by norm_num at hsq; linarith [hx.2]
  unfold benchmarkRatio benchmarkP benchmarkV
  exact div_pos (mul_pos (by positivity [hx.1]) (pow_pos hg _)) (benchmarkQ_pos _)

/-- The printed decimal bracket for the scalar benchmark, proved with rational
enclosures of the critical point and the logarithms. -/
theorem benchmark_bits_bracket {x : ℝ} (hx : x ∈ Ioo 0 (1/5)) (hf : benchmarkF x = 0) :
    (3157933583 / 10^10 : ℝ) < benchmarkBits x ∧
      benchmarkBits x < 3157933584 / 10^10 := by
  obtain ⟨hl,hh⟩ := benchmark_rat_bracket hx hf
  have h₀ : 0 < benchmarkRatio x := (by norm_num :
    (0 : ℝ) < 154926798540 / 10^11).trans hl
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hden : 0 < 2*Real.log 2 := by positivity
  have h₁ := benchmark_log_lower.trans (Real.log_lt_log (by norm_num) hl)
  have h₂ := (Real.log_lt_log h₀ hh).trans benchmark_log_upper
  unfold benchmarkBits
  constructor
  · rw [lt_div_iff₀ hden]
    linarith [benchmark_log2_bounds.2]
  · rw [div_lt_iff₀ hden]
    linarith [benchmark_log2_bounds.1]

/-- Rational enclosure used for the remaining benchmark parameters. -/
theorem benchmark_root_bracket {x : ℝ} (hx : x ∈ Ioo 0 (1/5)) (hf : benchmarkF x = 0) :
    x ∈ Ioo (16139590717671 / 10^14) (16139590717672 / 10^14) :=
  root_in_tight_bracket hx hf

run_cmd do
  for result in #[``benchmark_unique_root, ``benchmark_ratio_unique_max, ``benchmarkRatio_deriv, ``benchmark_bits_bracket, ``benchmark_root_bracket] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
