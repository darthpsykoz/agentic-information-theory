import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.TiltOptimizer
import InfoTheory.Bridge.Mathlib
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The local SPEX exponents as relative entropies of hit and sign. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

open InfoTheory
open Set
open scoped BigOperators Topology

/-- Binary relative entropy in nats. An endpoint contribution with zero mass
is zero by the factor in front of the logarithm. -/
noncomputable def binaryKL (u v : ℝ) : ℝ :=
  u * Real.log (u/v) + (1-u) * Real.log ((1-u)/(1-v))

noncomputable def spexA (p x β y z : ℝ) : ℝ :=
  β*x * (binaryKL y (Real.exp (-x)) + y*binaryKL z (1-p))

noncomputable def spexB (p x β y z : ℝ) : ℝ :=
  β*x * (binaryKL y (Real.exp (-x)) + y*binaryKL z p)

private noncomputable def klNats {α : Type*} [Fintype α] (P Q : ProbDist α) :=
  Real.log 2 * klDivergence P Q

private theorem mul_log_ratio (a b : ℝ) (hb : 0 < b) :
    a * Real.log (a/b) = a * (Real.log a - Real.log b) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [Real.log_div ha hb.ne']

private theorem mul_log_product (a b : ℝ) :
    a*b * Real.log (a*b) = a*b * (Real.log a + Real.log b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · rw [Real.log_mul ha hb]

private theorem klNats_eq {α : Type*} [Fintype α] (P Q : ProbDist α) (hQ : ∀ i, 0 < Q.pmf i) :
    klNats P Q = ∑ i, P.pmf i * (Real.log (P.pmf i) - Real.log (Q.pmf i)) := by
  classical
  unfold klNats klDivergence
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hP : 0 < P.pmf i
  · simp only [if_neg hP.not_ge, log2]
    rw [Real.log_div hP.ne' (hQ i).ne']
    field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  · rw [le_antisymm (le_of_not_gt hP) (P.nonneg i)]
    simp

private theorem klNats_nonneg {α : Type*} [Fintype α] (P Q : ProbDist α) (hQ : ∀ i, 0 < Q.pmf i) :
    0 ≤ klNats P Q :=
  mul_nonneg (Real.log_nonneg (by norm_num))
    (Bridge.klDivergence_nonneg _ _ fun i hi => ((hQ i).ne' hi).elim)

private theorem klNats_self {α : Type*} [Fintype α] (Q : ProbDist α) (hQ : ∀ i, 0 < Q.pmf i) :
    klNats Q Q = 0 := by
  rw [klNats_eq _ _ hQ]
  simp

private def hitSignLaw (y z : ℝ) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) : ProbDist (Option Bool) where
  pmf := fun a => match a with
    | none => 1-y
    | some true => y*z
    | some false => y*(1-z)
  nonneg := by
    rintro (_ | (_ | _))
    · exact sub_nonneg.mpr hy.2
    · exact mul_nonneg hy.1 (sub_nonneg.mpr hz.2)
    · exact mul_nonneg hy.1 hz.1
  sum_one := by simp [Fintype.sum_option, Fintype.sum_bool]; ring

private theorem hitSignLaw_pos {q w : ℝ} (hq : q ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1)
    (i : Option Bool) :
    0 < (hitSignLaw q w ⟨hq.1.le,hq.2.le⟩ ⟨hw.1.le,hw.2.le⟩).pmf i := by
  rcases i with (_ | (_ | _))
  · exact sub_pos.mpr hq.2
  · exact mul_pos hq.1 (sub_pos.mpr hw.2)
  · exact mul_pos hq.1 hw.1

private theorem hitSignLaw_kl (y z q w : ℝ) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1)
    (hq : q ∈ Ioo 0 1) (hw : w ∈ Ioo 0 1) :
    klNats (hitSignLaw y z hy hz) (hitSignLaw q w ⟨hq.1.le,hq.2.le⟩ ⟨hw.1.le,hw.2.le⟩) =
      binaryKL y q + y * binaryKL z w := by
  rw [klNats_eq _ _ (hitSignLaw_pos hq hw)]
  simp only [Fintype.sum_option, Fintype.sum_bool, hitSignLaw, binaryKL]
  rw [mul_log_ratio y q hq.1, mul_log_ratio (1-y) (1-q) (sub_pos.mpr hq.2),
    mul_log_ratio z w hw.1, mul_log_ratio (1-z) (1-w) (sub_pos.mpr hw.2),
    Real.log_mul hq.1.ne' hw.1.ne', Real.log_mul hq.1.ne' (sub_pos.mpr hw.2).ne']
  simp only [mul_sub]
  rw [show y*1-y*z = y*(1-z) by ring,
    mul_log_product y z, mul_log_product y (1-z)]
  ring

private theorem binaryKL_as_entropy {u v : ℝ} (hv : v ∈ Ioo 0 1) :
    binaryKL u v = -Real.binEntropy u - u * Real.log v - (1-u)*Real.log (1-v) := by
  unfold binaryKL Real.binEntropy
  rw [mul_log_ratio u v hv.1, mul_log_ratio (1-u) (1-v) (sub_pos.mpr hv.2),
    Real.log_inv, Real.log_inv]
  ring

private theorem binaryKL_hasDerivAt {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Ioo 0 1) :
    HasDerivAt (fun t => binaryKL t v) (Real.log (u/v) - Real.log ((1-u)/(1-v))) u := by
  have hbin := Real.hasDerivAt_binEntropy hu.1.ne' (ne_of_lt hu.2)
  have h := (hbin.neg.sub ((hasDerivAt_id u).mul_const (Real.log v))).sub
    (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).mul_const (Real.log (1-v)))
  convert h using 1
  · funext t
    exact binaryKL_as_entropy hv
  · simp only [id_eq, one_mul, zero_sub, neg_one_mul]
    rw [Real.log_div hu.1.ne' hv.1.ne', Real.log_div (sub_pos.mpr hu.2).ne' (sub_pos.mpr hv.2).ne']
    ring

private theorem spexA_strictAnti {p x β y : ℝ} (hp : 0 < p) (hp₁ : p < 1/2) (hx : 0 < x)
    (hβ : 0 < β) (hy : 0 < y) : StrictAntiOn (spexA p x β y) (Icc p (1-p)) := by
  have hp' : 1-p ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hder {z : ℝ} (hz : z ∈ Icc p (1-p)) :
      HasDerivAt (spexA p x β y)
        (β*x*y * (Real.log (z/(1-p)) - Real.log ((1-z)/p))) z := by
    have h := binaryKL_hasDerivAt (show z ∈ Ioo 0 1 from
      ⟨hp.trans_le hz.1, hz.2.trans_lt hp'.2⟩) hp'
    convert ((hasDerivAt_const z (binaryKL y (Real.exp (-x)))).add (h.const_mul y)).const_mul
      (β*x) using 1
    · rfl
    · simp only [zero_add, show (1 : ℝ) - (1-p) = p by ring]
      ring
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun z hz =>
    (hder hz).continuousAt.continuousWithinAt)
  intro z hz
  rw [interior_Icc] at hz
  rw [(hder ⟨hz.1.le,hz.2.le⟩).deriv]
  have hpos : 0 < z/(1-p) := div_pos (hp.trans hz.1) hp'.1
  have hlt : z/(1-p) < (1-z)/p := by
    rw [div_lt_div_iff₀ hp'.1 hp]
    nlinarith [hz.2]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (Real.log_lt_log hpos hlt))

private theorem geometricMasses_pos {p q s : ℝ} (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    0 < upMass p s ∧ 0 < downMass p s ∧ 0 < tiltNormalizer p q s := by
  have hu : 0 < upMass p s := mul_pos (sub_pos.mpr hp.2) (Real.exp_pos _)
  have hd : 0 < downMass p s := mul_pos hp.1 (Real.exp_pos _)
  refine ⟨hu,hd,?_⟩
  rw [normalizer_eq]
  exact add_pos (sub_pos.mpr hq.2) (mul_pos hq.1 (add_pos hu hd))

private noncomputable def geometricTilt (p q s : ℝ) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    ProbDist (Option Bool) where
  pmf := fun a =>
    (match a with
      | none => 1-q
      | some true => q*upMass p s
      | some false => q*downMass p s) / tiltNormalizer p q s
  nonneg := by
    have ⟨hu,hd,hZ⟩ := geometricMasses_pos (s := s) hp hq
    rintro (_ | (_ | _))
    · exact div_nonneg (sub_nonneg.mpr hq.2.le) hZ.le
    · exact div_nonneg (mul_nonneg hq.1.le hd.le) hZ.le
    · exact div_nonneg (mul_nonneg hq.1.le hu.le) hZ.le
  sum_one := by
    have ⟨_,_,hZ⟩ := geometricMasses_pos (s := s) hp hq
    simp only [Fintype.sum_option, Fintype.sum_bool]
    rw [← add_div, ← add_div]
    convert div_self hZ.ne' using 1
    rw [normalizer_eq]
    ring

private theorem geometricTilt_pos (p q s : ℝ) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    ∀ i, 0 < (geometricTilt p q s hp hq).pmf i := by
  have ⟨hu,hd,hZ⟩ := geometricMasses_pos (s := s) hp hq
  rintro (_ | (_ | _))
  · exact div_pos (sub_pos.mpr hq.2) hZ
  · exact div_pos (mul_pos hq.1 hd) hZ
  · exact div_pos (mul_pos hq.1 hu) hZ

private theorem geometricTilt_log (p q s : ℝ) (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1)
    (i : Option Bool) :
    Real.log ((geometricTilt p q s hp hq).pmf i) =
      (1-s) * Real.log ((hitSignLaw q (1-p) ⟨hq.1.le,hq.2.le⟩ ⟨by linarith [hp.2],by linarith [hp.1]⟩).pmf i) +
      s * Real.log ((hitSignLaw q p ⟨hq.1.le,hq.2.le⟩ ⟨hp.1.le,hp.2.le⟩).pmf i) -
      Real.log (tiltNormalizer p q s) := by
  have hP : 0 < 1-p := sub_pos.mpr hp.2
  have hQ : 0 < 1-q := sub_pos.mpr hq.2
  have ⟨hu,hd,hZ⟩ := geometricMasses_pos (s := s) hp hq
  have he : logLikelihoodStep p = Real.log (1-p) - Real.log p :=
    Real.log_div hP.ne' hp.1.ne'
  rcases i with (_ | (_ | _))
  · dsimp [geometricTilt, hitSignLaw]
    rw [Real.log_div hQ.ne' hZ.ne']
    ring
  · dsimp [geometricTilt, hitSignLaw]
    rw [show (1 : ℝ) - (1-p) = p by ring, Real.log_div (mul_pos hq.1 hd).ne' hZ.ne',
      Real.log_mul hq.1.ne' hd.ne', downMass, Real.log_mul hp.1.ne' (Real.exp_pos _).ne',
      Real.log_mul hq.1.ne' hp.1.ne', Real.log_mul hq.1.ne' hP.ne', Real.log_exp, he]
    ring
  · dsimp [geometricTilt, hitSignLaw]
    rw [Real.log_div (mul_pos hq.1 hu).ne' hZ.ne',
      Real.log_mul hq.1.ne' hu.ne', upMass, Real.log_mul hP.ne' (Real.exp_pos _).ne',
      Real.log_mul hq.1.ne' hP.ne', Real.log_mul hq.1.ne' hp.1.ne', Real.log_exp, he]
    ring

private theorem mixture_kl (P : ProbDist (Option Bool)) {p q s : ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) :
    let R := geometricTilt p q s hp hq
    let Q₁ := hitSignLaw q (1-p) ⟨hq.1.le,hq.2.le⟩ ⟨by linarith [hp.2],by linarith [hp.1]⟩
    let Q₀ := hitSignLaw q p ⟨hq.1.le,hq.2.le⟩ ⟨hp.1.le,hp.2.le⟩
    (1-s) * klNats P Q₁ + s * klNats P Q₀ = klNats P R + logMoment p s q := by
  let R := geometricTilt p q s hp hq
  let Q₁ := hitSignLaw q (1-p) ⟨hq.1.le,hq.2.le⟩ ⟨by linarith [hp.2],by linarith [hp.1]⟩
  let Q₀ := hitSignLaw q p ⟨hq.1.le,hq.2.le⟩ ⟨hp.1.le,hp.2.le⟩
  change (1-s) * klNats P Q₁ + s * klNats P Q₀ = klNats P R + _
  have hQ₁ : ∀ i, 0 < Q₁.pmf i := hitSignLaw_pos hq ⟨by linarith [hp.2],by linarith [hp.1]⟩
  have hQ₀ : ∀ i, 0 < Q₀.pmf i := hitSignLaw_pos hq hp
  rw [klNats_eq _ _ hQ₁, klNats_eq _ _ hQ₀, klNats_eq _ _ (geometricTilt_pos p q s hp hq),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [← one_mul (logMoment p s q), ← P.sum_one, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he :
      Real.log (R.pmf i) = (1-s)*Real.log (Q₁.pmf i) + s*Real.log (Q₀.pmf i) -
        Real.log (tiltNormalizer p q s) :=
    geometricTilt_log p q s hp hq i
  rw [he]
  change _ = _ + P.pmf i * (-Real.log (tiltNormalizer p q s))
  ring

/-- The exact tilted KL identity underlying the uniform local recovery
inequality. It includes the boundary choices of the hit and sign masses. -/
theorem spex_weighted_bound {p x β y z s : ℝ} (hp : p ∈ Ioo 0 1) (hx : 0 < x)
    (hβ : 0 ≤ β) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) :
    β*x * logMoment p s (Real.exp (-x)) ≤ (1-s)*spexA p x β y z + s*spexB p x β y z := by
  let q := Real.exp (-x)
  have hq : q ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  let P := hitSignLaw y z hy hz
  let R := geometricTilt p q s hp hq
  have hm := mixture_kl P (s := s) hp hq
  dsimp only at hm
  rw [hitSignLaw_kl y z q (1-p) hy hz hq ⟨by linarith [hp.2],by linarith [hp.1]⟩,
    hitSignLaw_kl y z q p hy hz hq hp] at hm
  change β*x * logMoment p s q ≤ _
  unfold spexA spexB
  have he :
      (1-s)*(β*x*(binaryKL y q + y*binaryKL z (1-p))) +
        s*(β*x*(binaryKL y q + y*binaryKL z p)) =
          β*x * (klNats P R + logMoment p s q) := by
    rw [← hm]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (klNats_nonneg P R
    (geometricTilt_pos _ _ _ hp hq))) (mul_nonneg hβ hx.le)

private theorem binaryKL_self {u : ℝ} (hu : u ∈ Ioo 0 1) : binaryKL u u = 0 := by
  unfold binaryKL
  rw [div_self hu.1.ne', div_self (sub_pos.mpr hu.2).ne', Real.log_one]
  ring

private theorem normalizedLogMoment_zero (θ p q : ℝ) :
    normalizedLogMoment θ p q 0 = 0 := by
  have hZ : tiltNormalizer p q 0 = 1 := by
    rw [normalizer_eq]
    simp [upMass, downMass]
  unfold normalizedLogMoment
  change -Real.log (tiltNormalizer p q 0) / _ = 0
  simp [hZ]

/-- Above the deletion threshold the local SPEX KL conditions hold with the
explicit uniform slack from the manuscript. -/
theorem spex_local_threshold_above {θ p x β : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (hx : 0 < x) (hβ : 1 / rowDeletion θ p x < β) :
    ∃ s ∈ Ioo (0 : ℝ) (1/2), let q := Real.exp (-x)
      let Δ := β*x*logMoment p s q - (θ+s*(1-θ))
      rowDeletion θ p x = x * normalizedLogMoment θ p q s ∧ 0 < Δ ∧
      ∀ y ∈ Icc (0 : ℝ) 1, β*x*binaryKL y q < θ →
        0 < y ∧ θ + (s*(1-θ)+Δ)/(1-s) < spexA p x β y p ∧
          ∃! z : ℝ, z ∈ Ioo p (1-p) ∧ spexA p x β y z = θ ∧
            1 + Δ/s ≤ spexB p x β y z := by
  let q := Real.exp (-x)
  obtain ⟨S, _, hS⟩ := rowDeletion_unique_smooth_tilt hθ hθ₁ hp hp₁
  let s := S x
  have ⟨hs, _, hF, hmax⟩ := hS x hx
  change s ∈ Ioo 0 (1/2) at hs
  change rowDeletion θ p x = x * normalizedLogMoment θ p q s at hF
  have hFpos : 0 < rowDeletion θ p x := by
    rw [hF]
    have h := hmax 0 (by constructor <;> norm_num) hs.1.ne
    rw [normalizedLogMoment_zero, mul_zero] at h
    exact h
  have hβpos : 0 < β := (one_div_pos.mpr hFpos).trans hβ
  let b := θ+s*(1-θ)
  have hb : 0 < b := by dsimp [b]; have h := hs.1; positivity
  have hgre : b < β*x*logMoment p s q := by
    have h := (div_lt_iff₀ hFpos).mp hβ
    rw [hF] at h
    unfold normalizedLogMoment at h
    change 1 < β*(x*(logMoment p s q / b)) at h
    rw [← mul_div_assoc, ← mul_div_assoc] at h
    simpa only [one_mul, ← mul_assoc] using (lt_div_iff₀ hb).mp h
  let Δ := β*x*logMoment p s q - b
  have hΔ : 0 < Δ := sub_pos.mpr hgre
  change ∃ s' ∈ Ioo 0 (1/2), _
  refine ⟨s, hs, hF, hΔ, ?_⟩
  have hpP : p ∈ Ioo 0 1 := ⟨hp, by linarith⟩
  have hpQ : 1-p ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have hs' : 0 < 1-s := by linarith [hs.2]
  intro y hy hyadmissible
  have hpI : p ∈ Icc 0 1 := ⟨hpP.1.le,hpP.2.le⟩
  have hu := spex_weighted_bound hpP hx hβpos.le hy hpI (s := s)
  have hB : spexB p x β y p = β*x*binaryKL y q := by simp [spexB, q, binaryKL_self hpP]
  rw [hB] at hu
  have hstrict : θ + (s*(1-θ)+Δ)/(1-s) < spexA p x β y p := by
    apply (mul_lt_mul_iff_right₀ hs').mp
    rw [mul_add, mul_div_cancel₀ _ hs'.ne']
    dsimp [Δ,b]
    nlinarith only [hu, mul_lt_mul_of_pos_left hyadmissible hs.1]
  have hAp : θ < spexA p x β y p := by
    refine lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg ?_ hs'.le)) hstrict
    exact add_nonneg (mul_nonneg hs.1.le (by linarith)) hΔ.le
  have hyp : 0 < y := by
    by_contra! hn
    have hy0 := le_antisymm hn hy.1
    have he : spexA p x β y p = β*x*binaryKL y q := by simp [spexA, q, hy0]
    exact hAp.not_ge (he ▸ hyadmissible.le)
  have hAq : spexA p x β y (1-p) = β*x*binaryKL y q :=
    by simp [spexA, q, binaryKL_self hpQ]
  have hAc : Continuous (spexA p x β y) := by
    unfold spexA
    simp_rw [binaryKL_as_entropy hpQ]
    fun_prop
  have hanti := spexA_strictAnti hp hp₁ hx hβpos hyp
  have hright : spexA p x β y (1-p) < θ := hAq.trans_lt hyadmissible
  obtain ⟨z,hz,hAz⟩ := intermediate_value_Icc' (by linarith : p ≤ 1-p)
    (hAc.continuousOn) (show θ ∈ Icc (spexA p x β y (1-p)) (spexA p x β y p) from
      ⟨hright.le,hAp.le⟩)
  have hz' : z ∈ Ioo p (1-p) := by
    refine ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩
    · intro he
      rw [← he] at hAz
      exact hAp.ne hAz.symm
    · intro he
      rw [he] at hAz
      exact hright.ne hAz
  have hzI : z ∈ Icc 0 1 := ⟨hp.le.trans hz.1, hz.2.trans hpQ.2.le⟩
  have hBz : 1 + Δ/s ≤ spexB p x β y z := by
    have h := spex_weighted_bound (s := s) hpP hx hβpos.le hy hzI
    rw [hAz] at h
    apply (mul_le_mul_iff_right₀ hs.1).mp
    rw [mul_add, mul_one, mul_div_cancel₀ _ hs.1.ne']
    dsimp [Δ,b]
    nlinarith only [h]
  refine ⟨hyp,hstrict, z, ⟨hz',hAz,hBz⟩, ?_⟩
  rintro w ⟨hw,hAw,_⟩
  exact hanti.injOn ⟨hw.1.le,hw.2.le⟩ hz (hAw.trans hAz.symm)

private theorem spex_difference {p x β y z : ℝ} (hp : p ∈ Ioo 0 1) :
    spexB p x β y z - spexA p x β y z =
      β*x*y*(2*z-1)*logLikelihoodStep p := by
  have hp' : 1-p ∈ Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  unfold spexA spexB logLikelihoodStep
  rw [binaryKL_as_entropy hp, binaryKL_as_entropy hp',
    show (1 : ℝ)-(1-p) = p by ring, Real.log_div hp'.1.ne' hp.1.ne']
  ring

private theorem upMass_gt_downMass {p s : ℝ} (hp : 0 < p) (hp₁ : p < 1/2) (hs : s < 1/2) :
    downMass p s < upMass p s := by
  have hP : 0 < 1-p := by linarith
  have hL : 0 < logLikelihoodStep p := Real.log_pos ((one_lt_div hp).mpr (by linarith))
  have hE : Real.exp (logLikelihoodStep p) = (1-p) / p := Real.exp_log (div_pos hP hp)
  apply (mul_lt_mul_iff_left₀ (Real.exp_pos (s*logLikelihoodStep p))).mp
  unfold upMass downMass
  rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
  rw [show -s * logLikelihoodStep p + s * logLikelihoodStep p = 0 by ring, Real.exp_zero, mul_one]
  have h := Real.exp_lt_exp.mpr (show s*logLikelihoodStep p + s*logLikelihoodStep p < logLikelihoodStep p by
    nlinarith [mul_pos (sub_pos.mpr hs) hL])
  rw [hE] at h
  simpa [mul_comm] using (lt_div_iff₀ hp).mp h

private theorem hitSignLaw_eq_geometricTilt {p q s y z : ℝ}
    (hp : p ∈ Ioo 0 1) (hq : q ∈ Ioo 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1)
    (hY : y = q*(upMass p s + downMass p s) / tiltNormalizer p q s)
    (hZ : z = upMass p s / (upMass p s + downMass p s)) :
    hitSignLaw y z hy hz = geometricTilt p q s hp hq := by
  have ⟨hu,hd,hNorm⟩ := geometricMasses_pos (s := s) hp hq
  have hmass := add_pos hu hd
  have hpmf :
      (hitSignLaw y z hy hz).pmf = (geometricTilt p q s hp hq).pmf := by
    funext i
    rcases i with (_ | (_ | _))
    · change 1-y = (1-q) / tiltNormalizer p q s
      rw [hY]
      field_simp [hNorm.ne']
      rw [normalizer_eq]
      ring
    · change y*(1-z) = q*downMass p s / tiltNormalizer p q s
      rw [hY,hZ]
      field_simp [hNorm.ne',hmass.ne']
      ring
    · change y*z = q*upMass p s / tiltNormalizer p q s
      rw [hY,hZ]
      field_simp [hNorm.ne',hmass.ne'] <;> ring
  revert hpmf
  generalize hitSignLaw y z hy hz = P
  generalize geometricTilt p q s hp hq = Q
  intro h
  cases P; cases Q; congr

/-- At the deletion threshold the normalized geometric mixture is an exact
boundary witness for the two local SPEX divergences. -/
theorem spex_local_threshold_attained {θ p x β : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (hx : 0 < x) (hβ : β = 1 / rowDeletion θ p x) :
    ∃ y ∈ Ioo (0 : ℝ) 1, ∃ z ∈ Ioo p (1-p),
      β*x*binaryKL y (Real.exp (-x)) < θ ∧ spexA p x β y z = θ ∧ spexB p x β y z = 1 := by
  let q := Real.exp (-x)
  have hql : q ∈ Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by linarith)⟩
  obtain ⟨S, _, hS⟩ := rowDeletion_unique_smooth_tilt hθ hθ₁ hp hp₁
  let s := S x
  have ⟨hs, hψ, hF, hmax⟩ := hS x hx
  change s ∈ Ioo 0 (1/2) at hs
  change tiltStationarity θ p q s = 0 at hψ
  change rowDeletion θ p x = x * normalizedLogMoment θ p q s at hF
  have hFpos : 0 < rowDeletion θ p x := by
    rw [hF]
    have h := hmax 0 (by constructor <;> norm_num) hs.1.ne
    rw [normalizedLogMoment_zero, mul_zero] at h
    exact h
  have hβpos : 0 < β := hβ ▸ one_div_pos.mpr hFpos
  let b := θ+s*(1-θ)
  have hb : 0 < b := by dsimp [b]; have h := hs.1; positivity
  have hcritical : β*x*logMoment p s q = b := by
    have h : β * rowDeletion θ p x = 1 := by
      rw [hβ, one_div, inv_mul_cancel₀ hFpos.ne']
    rw [hF] at h
    change β*(x*(logMoment p s q / b)) = 1 at h
    rw [← mul_div_assoc, ← mul_div_assoc] at h
    simpa only [one_mul, ← mul_assoc] using (div_eq_iff hb.ne').mp h
  have hpP : p ∈ Ioo 0 1 := ⟨hp, by linarith⟩
  have hpQ : 1-p ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
  have ⟨hu,hd,hNorm⟩ := geometricMasses_pos (s := s) hpP hql
  have hmass := add_pos hu hd
  let y := q*(upMass p s+downMass p s) / tiltNormalizer p q s
  let z := upMass p s / (upMass p s+downMass p s)
  have hy : y ∈ Ioo 0 1 := by
    refine ⟨div_pos (mul_pos hql.1 hmass) hNorm, (div_lt_one hNorm).mpr ?_⟩
    rw [normalizer_eq]
    linarith [hql.2]
  have hz : z ∈ Ioo p (1-p) := by
    constructor
    · refine hp₁.trans ((lt_div_iff₀ hmass).mpr ?_)
      linarith [upMass_gt_downMass hp hp₁ hs.2]
    · apply (div_lt_iff₀ hmass).mpr
      have hL : 0 < logLikelihoodStep p := Real.log_pos ((one_lt_div hp).mpr (by linarith))
      have hExp : Real.exp (-s * logLikelihoodStep p) < Real.exp (s * logLikelihoodStep p) :=
        Real.exp_lt_exp.mpr (by nlinarith [mul_pos hs.1 hL])
      have hscaled := mul_lt_mul_of_pos_left hExp (mul_pos hp hpQ.1)
      dsimp [upMass, downMass]
      nlinarith only [hscaled]
  have hyI : y ∈ Icc 0 1 := ⟨hy.1.le,hy.2.le⟩
  have hzI : z ∈ Icc 0 1 := ⟨hp.le.trans hz.1.le,hz.2.le.trans hpQ.2.le⟩
  let P := hitSignLaw y z hyI hzI
  let R := geometricTilt p q s hpP hql
  have hPR : P = R := hitSignLaw_eq_geometricTilt hpP hql hyI hzI rfl rfl
  have hm := mixture_kl P (s := s) hpP hql
  dsimp only at hm
  rw [hitSignLaw_kl y z q (1-p) hyI hzI hql hpQ,
    hitSignLaw_kl y z q p hyI hzI hql hpP, hPR, klNats_self _ (geometricTilt_pos p q s hpP hql),
    zero_add] at hm
  have hsum : (1-s)*spexA p x β y z + s*spexB p x β y z = b := by
    unfold spexA spexB
    change (1-s)*(β*x*(binaryKL y q + y*binaryKL z (1-p))) +
      s*(β*x*(binaryKL y q + y*binaryKL z p)) = b
    rw [← hcritical, ← hm]
    ring
  have hstation : b * logMomentSlope p q s = (1-θ) * logMoment p s q := sub_eq_zero.mp hψ
  have hl : β*x*logMomentSlope p q s = 1-θ := by
    apply (mul_right_cancel₀ hb.ne')
    calc
      (β*x*logMomentSlope p q s)*b = β*x*(b*logMomentSlope p q s) := by ring
      _ = (1-θ)*(β*x*logMoment p s q) := by rw [hstation]; ring
      _ = _ := by rw [hcritical]
  have hdifference : spexB p x β y z - spexA p x β y z = 1-θ := by
    rw [spex_difference hpP, ← hl]
    unfold logMomentSlope
    dsimp [y,z]
    field_simp [hNorm.ne',hmass.ne']
    ring
  have hAz : spexA p x β y z = θ := by dsimp [b] at hsum; nlinarith [hsum, hdifference]
  have hBz : spexB p x β y z = 1 := by linarith
  have hanti := spexA_strictAnti hp hp₁ hx hβpos hy.1
  have hadmit := hanti ⟨hz.1.le,hz.2.le⟩
    ⟨by linarith,le_rfl⟩ hz.2
  have hAq : spexA p x β y (1-p) = β*x*binaryKL y q :=
    by simp [spexA, q, binaryKL_self hpQ]
  rw [hAq, hAz] at hadmit
  exact ⟨y,hy,z,hz,hadmit,hAz,hBz⟩

private theorem spexB_strictMono {p x β y : ℝ} (hp : 0 < p) (hp₁ : p < 1/2) (hx : 0 < x)
    (hβ : 0 < β) (hy : 0 < y) : StrictMonoOn (spexB p x β y) (Icc p (1-p)) := by
  have hp' : p ∈ Ioo 0 1 := ⟨hp, by linarith⟩
  have hder {z : ℝ} (hz : z ∈ Icc p (1-p)) :
      HasDerivAt (spexB p x β y)
        (β*x*y * (Real.log (z/p) - Real.log ((1-z)/(1-p)))) z := by
    have h := binaryKL_hasDerivAt (show z ∈ Ioo 0 1 from
      ⟨hp.trans_le hz.1, hz.2.trans_lt (by linarith)⟩) hp'
    convert ((hasDerivAt_const z (binaryKL y (Real.exp (-x)))).add (h.const_mul y)).const_mul
      (β*x) using 1
    · rfl
    · simp only [zero_add]
      ring
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun z hz =>
    (hder hz).continuousAt.continuousWithinAt)
  intro z hz
  rw [interior_Icc] at hz
  rw [(hder ⟨hz.1.le,hz.2.le⟩).deriv]
  have hP : 0 < 1-p := by linarith
  have hpos : 0 < (1-z)/(1-p) := div_pos (by linarith [hz.2]) hP
  have hlt : (1-z)/(1-p) < z/p := by
    rw [div_lt_div_iff₀ hP hp]
    nlinarith [hz.1]
  exact mul_pos (by positivity) (sub_pos.mpr (Real.log_lt_log hpos hlt))

/-- The local threshold conditions from the manuscript, before imposing the
separate global information inequality. -/
def spexLocalStrict (θ p x β : ℝ) : Prop :=
  ∀ y ∈ Icc (0 : ℝ) 1, β*x*binaryKL y (Real.exp (-x)) < θ →
    θ < spexA p x β y p ∧ ∃ z ∈ Ioo p (1-p), spexA p x β y z = θ ∧ 1 < spexB p x β y z

/-- The local KL conditions hold precisely above the single-letter deletion
threshold. The endpoint witness also rules out all smaller multipliers. -/
theorem spex_local_threshold_iff {θ p x β : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 0 < p) (hp₁ : p < 1/2) (hx : 0 < x) (hβ : 0 < β) :
    spexLocalStrict θ p x β ↔ 1 / rowDeletion θ p x < β := by
  constructor
  · intro hlocal
    by_contra! hbelow
    let β₀ := 1 / rowDeletion θ p x
    have hβ₀ : 0 < β₀ := hβ.trans_le hbelow
    obtain ⟨y,hy,z,hz,hD,hA,hB⟩ := spex_local_threshold_attained hθ hθ₁ hp hp₁ hx
      (show β₀ = 1 / rowDeletion θ p x from rfl)
    let γ := β / β₀
    have hγ : 0 < γ := div_pos hβ hβ₀
    have hγ₁ : γ ≤ 1 := (div_le_one hβ₀).mpr hbelow
    have hscale : γ*β₀ = β := div_mul_cancel₀ _ hβ₀.ne'
    have hD' : β*x*binaryKL y (Real.exp (-x)) < θ := by
      calc
        _ = γ*(β₀*x*binaryKL y (Real.exp (-x))) := by rw [← mul_assoc, ← mul_assoc, hscale]
        _ < γ*θ := mul_lt_mul_of_pos_left hD hγ
        _ ≤ θ := mul_le_of_le_one_left hθ.le hγ₁
    have hA' : spexA p x β y z = γ*θ := by
      rw [← hA]
      unfold spexA
      rw [← mul_assoc, ← mul_assoc, hscale]
    have hB' : spexB p x β y z = γ := by
      rw [← mul_one γ, ← hB]
      unfold spexB
      rw [← mul_assoc, ← mul_assoc, hscale]
    obtain ⟨_,w,hw,hwA,hwB⟩ := hlocal y ⟨hy.1.le,hy.2.le⟩ hD'
    have hAz : spexA p x β y z ≤ θ := hA'.trans_le (mul_le_of_le_one_left hθ.le hγ₁)
    have hzI : z ∈ Icc p (1-p) := ⟨hz.1.le,hz.2.le⟩
    have hwI : w ∈ Icc p (1-p) := ⟨hw.1.le,hw.2.le⟩
    have hwz : w ≤ z := by
      by_contra! hzw
      have h := spexA_strictAnti hp hp₁ hx hβ hy.1 hzI hwI hzw
      rw [hwA] at h
      exact hAz.not_gt h
    have h := (spexB_strictMono hp hp₁ hx hβ hy.1).monotoneOn hwI hzI hwz
    exact hwB.not_ge (h.trans (hB'.trans_le hγ₁))
  · intro habove
    obtain ⟨s,hs,_,hΔ,hall⟩ := spex_local_threshold_above hθ hθ₁ hp hp₁ hx habove
    intro y hy hlet
    obtain ⟨_,hAp,h⟩ := hall y hy hlet
    obtain ⟨z, ⟨hz,hzA,hzB⟩, _⟩ := h
    refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right (div_nonneg ?_ ?_)) hAp, z,hz,hzA,?_⟩
    · exact add_nonneg (mul_nonneg hs.1.le (by linarith)) hΔ.le
    · linarith [hs.2]
    · exact (lt_add_of_pos_right _ (div_pos hΔ hs.1)).trans_le hzB

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
