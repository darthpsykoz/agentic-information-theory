import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! Scalar divergence identities and bounds for the sparse-parity model. -/

open Set Real
open scoped Interval

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-- The decreasing quotient in Lemma 1, including its value at zero. -/
def reverseQuotient (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..1, s / (1 + s * t)

private theorem denom_pos {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : -1 < t) :
    0 < 1 + s * t := by
  rcases le_total 0 t with h | h
  · nlinarith only [mul_nonneg hs.1 h]
  · have hst := mul_le_mul_of_nonpos_right hs.2 h
    linarith

private theorem quotient_continuous {t : ℝ} (ht : -1 < t) :
    ContinuousOn (fun s : ℝ => s / (1 + s*t)) (Icc 0 1) :=
  continuous_id.continuousOn.div (continuous_const.add
    (continuous_id.mul continuous_const)).continuousOn
    (fun s hs => (denom_pos hs ht).ne')

theorem reverseQuotient_pos {t : ℝ} (ht : -1 < t) : 0 < reverseQuotient t := by
  unfold reverseQuotient
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (continuousOn_const (c := (0 : ℝ))) (quotient_continuous ht)
    (fun s hs => div_nonneg hs.1.le (denom_pos (Ioc_subset_Icc_self hs) ht).le)
    ⟨1, by norm_num, div_pos zero_lt_one (denom_pos (by norm_num : (1 : ℝ) ∈ Icc 0 1) ht)⟩
  simpa using h

theorem reverseQuotient_strictAnti : StrictAntiOn reverseQuotient (Ioi (-1 : ℝ)) := by
  intro t ht u hu htu
  have ht' : -1 < t := ht
  have hu' : -1 < u := hu
  have hcomp (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) 1) : s / (1 + s*u) < s / (1 + s*t) := by
    apply (div_lt_div_iff₀ (denom_pos (Ioc_subset_Icc_self hs) hu')
      (denom_pos (Ioc_subset_Icc_self hs) ht')).2
    exact mul_lt_mul_of_pos_left (by nlinarith only [mul_lt_mul_of_pos_left htu hs.1]) hs.1
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (quotient_continuous hu') (quotient_continuous ht')
    (fun s hs => (hcomp s hs).le) ⟨1, by norm_num, hcomp 1 (by norm_num)⟩

@[simp] theorem reverseQuotient_zero : reverseQuotient 0 = 1/2 := by
  simp only [reverseQuotient, mul_zero, add_zero, div_one, integral_id]
  norm_num

/-- The exact identity on (-1,infinity), including t=0. -/
theorem reverseQuotient_identity {t : ℝ} (ht : -1 < t) :
    -log (1+t)+t = t^2 * reverseQuotient t := by
  have hint : IntervalIntegrable (fun s : ℝ => t^2 * (s / (1+s*t))) MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul (quotient_continuous ht)).intervalIntegrable_of_Icc (by norm_num)
  have hderiv (s : ℝ) (hs : s ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun x : ℝ => -log (1+x*t)+x*t) (t^2 * (s / (1+s*t))) s := by
    have hp := denom_pos (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hs) ht
    have hd : HasDerivAt (fun x : ℝ => 1+x*t) t s := by
      simpa using ((hasDerivAt_id s).mul_const t).const_add 1
    have h := (hd.log hp.ne').neg.add ((hasDerivAt_id s).mul_const t)
    have he : -(t / (1+s*t))+1*t = t^2 * (s / (1+s*t)) := by
      rw [← mul_div_assoc]
      apply (eq_div_iff hp.ne').2
      calc
        _ = -(t / (1+s*t) * (1+s*t)) + t*(1+s*t) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hp.ne']; ring
    rw [← he]
    exact h
  rw [reverseQuotient, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- The sharp quadratic envelope over t ≥ -a and its exact coefficient. -/
theorem reverseQuadratic {a t : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ht : -a ≤ t) :
    -log (1+t)+t ≤ reverseQuotient (-a) * t^2 ∧
      reverseQuotient (-a) = (-log (1-a)-a)/a^2 := by
  have hleft : -1 < -a := by linarith [ha.2]
  have hright : -1 < t := hleft.trans_le ht
  have hmono := reverseQuotient_strictAnti.antitoneOn
    (show -a ∈ Ioi (-1 : ℝ) from hleft) (show t ∈ Ioi (-1 : ℝ) from hright) ht
  constructor
  · rw [reverseQuotient_identity hright, mul_comm (t^2)]
    exact mul_le_mul_of_nonneg_right hmono (sq_nonneg t)
  · have h := reverseQuotient_identity hleft
    rw [← sub_eq_add_neg, ← sub_eq_add_neg, neg_sq] at h
    apply (eq_div_iff (pow_ne_zero 2 ha.1.ne')).2
    rw [mul_comm]
    exact h.symm

/-- The forward-KL bound in Theorems 1 and 5 retains the t=-1 endpoint. -/
theorem forwardQuadratic {t : ℝ} (ht : -1 ≤ t) :
    (1 + t) * log (1+t) - t ≤ t^2 := by
  rcases ht.eq_or_lt with rfl | ht
  · norm_num
  · have hp : 0 < 1+t := by linarith
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hp.le
    linarith only [h, show (1+t)*(1+t-1)-t = t^2 by ring]

/-- The exact interactive penalty in terms of the correlation parameter. -/
def reversePenalty (ρ : ℝ) : ℝ := -log (1-ρ)-ρ

theorem reversePenalty_pos {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    0 < reversePenalty ρ := by
  have h := (reverseQuadratic hρ le_rfl).2
  rw [reversePenalty, ← (eq_div_iff (pow_ne_zero 2 hρ.1.ne')).mp h]
  apply mul_pos (reverseQuotient_pos _) (pow_pos hρ.1 2)
  linarith [hρ.2]

theorem reverseQuadratic_correlation {ρ u : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hu : -1 ≤ u) :
    -log (1+ρ*u)+ρ*u ≤ reversePenalty ρ * u^2 := by
  have hu' : -ρ ≤ ρ*u := by nlinarith only [mul_le_mul_of_nonneg_left hu hρ.1.le]
  obtain ⟨h, heq⟩ := reverseQuadratic hρ hu'
  rw [heq, mul_pow] at h
  have hc : ((-log (1-ρ)-ρ)/ρ^2) * (ρ^2*u^2) = reversePenalty ρ * u^2 := by
    unfold reversePenalty
    field_simp [hρ.1.ne']
  exact h.trans_eq hc

/-- The theorem's Fano expression for the binary divergence against uniform guessing. -/
def binaryDivergence (p q : ℝ) : ℝ :=
  p * log (p/q) + (1-p)*log ((1-p)/(1-q))

def binaryEntropyNats (p : ℝ) : ℝ :=
  -p * log p - (1-p)*log (1-p)

theorem forwardGuessing_identity {N : ℝ} (hN : 2 ≤ N) :
    binaryDivergence (2/3) (1/N) = log N - binaryEntropyNats (1/3) - (1/3)*log (N-1) := by
  have hp : 0 < N := by linarith
  have hm : 0 < N-1 := by linarith
  unfold binaryDivergence binaryEntropyNats
  rw [show (1 : ℝ)-(1/3) = 2/3 by norm_num, show (1 : ℝ)-(2/3) = 1/3 by norm_num,
    show (1 : ℝ)-1/N = (N-1)/N by field_simp]
  rw [log_div (by norm_num) (by positivity), log_div (by norm_num) (div_ne_zero hm.ne' hp.ne'),
    log_div hm.ne' hp.ne', log_div one_ne_zero hp.ne', log_one]
  ring

theorem forwardGuessing_two :
    binaryDivergence (2/3) (1/2) = (5/3)*log 2-log 3 := by
  rw [forwardGuessing_identity (N := 2) le_rfl]
  unfold binaryEntropyNats
  rw [show (1 : ℝ)-1/3 = 2/3 by norm_num, log_div one_ne_zero (by norm_num),
    log_div (by norm_num) (by norm_num)]
  simp only [log_one, zero_sub, show (2 : ℝ)-1 = 1 by norm_num]
  ring

theorem reverseGuessing_two :
    binaryDivergence (1/2) (2/3) = log 3-(3/2)*log 2 := by
  unfold binaryDivergence
  rw [show (1 : ℝ)-1/2 = 1/2 by norm_num, show (1 : ℝ)-2/3 = 1/3 by norm_num]
  have hp : log ((1/2 : ℝ)/(2/3)) = log 3-2*log 2 := by
    rw [log_div (by norm_num) (by norm_num), log_div one_ne_zero (by norm_num),
      log_div (by norm_num) (by norm_num), log_one]
    ring
  have hq : log ((1/2 : ℝ)/(1/3)) = log 3-log 2 := by
    rw [log_div (by norm_num) (by norm_num), log_div one_ne_zero (by norm_num),
      log_div one_ne_zero (by norm_num), log_one]
    ring
  rw [hp, hq]
  ring

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
