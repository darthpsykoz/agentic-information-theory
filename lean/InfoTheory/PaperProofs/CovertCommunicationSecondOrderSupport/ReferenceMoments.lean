import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceKL

/-! Moments of the actual sparse reference log-likelihood increments. -/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I : Type*} [Fintype Z] [Fintype I]

/-- Expectation of a real function on a finite probability space. -/
def finiteMean (P : ProbDist Z) (f : Z → ℝ) : ℝ := ∑ z, P.pmf z * f z

/-- The variance of the given score under its actual finite law. -/
def finiteVariance (P : ProbDist Z) (f : Z → ℝ) : ℝ :=
  finiteMean P (fun z => (f z - finiteMean P f)^2)

/-- The absolute third moment about the mean of the given score. -/
def finiteThirdCentered (P : ProbDist Z) (f : Z → ℝ) : ℝ :=
  finiteMean P (fun z => |f z - finiteMean P f|^3)

private theorem finiteMean_abs_le (P : ProbDist Z) (f g : Z → ℝ) (h : ∀ z, |f z| ≤ g z) :
    |finiteMean P f| ≤ finiteMean P g := by
  unfold finiteMean
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [abs_mul, abs_of_nonneg (P.nonneg z)]
  exact mul_le_mul_of_nonneg_left (h z) (P.nonneg z)

private theorem finiteMean_mono (P : ProbDist Z) (f g : Z → ℝ) (h : ∀ z, f z ≤ g z) :
    finiteMean P f ≤ finiteMean P g :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (P.nonneg z)

private theorem finiteMean_const_mul (P : ProbDist Z) (c : ℝ) (f : Z → ℝ) :
    finiteMean P (fun z => c * f z) = c * finiteMean P f := by
  simp only [finiteMean, Finset.mul_sum, mul_left_comm c]

private theorem finiteMean_sub (P : ProbDist Z) (f g : Z → ℝ) :
    finiteMean P (fun z => f z - g z) = finiteMean P f - finiteMean P g := by
  simp only [finiteMean, mul_sub, Finset.sum_sub_distrib]

private theorem finiteVariance_eq_second_sub (P : ProbDist Z) (f : Z → ℝ) :
    finiteVariance P f = finiteMean P (fun z => f z ^ 2) - (finiteMean P f)^2 := by
  let mean := finiteMean P f
  have he (z : Z) : P.pmf z * (f z - mean)^2 = P.pmf z * f z^2 -
      (2 * mean) * (P.pmf z * f z) + mean^2 * P.pmf z := by ring
  change (∑ z, P.pmf z * (f z - mean)^2) = (∑ z, P.pmf z * f z^2) - mean^2
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_one, mul_one]
  change (∑ z, P.pmf z * f z^2) - 2 * mean * mean + mean^2 = _
  ring

theorem finiteVariance_nonneg (P : ProbDist Z) (f : Z → ℝ) : 0 ≤ finiteVariance P f :=
  Finset.sum_nonneg fun z _ => mul_nonneg (P.nonneg z) (sq_nonneg _)

private theorem mean_sq_le_second (P : ProbDist Z) (f : Z → ℝ) :
    finiteMean P f ^ 2 ≤ finiteMean P (fun z => (f z)^2) := by
  have h := finiteVariance_nonneg P f
  rw [finiteVariance_eq_second_sub] at h
  exact sub_nonneg.mp h

private theorem logTilt_error {t e : ℝ} (he : e ≤ 1 / 2) (ht : |t| ≤ e) :
    |Real.log (1 + t) - t| ≤ 2 * |t|^2 := by
  have hs := log_quadratic_remainder (ht.trans he)
  have hpow : 2 * |t|^3 ≤ |t|^2 := by
    have hh := mul_nonneg (sq_nonneg |t|) (show 0 ≤ 1 - 2 * |t| by linarith)
    nlinarith only [hh]
  calc
    _ = |(Real.log (1 + t) - t + t^2/2) - t^2/2| := by congr 1; ring
    _ ≤ |Real.log (1 + t) - t + t^2/2| + |t^2/2| := abs_sub _ _
    _ ≤ 2 * |t|^2 := by
      rw [abs_of_nonneg (by positivity : 0 ≤ t^2/2)]
      have hpow' : 2 * |t|^3 ≤ t^2 := by simpa only [sq_abs] using hpow
      rw [sq_abs]
      linarith only [hpow', hs, sq_nonneg t]

private theorem logTilt_abs {t e : ℝ} (he : e ≤ 1 / 2) (ht : |t| ≤ e) :
    |Real.log (1 + t)| ≤ 2 * |t| := by
  have hb := logTilt_error he ht
  have hpow := mul_nonneg (abs_nonneg t) (show 0 ≤ 1 - 2 * |t| by linarith)
  calc
    _ = |(Real.log (1+t) - t) + t| := by congr 1; ring
    _ ≤ |Real.log (1+t) - t| + |t| := abs_add_le _ _
    _ ≤ _ := by nlinarith only [hb, hpow]

private theorem logTilt_second_error {t e : ℝ} (he : e ≤ 1 / 2) (ht : |t| ≤ e) :
    |Real.log (1+t)^2 - t^2| ≤ 6 * e * t^2 := by
  have hL := logTilt_abs he ht
  have hD := logTilt_error he ht
  have hS : |Real.log (1+t) + t| ≤ 3 * |t| := by
    exact (abs_add_le _ _).trans (by linarith)
  calc
    _ = |Real.log (1+t)-t| * |Real.log (1+t)+t| := by rw [← abs_mul]; congr 1; ring
    _ ≤ (2 * |t|^2) * (3 * e) := by
      refine mul_le_mul hD (hS.trans (by linarith)) (abs_nonneg _) (by positivity)
    _ = _ := by rw [sq_abs]; ring

private theorem logTilt_second_error_tilted {t e : ℝ} (he : e ≤ 1 / 2) (ht : |t| ≤ e) :
    |(1+t) * Real.log (1+t)^2 - t^2| ≤ 10 * e * t^2 := by
  have ha := logTilt_abs he ht
  have hL2 : Real.log (1+t)^2 ≤ 4*t^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs, mul_pow, sq_abs] at h
    norm_num at h
    exact h
  calc
    _ = |(Real.log (1+t)^2 - t^2) + t * Real.log (1+t)^2| := by congr 1; ring
    _ ≤ |Real.log (1+t)^2 - t^2| + |t * Real.log (1+t)^2| := abs_add_le _ _
    _ ≤ 6 * e * t^2 + e * (4*t^2) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.log (1+t)))]
      exact add_le_add (logTilt_second_error he ht)
        (mul_le_mul ht hL2 (sq_nonneg _) ((abs_nonneg t).trans ht))
    _ = _ := by ring

/-- Mean, variance, and centered absolute third moment of a single log tilt
under the innocent row and under the same row multiplied by the density tilt.
The bounds retain their dependence on the tilt size even when it tends to zero. -/
theorem referenceIncrement_moments (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) (n : ℕ) (m : I → ℕ) {e : ℝ}
    (he₀ : 0 ≤ e) (he : e ≤ 1 / 2) (ht : ∀ z, |referenceScore Q₀ Q n m z| ≤ e) :
    let t := referenceScore Q₀ Q n m
    let L (z : Z) := Real.log (1 + t z)
    let v := finiteMean Q₀ (fun z => (t z)^2)
    let P := referenceMarginal Q₀ Q hQ₀ n m (fun z => (ht z).trans he)
    |finiteMean Q₀ L + v/2| ≤ 2*e*v ∧ |finiteMean P L - v/2| ≤ 4*e*v ∧
    |finiteVariance Q₀ L - v| ≤ 16*e*v ∧ |finiteVariance P L - v| ≤ 16*e*v ∧
    finiteThirdCentered Q₀ L ≤ 24*e*v ∧ finiteThirdCentered P L ≤ 24*e*v := by
  intro t L v P
  have hc : finiteMean Q₀ t = 0 := referenceScore_centered Q₀ Q hQ₀ n m
  have hv₀ : 0 ≤ v := Finset.sum_nonneg fun z _ => mul_nonneg (Q₀.nonneg z) (sq_nonneg _)
  have hv : v ≤ e^2 := by
    have hh (z : Z) : (t z)^2 ≤ e^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (t z)) (ht z) 2
    have h := finiteMean_mono Q₀ (fun z => (t z)^2) (fun _ => e^2) hh
    change (finiteMean Q₀ fun z => t z ^ 2) ≤ e^2
    simpa only [finiteMean, ← Finset.sum_mul, Q₀.sum_one, one_mul] using h
  have he2 : e^2 ≤ e/2 := by nlinarith only [mul_nonneg he₀ (sub_nonneg.mpr he)]
  have hCube (z : Z) : |t z|^3 ≤ e * (t z)^2 := by
    rw [pow_succ, sq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (ht z) (sq_nonneg _)
  have hPmean (f : Z → ℝ) : finiteMean P f = finiteMean Q₀ (fun z => (1+t z) * f z) := by
    unfold finiteMean
    apply Finset.sum_congr rfl
    intro z _
    change Q₀.pmf z * (1+t z) * f z = _
    ring
  have hmean₀ : |finiteMean Q₀ L + v/2| ≤ 2*e*v := by
    have h := finiteMean_abs_le Q₀ (fun z => L z - t z + (t z)^2/2)
      (fun z => (2*e) * (t z)^2) (fun z =>
        (log_quadratic_remainder ((ht z).trans he)).trans (by linarith only [hCube z]))
    have hEq : finiteMean Q₀ (fun z => L z - t z + (t z)^2/2) = finiteMean Q₀ L + v/2 := by
      have hterm (z : Z) : Q₀.pmf z * (L z - t z + (t z)^2/2) =
          Q₀.pmf z * L z - Q₀.pmf z * t z + (Q₀.pmf z * (t z)^2)/2 := by ring
      simp_rw [finiteMean, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
      change finiteMean Q₀ L - finiteMean Q₀ t + v/2 = _
      rw [hc, sub_zero]
      rfl
    rwa [hEq, finiteMean_const_mul] at h
  have hmean₁ : |finiteMean P L - v/2| ≤ 4*e*v := by
    have h := finiteMean_abs_le Q₀ (fun z => (1+t z)*L z - t z - (t z)^2/2)
      (fun z => (4*e) * (t z)^2) (fun z =>
        (tilted_log_quadratic ((ht z).trans he)).trans (by linarith only [hCube z]))
    have hEq : finiteMean Q₀ (fun z => (1+t z)*L z - t z - (t z)^2/2) = finiteMean P L - v/2 := by
      simp_rw [finiteMean_sub, div_eq_mul_inv, mul_comm ((t _)^2) ((2 : ℝ)⁻¹), finiteMean_const_mul]
      rw [← hPmean, hc, sub_zero]
      ring
    rwa [hEq, finiteMean_const_mul] at h
  have hm₀ : |finiteMean Q₀ L| ≤ 3*v := by
    have h := abs_le.mp hmean₀
    have hmul := mul_nonneg hv₀ (sub_nonneg.mpr he)
    rw [abs_le]
    constructor <;> nlinarith only [h.1, h.2, hmul, hv₀]
  have hm₁ : |finiteMean P L| ≤ 3*v := by
    have h := abs_le.mp hmean₁
    have hmul := mul_nonneg hv₀ (sub_nonneg.mpr he)
    rw [abs_le]
    constructor <;> nlinarith only [h.1, h.2, hmul, hv₀]
  have hmSq {u : ℝ} (hu : |u| ≤ 3*v) : u^2 ≤ 5*e*v := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at h1
    have h2 := mul_nonneg hv₀ (show 0 ≤ e/2 - v by linarith)
    have h3 := mul_nonneg he₀ hv₀
    nlinarith only [h1, h2, h3]
  have hsecond₀ : |finiteMean Q₀ (fun z => (L z)^2) - v| ≤ 6*e*v := by
    have h := finiteMean_abs_le Q₀ (fun z => (L z)^2-(t z)^2)
      (fun z => (6*e) * (t z)^2) (fun z => logTilt_second_error he (ht z))
    rwa [finiteMean_sub, finiteMean_const_mul] at h
  have hsecond₁ : |finiteMean P (fun z => (L z)^2) - v| ≤ 10*e*v := by
    have h := finiteMean_abs_le Q₀ (fun z => (1+t z)*(L z)^2-(t z)^2)
      (fun z => (10*e) * (t z)^2) (fun z => logTilt_second_error_tilted he (ht z))
    rwa [finiteMean_sub, ← hPmean, finiteMean_const_mul] at h
  have hvar (R : ProbDist Z) (hm : |finiteMean R L| ≤ 3*v)
      (hsecond : |finiteMean R (fun z => (L z)^2) - v| ≤ 10*e*v) :
      |finiteVariance R L - v| ≤ 16*e*v := by
    have h := abs_le.mp hsecond
    rw [finiteVariance_eq_second_sub, abs_le]
    constructor <;> linarith only [h.1, h.2, hmSq hm, sq_nonneg (finiteMean R L), mul_nonneg he₀ hv₀]
  have hsecond₀' : |finiteMean Q₀ (fun z => (L z)^2) - v| ≤ 10*e*v := by
    exact hsecond₀.trans (by nlinarith only [mul_nonneg he₀ hv₀])
  have hthird (R : ProbDist Z) (hm : |finiteMean R L| ≤ 3*v)
      (hsecond : |finiteMean R (fun z => (L z)^2) - v| ≤ 10*e*v) :
      finiteThirdCentered R L ≤ 24*e*v := by
    have hcent (z : Z) : |L z - finiteMean R L| ≤ 4*e := by
      calc
        _ ≤ |L z| + |finiteMean R L| := abs_sub _ _
        _ ≤ 2*|t z| + 3*v := add_le_add (logTilt_abs he (ht z)) hm
        _ ≤ _ := by linarith [ht z]
    have hpoint (z : Z) : |L z - finiteMean R L|^3 ≤ (4*e) * (L z - finiteMean R L)^2 := by
      rw [pow_succ, sq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hcent z) (sq_nonneg _)
    have hb := finiteMean_mono R _ _ hpoint
    rw [finiteMean_const_mul] at hb
    change finiteThirdCentered R L ≤ 4 * e * finiteVariance R L at hb
    have hv6 : finiteVariance R L ≤ 6*v := by
      rw [finiteVariance_eq_second_sub]
      have hg := (abs_le.mp hsecond).2
      nlinarith only [hg, sq_nonneg (finiteMean R L), mul_nonneg hv₀ (sub_nonneg.mpr he)]
    exact hb.trans (by
      have h := mul_le_mul_of_nonneg_left hv6 (show 0 ≤ 4*e by positivity)
      nlinarith only [h])
  exact ⟨hmean₀, hmean₁, hvar Q₀ hm₀ hsecond₀', hvar P hm₁ hsecond₁,
    hthird Q₀ hm₀ hsecond₀', hthird P hm₁ hsecond₁⟩

/-- The exact mean of a sum on the existing i.i.d. product probability space. -/
theorem finiteMean_iid_sum (P : ProbDist Z) (f : Z → ℝ) (n : ℕ) :
    finiteMean (iidDist P n) (fun x => ∑ j, f (x j)) = n * finiteMean P f := by
  simp_rw [finiteMean, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [iidDist_sum_coord]
  simp [nsmul_eq_mul, ← Finset.mul_sum]

/-- The exact variance of the sum under the same product law, by the zero
cross terms of the centered independent increments. -/
theorem finiteVariance_iid_sum (P : ProbDist Z) (f : Z → ℝ) (n : ℕ) :
    finiteVariance (iidDist P n) (fun x => ∑ j, f (x j)) = n * finiteVariance P f := by
  classical
  let g (z : Z) := f z - finiteMean P f
  have hzero : ∑ z, P.pmf z * g z = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul, finiteMean, sub_self]
  unfold finiteVariance
  rw [finiteMean_iid_sum]
  have hEq (x : Fin n → Z) : (∑ j, f (x j)) - (n : ℝ) * finiteMean P f = ∑ j, g (x j) := by
    simp [g, Finset.sum_sub_distrib, nsmul_eq_mul]
  simp_rw [hEq]
  change (∑ x, (iidDist P n).pmf x * (∑ j, g (x j))^2) = (n : ℝ) * ∑ z, P.pmf z * (g z)^2
  have hs (x : Fin n → Z) : (iidDist P n).pmf x * (∑ j, g (x j))^2 =
      ∑ i, ∑ j, (iidDist P n).pmf x * (g (x i) * g (x j)) := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  simp_rw [hs]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin n → Z, (iidDist P n).pmf x * (g (x i) * g (x j)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ _ : Fin n, ∑ z, P.pmf z * (g z)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simpa only [← sq] using iidDist_sum_coord P (fun z => g z * g z) i
      · intro j _ hne
        rw [iidDist_sum_two_coords P g g hne.symm, hzero, zero_mul]
      · simp
    _ = _ := by simp [nsmul_eq_mul]

/-- A full-support finite innocent alphabet bounds the largest tilt in terms
of the actual reference radius. The constant is uniform as the radius shrinks. -/
theorem referenceTilt_bound_by_radius (Q₀ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z) :
    ∃ C > 0, ∀ (Q : I → ProbDist Z) (n : ℕ), 0 < n → ∀ (m : I → ℕ) z,
      |referenceScore Q₀ Q n m z| ≤ C * referenceRadius Q₀ Q n m / Real.sqrt n := by
  let C := 1 + ∑ z, (Real.sqrt (Q₀.pmf z))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, fun Q n hn m z => ?_⟩
  let r := referenceRadius Q₀ Q n m
  let t := referenceScore Q₀ Q n m
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hc : 0 < Real.sqrt (Q₀.pmf z) := Real.sqrt_pos.mpr (hQ₀ z)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h₁ : Q₀.pmf z * (t z)^2 ≤ ∑ x, Q₀.pmf x * (t x)^2 :=
    Finset.single_le_sum (fun x _ => mul_nonneg (Q₀.nonneg x) (sq_nonneg _)) (Finset.mem_univ _)
  have h₂ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg n : 0 ≤ (n : ℝ)))
  have hr2 : r^2 = (n : ℝ) * ∑ x, Q₀.pmf x * (t x)^2 := referenceRadius_sq Q₀ Q hn m
  rw [← hr2, Real.sqrt_sq hr, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_mul (Q₀.nonneg z),
    Real.sqrt_sq_eq_abs] at h₂
  have hcinv : (Real.sqrt (Q₀.pmf z))⁻¹ ≤ C := by
    have hsum := Finset.single_le_sum (f := fun x => (Real.sqrt (Q₀.pmf x))⁻¹)
      (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) (Finset.mem_univ z)
    dsimp [C]
    linarith
  have hnorm : Real.sqrt (Q₀.pmf z) * |t z| ≤ r / Real.sqrt n := by
    apply (le_div_iff₀ hs).mpr
    simpa only [mul_comm _ (Real.sqrt (n : ℝ))] using h₂
  have heq : |t z| = (Real.sqrt (Q₀.pmf z))⁻¹ * (Real.sqrt (Q₀.pmf z) * |t z|) := by
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  change |t z| ≤ C * r / Real.sqrt n
  rw [heq, mul_div_assoc]
  exact mul_le_mul hcinv hnorm (by positivity) hC.le

/-- On the actual sparse product and innocent product, the log-likelihood
mean and variance have their printed leading terms. The third-moment bound
is for the sum of the individual centered third moments. -/
theorem referenceLogLikelihood_moments (Q₀ : ProbDist Z) (Q : I → ProbDist Z)
    (hQ₀ : ∀ z, 0 < Q₀.pmf z) {n : ℕ} (hn : 0 < n) (m : I → ℕ) {e : ℝ}
    (he₀ : 0 ≤ e) (he : e ≤ 1 / 2) (ht : ∀ z, |referenceScore Q₀ Q n m z| ≤ e) :
    let r := referenceRadius Q₀ Q n m
    let L (z : Z) := Real.log (1 + referenceScore Q₀ Q n m z)
    let score (x : Fin n → Z) := ∑ j, L (x j)
    let P := referenceMarginal Q₀ Q hQ₀ n m (fun z => (ht z).trans he)
    let N := iidDist Q₀ n
    let G := iidDist P n
    |finiteMean N score + r^2/2| ≤ 2*e*r^2 ∧ |finiteMean G score - r^2/2| ≤ 4*e*r^2 ∧
    |finiteVariance N score - r^2| ≤ 16*e*r^2 ∧ |finiteVariance G score - r^2| ≤ 16*e*r^2 ∧
    (n : ℝ)*finiteThirdCentered Q₀ L ≤ 24*e*r^2 ∧ (n : ℝ)*finiteThirdCentered P L ≤ 24*e*r^2 := by
  intro r L score P N G
  let v := finiteMean Q₀ (fun z => (referenceScore Q₀ Q n m z)^2)
  have hr : r^2 = (n : ℝ) * v := referenceRadius_sq Q₀ Q hn m
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := referenceIncrement_moments Q₀ Q hQ₀ n m he₀ he ht
  change |finiteMean (iidDist Q₀ n) (fun x => ∑ j, L (x j)) + r^2/2| ≤ 2*e*r^2 ∧
    |finiteMean (iidDist P n) (fun x => ∑ j, L (x j)) - r^2/2| ≤ 4*e*r^2 ∧
    |finiteVariance (iidDist Q₀ n) (fun x => ∑ j, L (x j)) - r^2| ≤ 16*e*r^2 ∧
    |finiteVariance (iidDist P n) (fun x => ∑ j, L (x j)) - r^2| ≤ 16*e*r^2 ∧
    (n : ℝ)*finiteThirdCentered Q₀ L ≤ 24*e*r^2 ∧ (n : ℝ)*finiteThirdCentered P L ≤ 24*e*r^2
  simp only [finiteMean_iid_sum, finiteVariance_iid_sum, hr]
  have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hAbs (x y C : ℝ) (h : |x - y| ≤ C * v) :
      |(n : ℝ)*x - (n : ℝ)*y| ≤ C * ((n : ℝ)*v) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hn₀, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left h hn₀
  refine ⟨?_, ?_, hAbs _ _ _ h₂, hAbs _ _ _ h₃, ?_, ?_⟩
  · have h := hAbs (finiteMean Q₀ L) (-(v/2)) (2*e) (by simpa [sub_neg_eq_add] using h₀)
    convert h using 2; ring
  · have h := hAbs (finiteMean P L) (v/2) (4*e) h₁
    convert h using 2; ring
  · exact (mul_le_mul_of_nonneg_left h₄ hn₀).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left h₅ hn₀).trans_eq (by ring)

/-- With one active row, the general reference radius is exactly the binary
radius `w √(χ²/n)` used in Appendix A(3). -/
theorem referenceRadius_binary (Q₀ Q₁ : ProbDist Z) (hQ₀ : ∀ z, 0 < Q₀.pmf z)
    (n w : ℕ) :
    referenceRadius Q₀ (fun _ : Fin 1 => Q₁) n (fun _ => w) =
      (w : ℝ) * Real.sqrt (chiSqDivergence Q₁ Q₀ / n) := by
  let d (z : Z) := Q₁.pmf z / Q₀.pmf z - 1
  have hχ : chiSqDivergence Q₁ Q₀ = ∑ z, Q₀.pmf z * (d z)^2 := by
    unfold chiSqDivergence
    apply Finset.sum_congr rfl
    intro z _
    rw [if_neg (not_le.mpr (hQ₀ z))]
    dsimp [d]
    field_simp [(hQ₀ z).ne']
  have hχ₀ : 0 ≤ chiSqDivergence Q₁ Q₀ := by
    rw [hχ]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (Q₀.nonneg z) (sq_nonneg _)
  unfold referenceRadius
  simp only [Fin.sum_univ_one]
  change Real.sqrt (∑ z, Q₀.pmf z * ((w : ℝ) * d z / Real.sqrt n)^2) = _
  have he (z : Z) : Q₀.pmf z * ((w : ℝ) * d z / Real.sqrt n)^2 =
      ((w : ℝ) / Real.sqrt n)^2 * (Q₀.pmf z * (d z)^2) := by ring
  simp_rw [he, ← Finset.mul_sum, ← hχ]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_div hχ₀]
  ring

end
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
