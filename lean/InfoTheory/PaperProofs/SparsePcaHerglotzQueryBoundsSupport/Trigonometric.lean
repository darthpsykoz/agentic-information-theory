import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.Boundary
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! The deterministic trigonometric estimate before the Gaussian rotation. -/

open Complex MeasureTheory Polynomial Set Real
open scoped BigOperators Topology Interval ComplexConjugate

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-- The reflected root, with zero roots included as zero summands after
taking imaginary parts. Including zero roots only increases the mass
used for the degree bound. -/
def reflectRoot (ζ : ℂ) : ℂ := if 1 ≤ ‖ζ‖ then ζ⁻¹ else conj ζ

theorem reflectRoot_norm (ζ : ℂ) : ‖reflectRoot ζ‖ ≤ 1 := by
  unfold reflectRoot
  split
  · rw [norm_inv]
    exact inv_le_one_of_one_le₀ ‹1 ≤ ‖ζ‖›
  · rw [Complex.norm_conj]
    exact le_of_lt (not_le.mp ‹¬ 1 ≤ ‖ζ‖›)

private theorem unit_ne_zero {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  apply norm_pos_iff.mp
  rw [hz]
  norm_num

private theorem conj_unit {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  apply (mul_eq_one_iff_eq_inv₀ (unit_ne_zero hz)).1
  rw [mul_comm, Complex.mul_conj', hz]
  norm_num

/-- Each root term contributes exactly half the imaginary part of its
Cayley term on the unit circle. -/
theorem reflectRoot_imaginary {z ζ : ℂ} (hz : ‖z‖ = 1) (hn : z ≠ ζ) :
    -(z/(z-ζ)).im = ((1+reflectRoot ζ*z)/(1-reflectRoot ζ*z)).im / 2 := by
  have hz0 := unit_ne_zero hz
  have hn' := sub_ne_zero.mpr hn
  by_cases hζ : 1 ≤ ‖ζ‖
  · have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hζ)
    rw [reflectRoot, if_pos hζ]
    have hd : 1-ζ⁻¹*z = -(z-ζ)/ζ := by field_simp [hζ0]; ring
    have hdn : 1-ζ⁻¹*z ≠ 0 := by rw [hd]; exact div_ne_zero (neg_ne_zero.mpr hn') hζ0
    have he : (1+ζ⁻¹*z)/(1-ζ⁻¹*z) = 1-2*(z/(z-ζ)) := by
      rw [hd]
      field_simp [hζ0, hn']
      <;> ring
    rw [he]
    simp [Complex.mul_im]
    <;> ring
  · rw [reflectRoot, if_neg hζ]
    have hc : conj (ζ/z) = conj ζ*z := by
      rw [div_eq_mul_inv, map_mul, map_inv₀, conj_unit hz, inv_inv]
    have hdn : 1-ζ/z ≠ 0 := by
      have he : 1-ζ/z = (z-ζ)/z := by field_simp [hz0]
      rw [he]
      exact div_ne_zero hn' hz0
    have hdn' : 1-conj ζ*z ≠ 0 := by
      rw [← hc, ← map_one (conj : ℂ →+* ℂ), ← map_sub]
      intro h
      apply hdn
      have hh := congrArg (conj : ℂ →+* ℂ) h
      simpa using hh
    have he : (1+conj ζ*z)/(1-conj ζ*z) = 2*conj (z/(z-ζ))-1 := by
      have hq : z/(z-ζ) = 1/(1-ζ/z) := by field_simp [hz0, hn', hdn]
      rw [hq, map_div₀, map_one, map_sub, map_one, hc]
      field_simp [hdn']
      <;> ring
    rw [he, Complex.sub_im, Complex.mul_im, Complex.conj_im]
    norm_num
    <;> ring

private theorem circle_one_derivative (θ : ℝ) :
    HasDerivAt (circleMap 0 1) (circleMap 0 1 θ * I) θ := by
  have hh := ((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp
  have he : circleMap 0 1 = fun x : ℝ => Complex.exp ((x : ℂ)*I) := by
    funext x
    simp [circleMap]
  rw [he]
  simpa using hh

private theorem circle_one_norm (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by
  rw [norm_circleMap_zero, abs_one]

private theorem trig_log_derivative {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (P : ℂ[X]) {D : ℕ} (hD : 1 ≤ D)
    (he : ∀ θ, P.eval (circleMap 0 1 θ) = circleMap 0 1 θ^D * (h θ : ℂ))
    {θ : ℝ} (hn : h θ ≠ 0) :
    deriv h θ / h θ = -(circleMap 0 1 θ * (P.derivative.eval (circleMap 0 1 θ) /
      P.eval (circleMap 0 1 θ))).im := by
  let z := circleMap 0 1 θ
  have hz := unit_ne_zero (circle_one_norm θ)
  have hhc : (h θ : ℂ) ≠ 0 := by exact_mod_cast hn
  have hx := (P.hasDerivAt z).comp θ (circle_one_derivative θ)
  have hy := ((circle_one_derivative θ).pow D).mul ((hh θ).hasDerivAt.ofReal_comp)
  have heq : (fun t : ℝ => P.eval (circleMap 0 1 t)) =
      (fun t : ℝ => circleMap 0 1 t ^ D * (h t : ℂ)) := funext he
  change HasDerivAt (fun t => P.eval (circleMap 0 1 t)) _ θ at hx
  rw [heq] at hx
  have hd := hx.unique hy
  have hzpow : z^(D-1)*z = z^D := by
    rw [← pow_succ, Nat.sub_add_cancel hD]
  have hder : P.derivative.eval z * (z*I) =
      (D : ℂ)*z^D * I * (h θ : ℂ) + z^D * ((deriv h θ : ℝ) : ℂ) := by
    change P.derivative.eval z * (z*I) =
      (D : ℂ)*z^(D-1)*(z*I) * (h θ : ℂ) + z^D*((deriv h θ : ℝ) : ℂ) at hd
    rw [show (D : ℂ)*z^(D-1)*(z*I) = (D : ℂ)*(z^(D-1)*z)*I by ring, hzpow] at hd
    exact hd
  have hder' : I*(z*(P.derivative.eval z/P.eval z)) =
      I*(D : ℂ) + (deriv h θ / h θ : ℝ) := by
    rw [Complex.ofReal_div, he θ]
    change I*(z*(P.derivative.eval z/(z^D*(h θ : ℂ)))) =
      I*(D : ℂ) + ((deriv h θ : ℝ) : ℂ)/(h θ : ℂ)
    calc
      _ = I*(z*P.derivative.eval z)/(z^D*(h θ : ℂ)) := by ring
      _ = _ := by
        apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hz) hhc)).2
        calc
          I*(z*P.derivative.eval z) = P.derivative.eval z*(z*I) := by ring
          _ = _ := by rw [hder]; field_simp [hhc]; ring
  have hre := congrArg Complex.re hder'
  simpa [Complex.mul_re] using hre.symm

/-- Turning the multiset of complex roots into an indexed finite list. -/
private def polynomialRoot (P : ℂ[X]) (i : Fin P.roots.toList.length) : ℂ := P.roots.toList.get i

private theorem polynomial_roots_sum (P : ℂ[X]) (f : ℂ → ℂ) :
    (P.roots.map f).sum = ∑ i, f (polynomialRoot P i) := by
  rw [← Multiset.sum_map_toList, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
  rfl

private theorem trig_tail_ae {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (P : ℂ[X]) (hP : P ≠ 0) {D : ℕ} (hD : 1 ≤ D)
    (he : ∀ θ, P.eval (circleMap 0 1 θ) = circleMap 0 1 θ^D * (h θ : ℂ))
    (u : ℝ) (hu : 0 < u) :
    ∀ᵐ θ : ℝ ∂volume, |deriv h θ| > u*|h θ| →
      2*u ≤ ‖rootHerglotz (fun i => reflectRoot (polynomialRoot P i)) (circleMap 0 1 θ)‖ := by
  have hzcount : {θ : ℝ | P.eval (circleMap 0 1 θ) = 0}.Countable := by
    apply ((P.roots.toFinset.finite_toSet.countable).preimage_circleMap 0 one_ne_zero).mono
    intro θ hθ
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hθ)
  have hae := measure_eq_zero_iff_ae_notMem.mp (hzcount.measure_zero volume)
  filter_upwards [hae] with θ hp hlarge
  let z := circleMap 0 1 θ
  have hp0 : P.eval z ≠ 0 := hp
  have hp' : h θ ≠ 0 := by
    intro h0
    exact hp0 (by rw [he θ, h0, Complex.ofReal_zero, mul_zero])
  have hpoly : z * (P.derivative.eval z / P.eval z) =
      ∑ i, z/(z-polynomialRoot P i) := by
    rw [(IsAlgClosed.splits P).eval_derivative_div_eval_of_ne_zero hp0, polynomial_roots_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hterm (i : Fin P.roots.toList.length) : z ≠ polynomialRoot P i := by
    intro hz
    have hr : polynomialRoot P i ∈ P.roots := Multiset.mem_toList.mp (List.get_mem _ _)
    exact hp0 ((Polynomial.mem_roots hP).mp (hz ▸ hr))
  have hid := trig_log_derivative hh P hD he hp'
  change deriv h θ / h θ = -(z * (P.derivative.eval z / P.eval z)).im at hid
  rw [hpoly, Complex.im_sum, ← Finset.sum_neg_distrib] at hid
  have hsum : (∑ i, -(z/(z-polynomialRoot P i)).im) =
      (∑ i, ((1+reflectRoot (polynomialRoot P i)*z)/(1-reflectRoot (polynomialRoot P i)*z)).im)/2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun i _ => reflectRoot_imaginary (circle_one_norm θ) (hterm i))
  rw [hsum, ← Complex.im_sum] at hid
  have htU : u < |deriv h θ / h θ| := by
    rw [abs_div]
    exact (lt_div_iff₀ (abs_pos.mpr hp')).2 hlarge
  rw [hid, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htU
  simpa [rootHerglotz, z, mul_comm u 2] using ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).1 htU).le.trans (Complex.abs_im_le_norm _)

/-- The exact angular inequality for a real trigonometric curve represented
by a complex polynomial of degree at most 2D. This is the deterministic
inequality integrated over the Gaussian pair in Theorem 1. -/
theorem trigonometric_boundary_tail {h : ℝ → ℝ} (hh : Differentiable ℝ h)
    (P : ℂ[X]) (hP : P ≠ 0) {D : ℕ} (hD : 1 ≤ D) (hdeg : P.natDegree ≤ 2*D)
    (he : ∀ θ, P.eval (circleMap 0 1 θ) = circleMap 0 1 θ^D * (h θ : ℂ))
    {u : ℝ} (hu : 0 < u) :
    (∫ θ in (0 : ℝ)..2*π, {θ : ℝ | |deriv h θ| > u*|h θ|}.indicator 1 θ) /
      (2*π) ≤ 2*(D : ℝ)/(u+D) := by
  let L := P.roots.toList.length
  let a : Fin L → ℂ := fun i => reflectRoot (polynomialRoot P i)
  let E : Set ℝ := {θ : ℝ | |deriv h θ| > u*|h θ|}
  let B : Set ℝ := {θ : ℝ | 2*u ≤ ‖rootHerglotz a (circleMap 0 1 θ)‖}
  have hπ : 0 < 2*π := by positivity [Real.pi_pos]
  have hmE : MeasurableSet E := measurableSet_lt
    (measurable_const.mul (continuous_abs.measurable.comp hh.continuous.measurable))
    (continuous_abs.measurable.comp (measurable_deriv h))
  have hmB : MeasurableSet B := measurableSet_le measurable_const
    ((rootHerglotz_measurable a).comp (continuous_circleMap 0 1).measurable).norm
  have hind {A : Set ℝ} (hm : MeasurableSet A) :
      IntervalIntegrable (A.indicator (1 : ℝ → ℝ)) volume 0 (2*π) := by
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 (2*π) := intervalIntegrable_const
    apply hc.mono_fun' (measurable_const.indicator hm).aestronglyMeasurable
    apply ae_of_all
    intro θ
    change ‖A.indicator (fun _ : ℝ => (1 : ℝ)) θ‖ ≤ 1
    by_cases hh : θ ∈ A
    · rw [indicator_of_mem hh]
      change ‖(1 : ℝ)‖ ≤ 1
      simp
    · rw [indicator_of_notMem hh, norm_zero]
      norm_num
  have hle : ∀ᵐ θ : ℝ ∂volume, E.indicator (1 : ℝ → ℝ) θ ≤ B.indicator (1 : ℝ → ℝ) θ := by
    filter_upwards [trig_tail_ae hh P hP hD he u hu] with θ hθ
    by_cases hE : θ ∈ E
    · have hB : θ ∈ B := hθ hE
      rw [indicator_of_mem hE, indicator_of_mem hB]
    · rw [indicator_of_notMem hE]
      exact indicator_nonneg (s := B) (f := (1 : ℝ → ℝ)) (fun _ _ => by norm_num) θ
  have hbound := rootHerglotz_boundary_tail a (fun i => reflectRoot_norm _) (v := 2*u) (by positivity)
  have hLn : L ≤ 2*D := by simpa [L, (IsAlgClosed.splits P).natDegree_eq_card_roots] using hdeg
  have hL : (L : ℝ) ≤ 2*(D : ℝ) := by exact_mod_cast hLn
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hD)
  calc
    _ ≤ (∫ θ in (0 : ℝ)..2*π, B.indicator (1 : ℝ → ℝ) θ)/(2*π) :=
      div_le_div_of_nonneg_right (intervalIntegral.integral_mono_ae hπ.le (hind hmE) (hind hmB) hle) hπ.le
    _ ≤ 2*(L : ℝ)/(2*u+L) := hbound
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [mul_le_mul_of_nonneg_right hL hu.le]

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
