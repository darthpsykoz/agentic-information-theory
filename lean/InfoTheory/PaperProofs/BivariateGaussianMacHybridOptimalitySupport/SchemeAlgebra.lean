import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ConverseAlgebra

/-! The asymmetric hybrid scheme, its discriminant, and its power balance. -/

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

noncomputable def v (ρ p : ℝ) : ℝ := (tStar ρ p-1)/2
noncomputable def c (ρ p : ℝ) : ℝ := Real.sqrt (p-v ρ p)
noncomputable def K₀ (ρ p : ℝ) : ℝ := ((u ρ p-1)/a ρ+2*v ρ p/b ρ)/2
noncomputable def γ (ρ p : ℝ) : ℝ := ((u ρ p-1)/a ρ-2*v ρ p/b ρ)/2
private noncomputable def σCoefficient (ρ p : ℝ) : ℝ :=
  2*a ρ*(ρ+u ρ p)/(b ρ*u ρ p^2)
noncomputable def gainSum (ρ p : ℝ) : ℝ := σCoefficient ρ p * c ρ p
noncomputable def Δ (ρ p : ℝ) : ℝ := gainSum ρ p^2-4*γ ρ p
noncomputable def g₁ (ρ p : ℝ) : ℝ := (gainSum ρ p+Real.sqrt (Δ ρ p))/2
noncomputable def g₂ (ρ p : ℝ) : ℝ := (gainSum ρ p-Real.sqrt (Δ ρ p))/2
noncomputable def q₁ (ρ p : ℝ) : ℝ := K₀ ρ p - g₁ ρ p^2
noncomputable def q₂ (ρ p : ℝ) : ℝ := K₀ ρ p - g₂ ρ p^2
noncomputable def d₁ (ρ p : ℝ) : ℝ := (c ρ p-g₁ ρ p)/Real.sqrt (q₁ ρ p)
noncomputable def d₂ (ρ p : ℝ) : ℝ := (c ρ p-g₂ ρ p)/Real.sqrt (q₂ ρ p)
noncomputable def Ω (ρ p : ℝ) : ℝ := b ρ*u ρ p^2-a ρ*u ρ p-a ρ*ρ

private theorem denominators_pos {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    0 < a ρ ∧ 0 < b ρ ∧ 0 < u ρ p ∧ 0 < ρ+u ρ p := by
  have ha : 0 < a ρ := by unfold a; positivity
  have hb : 0 < b ρ := by unfold b; linarith
  have hC : 0 < C ρ p := mul_pos ha (by positivity)
  have hu : 0 < u ρ p := Real.sqrt_pos.mpr (div_pos (mul_pos ha hC) hb)
  exact ⟨ha, hb, hu, add_pos h₀ hu⟩

private theorem C_reduced {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    C ρ p = b ρ * u ρ p ^ 2 / a ρ := by
  obtain ⟨ha,hb,-,-⟩ := denominators_pos h₀ h₁ hp
  rw [u_sq h₀ h₁ hp]
  field_simp [ha.ne', hb.ne']

private theorem p_reduced {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p) :
    p = (b ρ*u ρ p^2/(a ρ^2)-1)/2 := by
  obtain ⟨ha,-,-,-⟩ := denominators_pos h₀ h₁ hp
  have h := C_reduced h₀ h₁ hp
  unfold C at h
  field_simp [ha.ne'] at h ⊢
  linarith only [h]

private theorem v_reduced {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : v ρ p = Ω ρ p/(2*a ρ*(ρ+u ρ p)) := by
  obtain ⟨ha,-,-,hs⟩ := denominators_pos h₀ h₁ hp
  have hv := (outer_value_high h₀ h₁ hp hh).1
  have hlt : 1 < C ρ p/(ρ+u ρ p) := by
    unfold tStar at hv
    rcases lt_max_iff.mp hv with h | h
    · exact (lt_irrefl _ h).elim
    · exact h
  unfold v tStar Ω
  rw [max_eq_right hlt.le, C_reduced h₀ h₁ hp]
  field_simp [ha.ne', hs.ne']
  ring

private theorem omega_pos {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : 0 < Ω ρ p := by
  obtain ⟨-,-,hu,-⟩ := denominators_pos h₀ h₁ hp
  have hub := (hybrid_branch_threshold h₀ h₁ hp).1.mp hh
  have he : Ω ρ p = (b ρ*u ρ p-2)*(u ρ p+1)+(2-a ρ*ρ) := by unfold Ω a b; ring
  rw [he]
  apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hub) (by positivity))
  unfold a
  nlinarith only [h₀, h₁, mul_pos h₀ (sub_pos.mpr h₁)]

private theorem u_gt_one {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : 1 < u ρ p := by
  obtain ⟨-,-,hu,-⟩ := denominators_pos h₀ h₁ hp
  have hub := (hybrid_branch_threshold h₀ h₁ hp).1.mp hh
  unfold b at hub
  nlinarith only [hub, mul_pos h₀ hu]

theorem analog_square_reduced {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) :
    p-v ρ p = b ρ*u ρ p^2*(u ρ p-1)/(2*a ρ^2*(ρ+u ρ p)) := by
  obtain ⟨ha,-,-,hs⟩ := denominators_pos h₀ h₁ hp
  calc
    _ = (b ρ*u ρ p^2/(a ρ^2)-1)/2-Ω ρ p/(2*a ρ*(ρ+u ρ p)) :=
      congrArg₂ (· - ·) (p_reduced h₀ h₁ hp) (v_reduced h₀ h₁ hp hh)
    _ = _ := by
      unfold Ω
      field_simp [ha.ne', hs.ne']
      unfold a b
      ring

theorem analog_sq {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : c ρ p^2 = p-v ρ p := by
  unfold c
  apply Real.sq_sqrt
  rw [analog_square_reduced h₀ h₁ hp hh]
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  exact div_nonneg (mul_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sub_nonneg.mpr (u_gt_one h₀ h₁ hp hh).le))
    (by positivity)

/-- The scalar starting identities in Lemma 3. -/
theorem scheme_base_identities {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) :
    1 < u ρ p ∧ 0 < Ω ρ p ∧ 2*v ρ p = Ω ρ p/(a ρ*(ρ+u ρ p)) ∧
      c ρ p^2 = b ρ*u ρ p^2*(u ρ p-1)/(2*a ρ^2*(ρ+u ρ p)) := by
  refine ⟨u_gt_one h₀ h₁ hp hh, omega_pos h₀ h₁ hp hh, ?_,
    (analog_sq h₀ h₁ hp hh).trans (analog_square_reduced h₀ h₁ hp hh)⟩
  obtain ⟨ha,-,-,hs⟩ := denominators_pos h₀ h₁ hp
  rw [v_reduced h₀ h₁ hp hh]
  field_simp [ha.ne', hs.ne']

private theorem sigma_sq {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : gainSum ρ p^2 = σCoefficient ρ p^2 *
      (b ρ*u ρ p^2*(u ρ p-1)/(2*a ρ^2*(ρ+u ρ p))) := by
  rw [gainSum, mul_pow, (scheme_base_identities h₀ h₁ hp hh).2.2.2]

/-- The discriminant identity in Lemma 3(a). -/
theorem discriminant_formula {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) :
    Δ ρ p = 2*(b ρ*u ρ p+ρ)*Ω ρ p/(a ρ*b ρ*u ρ p^2*(ρ+u ρ p)) := by
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  unfold Δ γ
  rw [sigma_sq h₀ h₁ hp hh, v_reduced h₀ h₁ hp hh]
  unfold σCoefficient Ω
  field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
  unfold a b
  ring

private theorem discriminant_pos {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : 0 < Δ ρ p := by
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  have ho := omega_pos h₀ h₁ hp hh
  rw [discriminant_formula h₀ h₁ hp hh]
  positivity

/-- The two printed gains are the two roots with the asserted sum and product. -/
theorem gain_sum_product {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : g₁ ρ p+g₂ ρ p = gainSum ρ p ∧ g₁ ρ p*g₂ ρ p = γ ρ p := by
  have hr := Real.sq_sqrt (discriminant_pos h₀ h₁ hp hh).le
  unfold Δ at hr
  unfold g₁ g₂
  constructor
  · ring
  · unfold Δ
    nlinarith only [hr]

private theorem gain_sum_sq {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : g₁ ρ p^2+g₂ ρ p^2 = gainSum ρ p^2-2*γ ρ p := by
  obtain ⟨hs, hg⟩ := gain_sum_product h₀ h₁ hp hh
  nlinarith only [congrArg (fun z : ℝ => z^2) hs, hg]

/-- The two quantizer identities in Lemma 3(b). -/
theorem quantizer_sum_product {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) :
    q₁ ρ p + q₂ ρ p = 2*(u ρ p-1)*Ω ρ p/(a ρ*b ρ*u ρ p^2) ∧
      q₁ ρ p*q₂ ρ p = (u ρ p-1)*(b ρ*u ρ p-2)*Ω ρ p/(a ρ^2*b ρ^2*u ρ p^2) := by
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  have hg := (gain_sum_product h₀ h₁ hp hh).2
  have hg₂ := gain_sum_sq h₀ h₁ hp hh
  have hsum : q₁ ρ p+q₂ ρ p = 2*K₀ ρ p-(gainSum ρ p^2-2*γ ρ p) := by
    unfold q₁ q₂
    linarith only [hg₂]
  have hprod : q₁ ρ p*q₂ ρ p = K₀ ρ p^2-K₀ ρ p*(gainSum ρ p^2-2*γ ρ p)+γ ρ p^2 := by
    calc
      _ = K₀ ρ p^2-K₀ ρ p*(g₁ ρ p^2+g₂ ρ p^2)+(g₁ ρ p*g₂ ρ p)^2 := by
        unfold q₁ q₂
        ring
      _ = _ := by rw [hg₂, hg]
  constructor
  · rw [hsum, sigma_sq h₀ h₁ hp hh]
    unfold K₀ γ σCoefficient
    rw [v_reduced h₀ h₁ hp hh]
    unfold Ω
    field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
    unfold a b
    ring
  · rw [hprod, sigma_sq h₀ h₁ hp hh]
    unfold K₀ γ σCoefficient
    rw [v_reduced h₀ h₁ hp hh]
    unfold Ω
    field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
    unfold a b
    ring

/-- For strictly super-threshold power, the two Gaussian quantizer parameters are positive. -/
theorem quantizers_pos {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) : 0 < q₁ ρ p ∧ 0 < q₂ ρ p := by
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  have h₁' := sub_pos.mpr (u_gt_one h₀ h₁ hp hh.le)
  have h₂' := sub_pos.mpr ((hybrid_branch_threshold h₀ h₁ hp).2.mp hh)
  have h₃' := omega_pos h₀ h₁ hp hh.le
  obtain ⟨hsum, hprod⟩ := quantizer_sum_product h₀ h₁ hp hh.le
  have hx : 0 < q₁ ρ p+q₂ ρ p := by rw [hsum]; positivity
  have hy : 0 < q₁ ρ p*q₂ ρ p := by rw [hprod]; positivity
  rcases (mul_pos_iff.mp hy) with h | h
  · exact h
  · exfalso
    linarith only [hx, h.1, h.2]

/-- Lemma 3(c), verified by the symmetric polynomial reduction in the appendix. -/
theorem digital_power_balance {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) : d₁ ρ p^2+d₂ ρ p^2 = 2*v ρ p := by
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  obtain ⟨hq₁,hq₂⟩ := quantizers_pos h₀ h₁ hp hh
  obtain ⟨hg,hgp⟩ := gain_sum_product h₀ h₁ hp hh.le
  have hgs := gain_sum_sq h₀ h₁ hp hh.le
  have hsymmetric : (c ρ p-g₁ ρ p)^2*q₂ ρ p+(c ρ p-g₂ ρ p)^2*q₁ ρ p =
      K₀ ρ p*(2*c ρ p^2-2*c ρ p*(g₁ ρ p+g₂ ρ p)+(g₁ ρ p^2+g₂ ρ p^2))-
      c ρ p^2*(g₁ ρ p^2+g₂ ρ p^2)+2*c ρ p*(g₁ ρ p*g₂ ρ p)*(g₁ ρ p+g₂ ρ p)-
      2*(g₁ ρ p*g₂ ρ p)^2 := by unfold q₁ q₂; ring
  unfold d₁ d₂
  rw [div_pow, div_pow, Real.sq_sqrt hq₁.le, Real.sq_sqrt hq₂.le]
  -- Multiply through by the strictly positive quantizer parameters.
  have hmain : (c ρ p-g₁ ρ p)^2*q₂ ρ p+(c ρ p-g₂ ρ p)^2*q₁ ρ p =
      2*v ρ p*(q₁ ρ p*q₂ ρ p) := by
    rw [hsymmetric, hg, hgs, hgp,
      (quantizer_sum_product h₀ h₁ hp hh.le).2]
    have hcs : c ρ p*gainSum ρ p = σCoefficient ρ p*c ρ p^2 := by unfold gainSum; ring
    have hcsγ : 2*c ρ p*γ ρ p*gainSum ρ p = 2*γ ρ p*(c ρ p*gainSum ρ p) := by ring
    rw [show 2*c ρ p*gainSum ρ p = 2*(c ρ p*gainSum ρ p) by ring, hcsγ, hcs,
      sigma_sq h₀ h₁ hp hh.le, (scheme_base_identities h₀ h₁ hp hh.le).2.2.2]
    unfold K₀ γ σCoefficient
    rw [v_reduced h₀ h₁ hp hh.le]
    unfold Ω
    field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
    unfold a b
    ring
  apply (mul_right_cancel₀ (mul_ne_zero hq₁.ne' hq₂.ne'))
  calc
    _ = (c ρ p-g₁ ρ p)^2*q₂ ρ p+(c ρ p-g₂ ρ p)^2*q₁ ρ p := by
      field_simp [hq₁.ne', hq₂.ne']
    _ = _ := hmain

/-- The exact average-power clause of Proposition 1 in the normalized units. -/
theorem scheme_average_power {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) :
    ((c ρ p^2+d₁ ρ p^2)+(c ρ p^2+d₂ ρ p^2))/2 = p := by
  linarith only [analog_sq h₀ h₁ hp hh.le, digital_power_balance h₀ h₁ hp hh]

/-- The numerator of the excess conditional variance of a single auxiliary,
using the exact received variance `u t⋆`. -/
noncomputable def individualNumerator (ρ p g q : ℝ) : ℝ :=
  q^2*(u ρ p*tStar ρ p) - (a ρ*c ρ p*q+c ρ p-g)^2

private noncomputable def auxiliaryA (ρ p : ℝ) : ℝ :=
  u ρ p*(b ρ*u ρ p+2*ρ)*(b ρ*u ρ p-2)*Ω ρ p/(2*b ρ*a ρ^3*(ρ+u ρ p))

private noncomputable def auxiliaryB (ρ p : ℝ) : ℝ :=
  -2*(b ρ*u ρ p-2)*Ω ρ p/(u ρ p*b ρ*a ρ)

private theorem tStar_reduced {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) : tStar ρ p = b ρ*u ρ p^2/(a ρ*(ρ+u ρ p)) := by
  obtain ⟨ha,-,-,hs⟩ := denominators_pos h₀ h₁ hp
  have hv : tStar ρ p = 1+2*v ρ p := by unfold v; ring
  rw [hv, v_reduced h₀ h₁ hp hh]
  unfold Ω
  field_simp [ha.ne', hs.ne']
  ring

private theorem individual_linear {ρ p g q : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) (hq : q = K₀ ρ p-g^2)
    (hg : g^2 = gainSum ρ p*g-γ ρ p) :
    individualNumerator ρ p g q = auxiliaryA ρ p+auxiliaryB ρ p*c ρ p*g := by
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  let L := (u ρ p-1)/a ρ
  let e := 1+a ρ*c ρ p^2*σCoefficient ρ p
  let H := u ρ p*tStar ρ p
  let A := H*(L^2-c ρ p^2*σCoefficient ρ p^2*γ ρ p)-c ρ p^2*u ρ p^2+e^2*γ ρ p
  let B := H*(-2*L*σCoefficient ρ p+c ρ p^2*σCoefficient ρ p^3)+2*u ρ p*e-e^2*σCoefficient ρ p
  have hK : K₀ ρ p+γ ρ p = L := by unfold K₀ γ L; ring
  have hq' : q = L-σCoefficient ρ p*c ρ p*g := by rw [hq, hg, gainSum, ← hK]; ring
  have hlin : a ρ*c ρ p*q+c ρ p-g = c ρ p*u ρ p-e*g := by
    have hmul : a ρ*L = u ρ p-1 := by dsimp [L]; field_simp [ha.ne']
    calc
      _ = c ρ p*(1+a ρ*L)-e*g := by rw [hq']; unfold e; ring
      _ = _ := by rw [hmul, show 1+(u ρ p-1)=u ρ p by ring]
  have hAB : individualNumerator ρ p g q = A+B*c ρ p*g := by
    unfold individualNumerator A B H
    rw [hlin, hq']
    unfold gainSum at hg
    linear_combination
      ((u ρ p*tStar ρ p)*(σCoefficient ρ p*c ρ p)^2-e^2) * hg
  have hc := (scheme_base_identities h₀ h₁ hp hh).2.2.2
  have hA : A = auxiliaryA ρ p := by
    unfold A H L e auxiliaryA γ
    rw [tStar_reduced h₀ h₁ hp hh, v_reduced h₀ h₁ hp hh, hc]
    unfold σCoefficient Ω
    field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
    unfold a b
    ring
  have hB : B = auxiliaryB ρ p := by
    unfold B H L e auxiliaryB
    rw [tStar_reduced h₀ h₁ hp hh, hc]
    unfold σCoefficient Ω
    field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
    unfold a b
    ring
  rw [hAB, hA, hB]

/-- Exact symmetric determinant numerators for the two individual conditions.
The last, weighted sum is used to recover the unscaled numerators in Lemma 3(d). -/
theorem individual_numerator_identities {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ ≤ p) :
    let B₁ := individualNumerator ρ p (g₁ ρ p) (q₁ ρ p)
    let B₂ := individualNumerator ρ p (g₂ ρ p) (q₂ ρ p)
    let E := b ρ*u ρ p-2
    B₁+B₂ = E*Ω ρ p*(u ρ p^2*E+2*a ρ*(b ρ*u ρ p+ρ))/(a ρ^3*b ρ*u ρ p*(ρ+u ρ p)) ∧
      B₁*B₂ = u ρ p^2*E^4*Ω ρ p^2/(4*a ρ^6*b ρ^2*(ρ+u ρ p)^2) ∧
      q₁ ρ p*B₂+q₂ ρ p*B₁ = (u ρ p-1)*E^2*Ω ρ p^2/(a ρ^4*b ρ^2*u ρ p*(ρ+u ρ p)) := by
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  obtain ⟨hgs,hgp⟩ := gain_sum_product h₀ h₁ hp hh
  have hg₁ : g₁ ρ p^2 = gainSum ρ p*g₁ ρ p-γ ρ p := by
    rw [← hgs, ← hgp]
    ring
  have hg₂ : g₂ ρ p^2 = gainSum ρ p*g₂ ρ p-γ ρ p := by
    rw [← hgs, ← hgp]
    ring
  have hq₁ : q₁ ρ p = (K₀ ρ p+γ ρ p)-gainSum ρ p*g₁ ρ p := by unfold q₁; rw [hg₁]; ring
  have hq₂ : q₂ ρ p = (K₀ ρ p+γ ρ p)-gainSum ρ p*g₂ ρ p := by unfold q₂; rw [hg₂]; ring
  have hL : K₀ ρ p+γ ρ p = (u ρ p-1)/a ρ := by unfold K₀ γ; ring
  have h₁' := individual_linear h₀ h₁ hp hh (show q₁ ρ p = _ from rfl) hg₁
  have h₂' := individual_linear h₀ h₁ hp hh (show q₂ ρ p = _ from rfl) hg₂
  have hc := (scheme_base_identities h₀ h₁ hp hh).2.2.2
  have hcs : c ρ p*gainSum ρ p = σCoefficient ρ p*c ρ p^2 := by unfold gainSum; ring
  dsimp only
  rw [h₁', h₂']
  refine ⟨?_,?_,?_⟩
  · calc
      _ = 2*auxiliaryA ρ p+auxiliaryB ρ p*(c ρ p*gainSum ρ p) := by rw [← hgs]; ring
      _ = _ := by
        rw [hcs, hc]
        unfold auxiliaryA auxiliaryB σCoefficient
        field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
        unfold Ω a b
        ring
  · calc
      _ = auxiliaryA ρ p^2+auxiliaryA ρ p*auxiliaryB ρ p*(c ρ p*gainSum ρ p)+
          auxiliaryB ρ p^2*c ρ p^2*γ ρ p := by rw [← hgs, ← hgp]; ring
      _ = _ := by
        rw [hcs, hc]
        unfold auxiliaryA auxiliaryB σCoefficient γ
        rw [v_reduced h₀ h₁ hp hh]
        unfold Ω
        field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
        unfold a b
        ring
  · calc
      _ = auxiliaryA ρ p*(2*(K₀ ρ p+γ ρ p)-gainSum ρ p^2)+
          auxiliaryB ρ p*(c ρ p*gainSum ρ p)*(K₀ ρ p+γ ρ p-2*γ ρ p) := by
        rw [hq₁, hq₂, ← hgs, ← hgp]
        ring
      _ = _ := by
        rw [show K₀ ρ p+γ ρ p-2*γ ρ p = K₀ ρ p-γ ρ p by ring, hL,
          show K₀ ρ p-γ ρ p = 2*v ρ p/b ρ by unfold K₀ γ; ring,
          sigma_sq h₀ h₁ hp hh, hcs, hc, v_reduced h₀ h₁ hp hh]
        unfold auxiliaryA auxiliaryB σCoefficient Ω
        field_simp [ha.ne', hb.ne', hu.ne', hs.ne']
        unfold a b
        ring

/-- Both individual determinant numerators are positive strictly above the hybrid
threshold. -/
theorem individual_numerators_pos {ρ p : ℝ} (h₀ : 0 < ρ) (h₁ : ρ < 1) (hp : 0 ≤ p)
    (hh : hybridThreshold ρ < p) :
    0 < individualNumerator ρ p (g₁ ρ p) (q₁ ρ p) ∧
      0 < individualNumerator ρ p (g₂ ρ p) (q₂ ρ p) := by
  obtain ⟨ha,hb,hu,hs⟩ := denominators_pos h₀ h₁ hp
  have hE := sub_pos.mpr ((hybrid_branch_threshold h₀ h₁ hp).2.mp hh)
  have ho := omega_pos h₀ h₁ hp hh.le
  obtain ⟨hsum, hprod, -⟩ := individual_numerator_identities h₀ h₁ hp hh.le
  have hpos₁ : 0 < individualNumerator ρ p (g₁ ρ p) (q₁ ρ p)+individualNumerator ρ p (g₂ ρ p) (q₂ ρ p) := by
    rw [hsum]
    positivity
  have hpos₂ : 0 < individualNumerator ρ p (g₁ ρ p) (q₁ ρ p)*individualNumerator ρ p (g₂ ρ p) (q₂ ρ p) := by
    rw [hprod]
    positivity
  rcases mul_pos_iff.mp hpos₂ with h | h
  · exact h
  · exfalso
    linarith only [hpos₁, h.1, h.2]

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
