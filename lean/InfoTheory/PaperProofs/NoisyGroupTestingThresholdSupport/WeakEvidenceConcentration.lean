import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.WeakEvidenceMean

/-! The growth and concentration of the weak-evidence count on the actual
Bernoulli background. -/

open Filter Set Asymptotics
open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

private theorem eventually_logFourth_add_two_le_rpow {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^4 + 2 ≤ c*x^a := by
  have hl := (isLittleO_log_rpow_rpow_atTop 4 ha).bound (show 0 < c/2 by positivity)
  have hr := (tendsto_rpow_atTop ha).eventually_ge_atTop (4/c)
  filter_upwards [hl, hr, eventually_ge_atTop (1 : ℝ)] with x hx hxr hx₁
  change ‖Real.log x ^ (4 : ℝ)‖ ≤ (c/2)*‖x^a‖ at hx
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx₁) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _)] at hx
  have hx₂ := (div_le_iff₀ hc).mp hxr
  nlinarith

/-- Step 1 of Lemma 5. The actual weak-evidence count grows at least at the
stated rate for a deterministic linear-sized set of eligible items. -/
theorem weakEvidenceWeight_sum_mean_lower {p θ δ η c : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) (1/2)) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ioo (0 : ℝ) (1/3)) (hη : η ∈ Ioo (0 : ℝ) (min (1-θ) (δ*θ/2)))
    (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ (T : ℕ) (pool : Fin T → Finset (Fin n)) (J : Finset (Fin n))
      (ρ : ℝ), ρ ∈ Icc (0 : ℝ) (1/2) → c*n ≤ J.card →
      let D := ⌈(Real.log n)^4⌉₊
      (∀ i ∈ J, (incidentRows pool i).card ≤ D) →
      (∀ i ∈ J, (∑ j ∈ incidentRows pool i,
        deletionTiltMaximum θ p ((1-ρ)^((pool j).card-1))) ≤ (1-δ)*Real.log n) →
      let X := weakEvidenceWeight pool
        (convexMinorant D (signedWalkSurvival p hp ((1-θ-η)*Real.log n)))
      (n : ℝ)^(1-θ+δ*θ/3) ≤ bernoulliCubeExpect (fun _ => ρ) (fun x => ∑ i ∈ J, X i x) := by
  have ha : 0 < δ*θ/6 := div_pos (mul_pos hδ.1 hθ.1) (by norm_num)
  have hlogs := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_logFourth_add_two_le_rpow ha (show 0 < c/2 by positivity))
  filter_upwards [weakEvidenceWeight_individual_lower hp hθ hδ hη, hlogs,
    eventually_ge_atTop (1 : ℕ)] with n hn hlog hn₁ T pool J ρ hρ hJ D hD hcavity X
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDlog : (D : ℝ)+1 ≤ (Real.log n)^4+2 := by
    have hceil := Nat.ceil_lt_add_one (a := (Real.log (n : ℝ))^4) (by positivity)
    change (D : ℝ) < _ at hceil
    linarith
  have hDgrowth : (D : ℝ)+1 ≤ (c/2)*(n : ℝ)^(δ*θ/6) := hDlog.trans hlog
  have hρ' : ρ ∈ Icc (0 : ℝ) 1 := ⟨hρ.1, hρ.2.trans (by norm_num)⟩
  have he (i : Fin n) (hi : i ∈ J) :
      (1-ρ)*((n : ℝ)^(-θ+δ*θ/2)/((D : ℝ)+1)) ≤
          bernoulliCubeExpect (fun _ => ρ) (X i) :=
    hn T D pool i ρ hρ' (hD i hi) (hcavity i hi)
  have hsum : (J.card : ℝ)*((1-ρ)*((n : ℝ)^(-θ+δ*θ/2)/((D : ℝ)+1))) ≤
      bernoulliCubeExpect (fun _ => ρ) (fun x => ∑ i ∈ J, X i x) := by
    calc
      _ = ∑ _i ∈ J, (1-ρ)*((n : ℝ)^(-θ+δ*θ/2)/((D : ℝ)+1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ J, bernoulliCubeExpect (fun _ => ρ) (X i) := Finset.sum_le_sum he
      _ = _ := by simp only [bernoulliCubeExpect, Finset.mul_sum]; exact Finset.sum_comm
  apply le_trans _ hsum
  have hx : (0 : ℝ) ≤ (n : ℝ)^(-θ+δ*θ/2) := Real.rpow_nonneg hnpos.le _
  have hd : (0 : ℝ) < (D : ℝ)+1 := by positivity
  rw [← mul_div_assoc, ← mul_div_assoc]
  clear he hsum
  have hpows : (n : ℝ)^(1-θ+δ*θ/3) * ((n : ℝ)^(δ*θ/6)) =
      (n : ℝ) * (n : ℝ)^(-θ+δ*θ/2) := by
    calc
      _ = (n : ℝ)^((1 : ℝ)+(-θ+δ*θ/2)) := by
        rw [← Real.rpow_add hnpos]
        congr 1
        ring
      _ = _ := by rw [Real.rpow_add hnpos, Real.rpow_one]
  have hleft :
      (n : ℝ)^(1-θ+δ*θ/3)*((D : ℝ)+1) ≤ (c/2)*((n : ℝ)*(n : ℝ)^(-θ+δ*θ/2)) := by
    calc
      _ ≤ (n : ℝ)^(1-θ+δ*θ/3)*((c/2)*(n : ℝ)^(δ*θ/6)) :=
        mul_le_mul_of_nonneg_left hDgrowth (Real.rpow_nonneg hnpos.le _)
      _ = _ := by rw [mul_left_comm, hpows]
  have hright :
      (c/2)*((n : ℝ)*(n : ℝ)^(-θ+δ*θ/2)) ≤
        (J.card : ℝ)*((1-ρ)*(n : ℝ)^(-θ+δ*θ/2)) := by
    calc
      _ = (c*n)*((1/2)*(n : ℝ)^(-θ+δ*θ/2)) := by ring
      _ ≤ _ := mul_le_mul hJ (mul_le_mul_of_nonneg_right (by linarith [hρ.2]) hx)
        (by positivity) (by positivity)
  exact (le_div_iff₀ hd).mpr (hleft.trans hright)

open Lean in
run_cmd do
  for decl in #[``weakEvidenceWeight_sum_mean_lower] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
