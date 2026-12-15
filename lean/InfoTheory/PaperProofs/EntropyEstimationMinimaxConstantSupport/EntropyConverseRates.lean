import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Deterministic rates for the two probability errors in the entropy converse. -/

open Filter
open scoped Topology

namespace InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant

private theorem threeQuarter_sq_eq {x : ℝ} (hx : 0 < x) :
    (x^(3/4 : ℝ))^2 = x*Real.sqrt x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, Real.sqrt_eq_rpow]
  calc
    _ = x^(1+(1/2 : ℝ)) := by norm_num
    _ = _ := by rw [Real.rpow_add hx, Real.rpow_one]

private theorem entropyRpow_threeQuarter_div {x : ℝ} (hx : 0 < x) :
    x^(3/4 : ℝ)/x = x^(-(1/4 : ℝ)) := by
  calc
    _ = x^(3/4 : ℝ)/x^(1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_sub hx]; norm_num

/-- The two empirical prior variance terms vanish at the manuscript's growing alphabet. -/
theorem entropyConverse_empirical_error_tendsto {ι : Type*} {l : Filter ι}
    (d : ι → ℕ) (hd : Tendsto d l atTop) (V Vy : ℝ) (hV : 0 ≤ V) (hVy : 0 ≤ Vy) :
    Tendsto (fun i => (d i : ℝ)*V/(((d i+1 : ℕ) : ℝ)^(3/4 : ℝ))^2 +
      (d i : ℝ)*Vy/(((d i+1 : ℕ) : ℝ)^(3/4 : ℝ))^2) l (𝓝 0) := by
  let S (i : ι) := ((d i+1 : ℕ) : ℝ)
  have hd' : Tendsto (fun i => (d i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd
  have hS : Tendsto S l atTop := by simpa only [S, Nat.cast_add, Nat.cast_one] using tendsto_atTop_add_const_right l 1 hd'
  have hroot := Real.tendsto_sqrt_atTop.comp hS
  have hu := tendsto_const_nhds (x := V+Vy) |>.div_atTop hroot
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro i
    positivity
  · intro i
    have hp : 0 < S i := by unfold S; positivity
    have hm : (d i : ℝ) ≤ S i := by unfold S; norm_cast; exact Nat.le_add_right _ _
    change _ ≤ (V+Vy)/Real.sqrt (S i)
    change (d i : ℝ)*V/((S i)^(3/4 : ℝ))^2 + (d i : ℝ)*Vy/((S i)^(3/4 : ℝ))^2 ≤ _
    rw [threeQuarter_sq_eq hp]
    calc
      _ ≤ S i*V/(S i*Real.sqrt (S i)) + S i*Vy/(S i*Real.sqrt (S i)) := by gcongr
      _ = _ := by field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne'] <;> ring

/-- Vanishing integrated shortage along the overshot clock, with exactly the
three finite terms provided by `entropyPriorPoissonClock_shortage_le`. -/
theorem entropyConverse_shortage_error_tendsto {ι : Type*} {l : Filter ι}
    (n d : ι → ℕ) (hn : Tendsto n l atTop) (L : ι → ℝ) {c V : ℝ} (hc : 0 < c) (hV : 0 ≤ V)
    (hL : ∀ᶠ i in l, 1 ≤ L i) (hd : ∀ᶠ i in l, c*(d i : ℝ) ≤ (n i : ℝ)*L i) :
    Tendsto (fun i => (d i : ℝ)*V/(L i*((n i : ℝ)^(3/4 : ℝ)/2))^2 +
      2*(1/((n i : ℝ)^(3/4 : ℝ)/2) + (n i : ℝ)/((n i : ℝ)^(3/4 : ℝ)/2)^2)) l (𝓝 0) := by
  have hn' : Tendsto (fun i => (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hg := (tendsto_rpow_atTop (show 0 < (3/4 : ℝ) by norm_num)).comp hn'
  have hr := Real.tendsto_sqrt_atTop.comp hn'
  have hupper := ((tendsto_const_nhds (x := 4*V/c+8)).div_atTop hr).add
    ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop hg)
  rw [zero_add] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [hL,hd,hn'.eventually_gt_atTop 0] with i hl hdi hni
    let N := (n i : ℝ)
    let g := N^(3/4 : ℝ)
    let r := Real.sqrt N
    have hN : 0 < N := hni
    have hg0 : 0 < g := Real.rpow_pos_of_pos hni _
    have hr0 : 0 < r := Real.sqrt_pos.mpr hni
    have hl0 : 0 < L i := zero_lt_one.trans_le hl
    have hg2 : g^2 = N*r := threeQuarter_sq_eq hni
    have hd' : (d i : ℝ) ≤ N*L i/c := (le_div_iff₀ hc).mpr (by linarith)
    change (d i : ℝ)*V/(L i*(g/2))^2 + 2*(1/(g/2)+N/(g/2)^2) ≤ (4*V/c+8)/r+4/g
    have h₁ : (d i : ℝ)*V/(L i*(g/2))^2 ≤ (4*V/c)/r := by
      calc
        _ ≤ (N*L i/c)*V/(L i*(g/2))^2 := by gcongr
        _ = (4*V/c)/(L i*r) := by
          rw [mul_pow, div_pow, hg2]
          field_simp [hN.ne', hl0.ne', hc.ne', hr0.ne'] <;> ring
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hr0 (le_mul_of_one_le_left hr0.le hl)
    have h₂ : 2*(1/(g/2)+N/(g/2)^2) = 4/g+8/r := by
      rw [div_pow, hg2]
      field_simp [hN.ne', hg0.ne', hr0.ne'] <;> ring
    rw [h₂, add_div]
    linarith

/-- Entropy spread on the good event vanishes because its coefficient is
`s⁻¹/⁴` times at most a constant plus four logarithms of the alphabet size. -/
theorem entropyConverse_normalization_error_tendsto {ι : Type*} {l : Filter ι}
    (d : ι → ℕ) (hd : Tendsto d l atTop) (M w : ι → ℝ) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hM : ∀ᶠ i in l, c*((d i+1 : ℕ) : ℝ) ≤ M i)
    (hw : ∀ᶠ i in l, |Real.log (w i)| ≤ 4*Real.log ((d i+1 : ℕ) : ℝ)) :
    Tendsto (fun i =>
      ((d i+1 : ℕ) : ℝ)^(3/4 : ℝ)/((d i+1 : ℕ) : ℝ) *
         (2+|Real.log (w i)|+2*(d i : ℝ)*A/M i) +
      2*(((d i+1 : ℕ) : ℝ)^(3/4 : ℝ))/((d i+1 : ℕ) : ℝ)) l (𝓝 0) := by
  let S (i : ι) := ((d i+1 : ℕ) : ℝ)
  have hd' : Tendsto (fun i => (d i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd
  have hS : Tendsto S l atTop := by simpa only [S, Nat.cast_add, Nat.cast_one] using tendsto_atTop_add_const_right l 1 hd'
  have hpow := (tendsto_rpow_neg_atTop (show 0 < (1/4 : ℝ) by norm_num)).comp hS
  have hlog : Tendsto (fun i => (S i)^(-(1/4 : ℝ))*Real.log (S i)) l (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/4) (by norm_num)).comp
      (Real.tendsto_log_atTop.comp hS)
    apply h.congr
    intro i
    have hp : 0 < S i := by unfold S; positivity
    change (Real.log (S i))^(1 : ℝ)*Real.exp (-(1/4)*Real.log (S i)) = _
    rw [Real.rpow_one, Real.rpow_def_of_pos hp, mul_comm (Real.log (S i)), mul_comm (-(1/4 : ℝ))]
  have hupp := (hpow.mul_const (4+2*A/c)).add (hlog.const_mul 4)
  rw [zero_mul, mul_zero, zero_add] at hupp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
  · filter_upwards [hM] with i hmi
    have hs : 0 < S i := by unfold S; positivity
    have hm : 0 < M i := (mul_pos hc hs).trans_le hmi
    positivity
  · filter_upwards [hM,hw] with i hmi hwi
    have hs : 0 < S i := by unfold S; positivity
    have hm : 0 < M i := (mul_pos hc hs).trans_le hmi
    have hdS : (d i : ℝ) ≤ S i := by unfold S; norm_cast; exact Nat.le_add_right _ _
    have hratio : 2*(d i : ℝ)*A/M i ≤ 2*A/c := by
      calc
        _ ≤ 2*S i*A/(c*S i) := by gcongr
        _ = _ := by field_simp [hc.ne', hs.ne']
    change S i^(3/4 : ℝ)/S i*(2+|Real.log (w i)|+2*(d i : ℝ)*A/M i) +
      2*S i^(3/4 : ℝ)/S i ≤ _
    have hpowEq := entropyRpow_threeQuarter_div hs
    have hTwo : 2*S i^(3/4 : ℝ)/S i = 2*(S i)^(-(1/4 : ℝ)) := by rw [mul_div_assoc, hpowEq]
    rw [hTwo, hpowEq]
    change |Real.log (w i)| ≤ 4*Real.log (S i) at hwi
    change _ ≤ (S i)^(-(1/4 : ℝ))*(4+2*A/c)+4*((S i)^(-(1/4 : ℝ))*Real.log (S i))
    have h₁ := add_le_add (add_le_add (le_rfl : (2 : ℝ) ≤ 2) hwi) hratio
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hs.le (-(1/4 : ℝ)))
    nlinarith only [h₂]

run_cmd do
  for declaration in #[``entropyConverse_empirical_error_tendsto, ``entropyConverse_shortage_error_tendsto,
      ``entropyConverse_normalization_error_tendsto] do
    let axioms ← Lean.collectAxioms declaration
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.EntropyEstimationMinimaxConstant
