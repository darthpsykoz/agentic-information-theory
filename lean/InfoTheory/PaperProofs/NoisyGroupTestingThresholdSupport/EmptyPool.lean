import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
open scoped Topology
open Real

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold

/-- The product in Appendix B for the probability that a row of size `r`
avoids a uniformly sampled `k`-subset of an `n`-item population. -/
noncomputable def emptyPoolProbability (n k r : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - (r : ℝ) / ((n : ℝ) - j))

noncomputable def normalizedPool (n k r : ℕ) : ℝ :=
  (k : ℝ) * r / n

private theorem exp_lower_factor {R N : ℝ} (hR : 0 ≤ R) (hRN : R < N) :
    Real.exp (-R / (N - R)) ≤ 1 - R / N := by
  have hN : 0 < N := hR.trans_lt hRN
  have hpos : 0 < 1 - R / N := sub_pos.mpr ((div_lt_one hN).mpr hRN)
  apply (Real.le_log_iff_exp_le hpos).mp
  have heq : 1 - (1 - R / N)⁻¹ = -R / (N - R) := by
    field_simp [hN.ne', (sub_pos.mpr hRN).ne']
    ring
  rw [← heq]
  exact Real.one_sub_inv_le_log_of_pos hpos

/-- A finite bound on the empty-pool approximation error using `x exp(-x) ≤ 1`. -/
theorem emptyPoolError (n k r : ℕ) (hsmall : 2 * (k + r) < n) :
    |emptyPoolProbability n k r - Real.exp (-normalizedPool n k r)| ≤
      2 * ((k : ℝ) + r) / n := by
  let N : ℝ := n
  let K : ℝ := k
  let R : ℝ := r
  have hn : 0 < N := Nat.cast_pos.mpr (show 0 < n by omega)
  have hk : 0 ≤ K := Nat.cast_nonneg _
  have hr : 0 ≤ R := Nat.cast_nonneg _
  have hsmall' : 2 * (K + R) < N := by
    dsimp [K, R, N]
    exact_mod_cast hsmall
  let e := emptyPoolProbability n k r
  let x := normalizedPool n k r
  have hx : x = K * R / N := rfl
  have hden : 0 < N - K - R := by linarith
  have hj (j : ℕ) (hj : j ∈ Finset.range k) : (j : ℝ) ≤ K :=
    Nat.cast_le.mpr (Finset.mem_range.mp hj).le
  have hbelow : Real.exp (-(K * R) / (N - K - R)) ≤ e := by
    have hrep : Real.exp (-(K * R) / (N - K - R)) =
        ∏ _j ∈ Finset.range k, Real.exp (-R / (N - K - R)) := by
      rw [Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
      congr 1
      dsimp [K]
      ring
    rw [hrep]
    apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    intro j hm
    have hj' := hj j hm
    have hRJ : R < N - j := by linarith
    refine le_trans ?_ (exp_lower_factor hr hRJ)
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hr hden (by linarith)
  have habove : e ≤ Real.exp (-x) := by
    have hrep : Real.exp (-x) =
        ∏ _j ∈ Finset.range k, Real.exp (-R / N) := by
      rw [hx, Finset.prod_const, Finset.card_range, ← Real.exp_nat_mul]
      congr 1
      dsimp [K]
      ring
    rw [hrep]
    apply Finset.prod_le_prod₀
    · intro j hm
      have hj' := hj j hm
      have hNJ : 0 < N - j := by linarith
      exact sub_nonneg.mpr ((div_le_one hNJ).mpr (by linarith))
    · intro j hm
      have hj' := hj j hm
      have hNJ : 0 < N - j := by linarith
      have hcmp : R / N ≤ R / (N - j) :=
        div_le_div_of_nonneg_left hr hNJ (sub_le_self _ (Nat.cast_nonneg j))
      exact (by rw [neg_div]; linarith : 1 - R / (N - j) ≤ -R / N + 1).trans (Real.add_one_le_exp _)
  have hscale : (K + R) / (N - K - R) ≤ 2 * (K + R) / N := by
    apply (div_le_div_iff₀ hden hn).mpr
    have h := mul_nonneg (add_nonneg hk hr) (show 0 ≤ N - 2 * (K + R) by linarith)
    nlinarith
  let d := x * ((K + R) / (N - K - R))
  have heq : -(K * R) / (N - K - R) = -x + -d := by
    dsimp [d]
    rw [hx]
    field_simp [hn.ne', hden.ne']
    ring
  have hxe : x * Real.exp (-x) ≤ 1 :=
    (Real.mul_exp_neg_le_exp_neg_one x).trans (Real.exp_le_one_iff.mpr (by norm_num))
  change |e - Real.exp (-x)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr habove), neg_sub]
  calc
    Real.exp (-x) - e ≤ Real.exp (-x) - Real.exp (-(K * R) / (N - K - R)) :=
      sub_le_sub_left hbelow _
    _ = Real.exp (-x) * (1 - Real.exp (-d)) := by rw [heq, Real.exp_add]; ring
    _ ≤ Real.exp (-x) * d := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (-d)]
    _ = (x * Real.exp (-x)) * ((K + R) / (N - K - R)) := by dsimp [d]; ring
    _ ≤ (K + R) / (N - K - R) := mul_le_of_le_one_left (by positivity) hxe
    _ ≤ 2 * (K + R) / N := hscale

/-- Appendix B's uniform empty-pool approximation with its exact floor sparsity
and normalized row-size cutoff. The row-uniform conclusion implies convergence
of the maximum error for any finite array of rows at each size. -/
theorem uniformEmptyPoolProbability (θ : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      let k := ⌊(n : ℝ) ^ θ⌋₊
      (r : ℝ) ≤ 4 * n * Real.log n / k →
      |emptyPoolProbability n k r - Real.exp (-normalizedPool n k r)| < ε := by
  intro ε hε
  let a := min ε 1
  have ha : 0 < a := lt_min hε zero_lt_one
  have haε : a ≤ ε := min_le_left _ _
  have ha1 : a ≤ 1 := min_le_right _ _
  have hNat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ₀).comp hNat
  have hsmall : Tendsto (fun n : ℕ => (n : ℝ) ^ θ / n) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hθ₁)).comp hNat).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change (n : ℝ) ^ (-(1 - θ)) = (n : ℝ) ^ θ / n
    rw [show -(1 - θ) = θ - 1 by ring, Real.rpow_sub (Nat.cast_pos.mpr hn), Real.rpow_one]
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ θ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hθ₀).tendsto_div_nhds_zero.comp hNat
  filter_upwards [eventually_ge_atTop (1 : ℕ), hp.eventually_ge_atTop (2 : ℝ),
    hsmall.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a / 4)),
    hlog.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a / 32))] with
    n hn hp2 hsmalln hlogn
  dsimp only
  intro r hr
  let N : ℝ := n
  let k := ⌊N ^ θ⌋₊
  have hn0 : 0 < N := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hkFloor : (k : ℝ) ≤ N ^ θ := Nat.floor_le (by positivity)
  have hhalf : N ^ θ / 2 ≤ (k : ℝ) := by
    have hh := Nat.lt_floor_add_one (N ^ θ)
    linarith [hp2]
  have hk0 : 0 < (k : ℝ) := lt_of_lt_of_le (by positivity) hhalf
  have hkSmall : (k : ℝ) / N < a / 4 :=
    (div_le_div_of_nonneg_right hkFloor hn0.le).trans_lt hsmalln
  have hrSmall : (r : ℝ) / N < a / 4 := by
    have hr' : (r : ℝ) ≤ 4 * N * Real.log N / k := hr
    have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hn1
    calc
      (r : ℝ) / N ≤ (4 * N * Real.log N / k) / N :=
        div_le_div_of_nonneg_right hr' hn0.le
      _ = (4 * Real.log N) / k := by field_simp
      _ ≤ (4 * Real.log N) / (N ^ θ / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
      _ = 8 * (Real.log N / N ^ θ) := by ring
      _ < a / 4 := by dsimp [N]; linarith
  have harr : 2 * ((k : ℝ) + r) / N < a := by
    rw [mul_div_assoc, add_div]
    linarith
  have hnr : 2 * (k + r) < n := by
    have hreal := (div_lt_one hn0).mp (harr.trans_le ha1)
    dsimp [N] at hreal
    exact_mod_cast hreal
  exact (emptyPoolError n k r hnr).trans_lt (harr.trans_le haε)

end InfoTheory.PaperProofs.NoisyGroupTestingThreshold
