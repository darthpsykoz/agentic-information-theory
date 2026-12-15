import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.RivalError

/-! Lemma 2(2). Calibration, expurgation and the retained code size. -/

open InfoTheory InfoTheory.Bridge Real
open InfoTheory.Problems.CovertCommunicationSecondOrder

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

universe u

theorem binaryRate_large {D : ℝ} (hD : 0 < D) (V ε L : ℝ) :
    ∃ W : ℕ, ∀ w ≥ W, L ≤ binaryRate D V ε (w : ℕ) := by
  let a := sqrt V * gaussQinv (1-ε)
  obtain ⟨W,hW⟩ := exists_nat_ge (max 1 ((2*D*L + a^2)/D^2))
  refine ⟨W, fun w hw => ?_⟩
  have hw' := hW.trans (Nat.cast_le.mpr hw)
  have h1 := (le_max_left _ _).trans hw'
  have h2 := (div_le_iff₀ (by positivity : 0 < D^2)).mp ((le_max_right _ _).trans hw')
  unfold binaryRate
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by split <;> norm_num) (log_nonneg h1))
  apply le_of_mul_le_mul_left _ hD
  change D*L ≤ D * (D * w + a * √w)
  nlinarith [sq_nonneg (D*√w+a), congrArg (fun t => D^2*t) (sq_sqrt (by positivity : (0:ℝ) ≤ w))]

theorem survivor_log {M m : ℕ} {c f : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hM : M = ⌊c * exp f⌋₊) (h4 : 4 ≤ M)
    (hm : (M:ℝ) - √M ≤ m) (h : m ≤ M) :
    |log m - f| ≤ log (4 / c) := by
  have hM' : (4:ℝ) ≤ M := by exact_mod_cast h4
  have hs : √M ≤ (M:ℝ)/2 := by
    apply (sqrt_le_iff).mpr
    exact ⟨by positivity, by nlinarith⟩
  have hm' : (0:ℝ) < m := by linarith
  have hlo := Nat.lt_floor_add_one (c * exp f)
  rw [← hM] at hlo
  have hu : (m : ℝ) ≤ exp f := (Nat.cast_le.mpr h).trans (by
    rw [hM]
    exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (exp_pos _).le hc'))
  apply abs_le.mpr
  constructor
  · have hi : exp f ≤ 4 / c * m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have hb := log_le_log (exp_pos _) hi
    rw [log_exp, log_mul (by positivity) hm'.ne'] at hb
    linarith
  · have ha := log_le_log hm' hu
    rw [log_exp] at ha
    exact (sub_nonpos.mpr ha).trans (log_nonneg ((le_div_iff₀ hc).mpr (by linarith)))


/-- The failure probability refers to the actual uniform law on ordered lists
of shell words. The last bound applies to every possible survivor count. -/
theorem shellML_reliability {Y : Type u} [Fintype Y]
    (hBE : PetrovBerryEsseenFiniteIID.{u}) (B : DMC Bool Y)
    (hb : ∀ y, 0 < B.trans false y)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {ε C : ℝ} (hε : 0 < ε) (hε' : ε < 1) (hC : 0 < C) :
    let f := binaryRate (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε
    ∃ c > 0, ∃ A > 0, ∃ W : ℕ, ∀ w ≥ W, ∀ n : ℕ, (w:ℝ) ≤ C * √n →
      let M := ⌊c * exp (f w)⌋₊
      4 ≤ M ∧ shellMLFailure B ε n w M ≤ A / √M ∧
      ∀ m : ℕ, (M:ℝ) - √M ≤ m → m ≤ M → |log m - f w| ≤ log (4/c) := by
  intro f
  obtain ⟨b,hb',K,hK,W,hW⟩ := ml_budget hBE B hb hε hε'
  let R := 2 * exp ((b-1)*C^2)
  have hR : 0 < R := by unfold R; positivity
  let c := 1/(1+K*R)
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ 1 := (div_le_iff₀ (by positivity : 0 < 1 + K*R)).mpr (by nlinarith)
  obtain ⟨N,hN⟩ := binaryRate_large hD (binaryVariance B) ε (4/c)
  obtain ⟨L,hL⟩ := exists_nat_ge (1+C^2)
  refine ⟨c,hc,exp ((b^2-1)*C^2),exp_pos _,max W (max N L), ?_⟩
  intro w hw n hs M
  obtain ⟨hw₁,hw₂⟩ := max_le_iff.mp hw
  obtain ⟨hw₃,hw₄⟩ := max_le_iff.mp hw₂
  have hw' := hL.trans (Nat.cast_le.mpr hw₄)
  have hcn : C ≤ √n := by nlinarith
  have hn : 0 < n := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hcn
    linarith
  have hwn : w ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    exact hs.trans ((mul_le_mul_of_nonneg_right hcn (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (by positivity)))
  have h4 : 4 ≤ M := by
    apply Nat.le_floor
    have h := (hN w hw₃).trans (show f w ≤ exp (f w) by linarith [add_one_le_exp (f w)])
    norm_num
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp h
  refine ⟨h4,?_,fun m => survivor_log hc hc' rfl h4⟩
  obtain ⟨γ,s,hs',hpair⟩ := hW w hw₁
  refine shellML_failure_le B (fun S z => wordScore B S.val z < γ)
    (hpair n).1 (hpair n).2 hn hwn (by omega) hs hb' (by positivity) ?_
  have hfl : (M:ℝ) ≤ c * exp (f w) := Nat.floor_le (by positivity)
  change K*s*exp (-f w) * (R*M) ≤ s
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfl hR.le)
    (by positivity : 0 ≤ K*s*exp (-f w)))
  rw [exp_neg]
  unfold c
  field_simp
  nlinarith


run_cmd do
  for result in #[``binaryRate_large, ``survivor_log, ``shellML_reliability] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
