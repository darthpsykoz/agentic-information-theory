import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ConverseQuantitative

/-! Conditional reduction from finite-code entropy estimates to operational
capacity. The named finite-code property is a premise, not a proved bound. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof
open Finset Filter Configuration
open scoped Classical Topology
set_option maxHeartbeats 800000

/-- The finite-code estimates required by the paper's converse. Their proof
is not included in this reduction. -/
def UniformFiniteCodeEntropyBounds {K M N L : ℕ} (H : ConstantMimoChannel K M N)
    (p : ℕ → DimensionPair M N) (C : ℝ) : Prop :=
  ∀ (P : ℝ), 1 < P → ∀ (n : ℕ), 0 < n → ∀ code : ConstantMimoCode K M N n,
    code.RespectsPower P → ∃ ell : ℕ → ℝ,
      (∀ i < L, -(n : ℝ)*C ≤ ell i ∧ ell i ≤ (n : ℝ)*K*layerWidth p i*Real.log P+(n : ℝ)*C) ∧
      (1-code.averageError H)*(∑ i, Real.log (code.messages i)) ≤ (∑ i ∈ range L, ell i)+(n : ℝ)*C ∧
      (1-code.averageError H)*(∑ i, Real.log (code.messages i)) +
        (∑ i ∈ range L, layerCost p i*ell i) ≤ (n : ℝ)*K*N*Real.log P+(n : ℝ)*C

/-- Every achievable rate obeys the fixed-power bound if the uniform
finite-code estimates hold. -/
theorem achievable_sum_le_of_finite_code_bounds {K M N L : ℕ} {p : ℕ → DimensionPair M N}
    (H : ConstantMimoChannel K M N) (hK : 2 ≤ K) (hM : 0 < M) (hN : 0 < N)
    (h : Layers K L p) (C : ℝ) (hC : 0 ≤ C) (hfinite : UniformFiniteCodeEntropyBounds (L := L) H p C)
    (B : ℝ) (hB : 0 ≤ B) (hquant : ∀ (D ε : ℝ) (z : ℕ → ℝ), 0 ≤ ε →
      (∀ i < L, -ε ≤ z i ∧ z i ≤ layerWidth p i+ε) →
      D ≤ (∑ i ∈ range L, z i)+ε →
      D+(∑ i ∈ range L, layerCost p i*z i) ≤ N+ε →
      D ≤ envelopeDoF K M N+B*ε)
    (P : ℝ) (hP : 1 < P) (R : Fin K → ℝ) (hR0 : ∀ i, 0 ≤ R i)
    (hR : mimoRateAchievable H P R) :
    (∑ i, R i) ≤ (K : ℝ)*envelopeDoF K M N*Real.log P+B*C := by
  let T : ℝ := ∑ i, R i
  let A : ℝ := (K : ℝ)*Real.log P
  have hA : 0 < A := by
    dsimp [A]
    have hk : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    exact mul_pos hk (Real.log_pos hP)
  let δ (m : ℕ) : ℝ := (1/2)*(1/(m+1:ℝ))
  have hδpos (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have hδlt (m : ℕ) : δ m < 1 := by
    dsimp [δ]
    have hm : (0 : ℝ) ≤ m := by positivity
    have hh : (1:ℝ)/(m+1:ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun m : ℕ => (1/2:ℝ)*(1/(m+1:ℝ))) atTop (𝓝 ((1/2:ℝ)*0)))
  have hbound (m : ℕ) : (1-δ m)*T/A ≤ envelopeDoF K M N+B*(C/A) := by
    obtain ⟨n,hn,hfeas⟩ := ((eventually_ge_atTop (1:ℕ)).and (hR (δ m) (hδpos m))).exists
    obtain ⟨code,hpow,hmsg,herr⟩ := hfeas
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    let S : ℝ := ∑ i, Real.log (code.messages i)
    have hS : 0 ≤ S := by
      apply Finset.sum_nonneg
      intro i hi
      apply Real.log_nonneg
      exact_mod_cast code.messages_pos i
    have hrate : (n : ℝ)*T ≤ S := by
      rw [show T = ∑ i, R i from rfl,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      have hh := Real.log_le_log (Real.exp_pos _) (hmsg i)
      simpa using hh
    obtain ⟨ell,hbox,hfirst,hsecond⟩ := hfinite P hP n (by omega) code hpow
    have hfirst' : (1-δ m)*S ≤ (∑ i ∈ range L, ell i)+(n:ℝ)*C := by
      exact (mul_le_mul_of_nonneg_right (by linarith : 1-δ m ≤ 1-code.averageError H) hS).trans hfirst
    have hsecond' : (1-δ m)*S + (∑ i ∈ range L, layerCost p i*ell i) ≤
        (n:ℝ)*K*N*Real.log P+(n:ℝ)*C := by
      linarith [mul_le_mul_of_nonneg_right (show 1-δ m ≤ 1-code.averageError H by linarith) hS]
    obtain ⟨z,hz,hu,hv⟩ := normalize_finite_code_bounds (by omega : 0 < K) P n (δ m) C T S hP hn0
      (hδpos m).le (hδlt m) hC hrate ell hbox hfirst' hsecond'
    exact hquant _ _ z (div_nonneg hC hA.le) hz hu hv
  have hlim : Tendsto (fun m : ℕ => (1-δ m)*T/A) atTop (𝓝 (T/A)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub hδ).mul_const T).div_const A
  have htotal : T/A ≤ envelopeDoF K M N+B*(C/A) := le_of_tendsto hlim (Eventually.of_forall hbound)
  have hh := (div_le_iff₀ hA).mp htotal
  have he : (envelopeDoF K M N+B*(C/A))*A = A*envelopeDoF K M N+B*C := by
    field_simp <;> ring
  rw [he] at hh
  dsimp [T,A] at hh ⊢
  nlinarith

open Lean in
run_cmd do
  for decl in #[``achievable_sum_le_of_finite_code_bounds] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof
