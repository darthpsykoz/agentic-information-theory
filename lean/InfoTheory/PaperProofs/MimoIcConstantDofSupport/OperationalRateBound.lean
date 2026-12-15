import InfoTheory.PaperProofs.MimoIcConstantDofSupport.OperationalCode
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.GaussianEnvelope
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Direct Gaussian bound on the size of an operational code. -/

namespace InfoTheory.PaperProofs.MimoIcConstantDof

open MeasureTheory Set Filter Function
open scoped BigOperators NNReal

noncomputable def mimoGainEnergy {K M N : ℕ} (H : ConstantMimoChannel K M N) : ℝ :=
  (K : ℝ) * ∑ j : Fin K, ∑ b : Fin N, ∑ p : Fin K × Fin M, ‖H (j,p.1,b,p.2)‖^2

theorem mimoGainEnergy_nonneg {K M N : ℕ} (H : ConstantMimoChannel K M N) :
    0 ≤ mimoGainEnergy H := by unfold mimoGainEnergy; positivity

private theorem coherentMean_energy_le {K M N n : ℕ} (H : ConstantMimoChannel K M N)
    (code : ConstantMimoCode K M N n) (w : ∀ i, Fin (code.messages i))
    {P : ℝ} (hP : code.RespectsPower P) :
    ∑ r, (coherentMean code w H r)^2 ≤ (n : ℝ) * (mimoGainEnergy H * P) := by
  let z (j : Fin K) (t : Fin n) (b : Fin N) :=
    ∑ p : Fin K × Fin M, H (j,p.1,b,p.2) * code.encode p.1 (w p.1) t p.2
  let A (j : Fin K) (b : Fin N) := ∑ p : Fin K × Fin M, ‖H (j,p.1,b,p.2)‖^2
  let X (t : Fin n) := ∑ p : Fin K × Fin M, ‖code.encode p.1 (w p.1) t p.2‖^2
  have hz (j : Fin K) (t : Fin n) (b : Fin N) : ‖z j t b‖^2 ≤ A j b * X t := by
    have h := norm_sum_le Finset.univ
      (fun p : Fin K × Fin M => H (j,p.1,b,p.2) * code.encode p.1 (w p.1) t p.2)
    simp only [norm_mul] at h
    calc
      _ ≤ (∑ p : Fin K × Fin M, ‖H (j,p.1,b,p.2)‖ * ‖code.encode p.1 (w p.1) t p.2‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hcoord (j : Fin K) (t : Fin n) (b : Fin N) :
      (∑ d : Bool, (coherentMean code w H (j,t,b,d))^2) = ‖z j t b‖^2 := by
    rw [Fintype.sum_bool,Complex.sq_norm,Complex.normSq_apply]
    simp only [coherentMean, Bool.false_eq_true, ↓reduceIte, z, Fintype.sum_prod_type]
    ring
  have hX : ∑ t, X t ≤ (K : ℝ) * ((n : ℝ)*P) := by
    simp only [X,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) (f := fun i : Fin K => ∑ t, ∑ a, ‖code.encode i (w i) t a‖^2)
        (g := fun _ => (n : ℝ)*P) (fun i _ => hP i (w i)))
  calc
    _ = ∑ j, ∑ t, ∑ b, ‖z j t b‖^2 := by simp only [Fintype.sum_prod_type,hcoord]
    _ ≤ ∑ j, ∑ t, ∑ b, A j b * X t :=
      Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun b _ => hz j t b)))
    _ = (∑ j, ∑ b, A j b) * (∑ t, X t) := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_mul]
    _ ≤ (∑ j, ∑ b, A j b) * ((K : ℝ) * ((n : ℝ)*P)) :=
      mul_le_mul_of_nonneg_left hX (by dsimp [A]; positivity)
    _ = _ := by unfold mimoGainEnergy; dsimp [A]; ring

noncomputable def mimoEnvelopeVariance {K M N : ℕ} (H : ConstantMimoChannel K M N) (P : ℝ) : ℝ≥0 :=
  Real.toNNReal (1 + mimoGainEnergy H * P)

theorem mimoEnvelopeVariance_val {K M N : ℕ} (H : ConstantMimoChannel K M N) {P : ℝ} (hP : 0 ≤ P) :
    (mimoEnvelopeVariance H P : ℝ) = 1 + mimoGainEnergy H * P := by
  unfold mimoEnvelopeVariance
  exact Real.coe_toNNReal _ (by have := mimoGainEnergy_nonneg H; positivity)

private theorem coherentMean_energy_div_bound {K M N n : ℕ} (H : ConstantMimoChannel K M N)
    (code : ConstantMimoCode K M N n) (w : ∀ i, Fin (code.messages i))
    {P : ℝ} (hP : 0 ≤ P) (hcode : code.RespectsPower P) :
    (∑ r, (coherentMean code w H r)^2) / (mimoEnvelopeVariance H P : ℝ) ≤ n := by
  rw [mimoEnvelopeVariance_val H hP]
  have h := mimoGainEnergy_nonneg H
  apply (div_le_iff₀ (by positivity)).mpr
  exact (coherentMean_energy_le H code w hcode).trans (by nlinarith)

private theorem coherentCode_success_bound {K M N n : ℕ} (H : ConstantMimoChannel K M N)
    (code : ConstantMimoCode K M N n) {P : ℝ} (hP : 0 ≤ P) (hcode : code.RespectsPower P) :
    (1 - code.averageError H) * (Fintype.card (∀ i, Fin (code.messages i)) : ℝ) ≤
      Real.sqrt (2*(mimoEnvelopeVariance H P : ℝ))^(K*n*N*2) * Real.exp n := by
  classical
  let W := ∀ i, Fin (code.messages i)
  let S := fun w : W => (mimoErrorRegion code w)ᶜ
  let v := mimoEnvelopeVariance H P
  let f := gaussianEnvelope (ι := MimoRealOutputIndex K N n) v
  let C := Real.sqrt (2*(v : ℝ))^(K*n*N*2) * Real.exp n
  have hv : 1 ≤ v := by
    have h₀ := mimoGainEnergy_nonneg H
    exact_mod_cast (show (1 : ℝ) ≤ (v : ℝ) by rw [mimoEnvelopeVariance_val H hP]; nlinarith)
  have hv₀ : v ≠ 0 := (zero_lt_one.trans_le hv).ne'
  have hS (w : W) : MeasurableSet (S w) := (mimoErrorRegion_measurable code w).compl
  have hcorrect (w : W) (y : MimoRealOutputIndex K N n → ℝ) :
      y ∈ S w ↔ ∀ j, code.decode j (complexReceiveBlock j y) = w j := by
    simp [S,mimoErrorRegion]
  have hd : Pairwise (Disjoint on S) := by
    intro w w' hw
    apply Set.disjoint_left.mpr
    intro y hy hy'
    apply hw
    funext j
    exact ((hcorrect w y).mp hy j).symm.trans ((hcorrect w' y).mp hy' j)
  have hU : ⋃ w : W, S w = univ := by
    ext y
    refine ⟨fun _ => mem_univ _,fun _ => ?_⟩
    exact mem_iUnion.mpr ⟨fun j => code.decode j (complexReceiveBlock j y), (hcorrect _ _).mpr (fun _ => rfl)⟩
  have hfi : Integrable f := gaussianEnvelope_integrable v
  have hRef : ∑ w : W, ∫ y in S w, f y = 1 := by
    rw [← integral_iUnion_fintype hS hd (fun _ => hfi.integrableOn), hU, setIntegral_univ]
    exact gaussianEnvelope_integral hv₀
  let g := fun w : W => coherentGaussianDensity (coherentMean code w H)
  have hle (w : W) (y : MimoRealOutputIndex K N n → ℝ) : g w y ≤ C * f y := by
    have h0 := coherentGaussianDensity_le_envelope (coherentMean code w H) y hv
    have hcard : Fintype.card (MimoRealOutputIndex K N n) = K*n*N*2 := by
      simp [MimoRealOutputIndex,mul_assoc]
    rw [hcard] at h0
    have hF : 0 ≤ f y := Finset.prod_nonneg (fun i _ => ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
    exact h0.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (coherentMean_energy_div_bound H code w hP hcode)) (by positivity)) hF)
  have hsum : (∑ w : W, ∫ y in S w, g w y) ≤ C := by
    calc
      _ ≤ ∑ w : W, ∫ y in S w, C * f y :=
        Finset.sum_le_sum (fun w _ => setIntegral_mono_on
          (coherentGaussianDensity_integrable _).integrableOn (hfi.const_mul _).integrableOn
          (hS w) (fun y _ => hle w y))
      _ = C := by simp_rw [integral_const_mul,← Finset.mul_sum,hRef,mul_one]
  have hw : ∀ w : W, (∫ y in S w, g w y) = 1 - ∫ y in mimoErrorRegion code w, g w y := by
    intro w
    rw [show S w = (mimoErrorRegion code w)ᶜ from rfl,
      setIntegral_compl (mimoErrorRegion_measurable code w) (coherentGaussianDensity_integrable _),
      coherentGaussianDensity_integral]
  have hcard : (0 : ℝ) < Fintype.card W := by
    letI : Nonempty W := ⟨fun i => ⟨0,code.messages_pos i⟩⟩
    exact_mod_cast Fintype.card_pos (α := W)
  change _ ≤ C
  convert hsum using 1
  simp only [hw,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  unfold ConstantMimoCode.averageError
  change (1 - (∑ w : W, ∫ y in mimoErrorRegion code w, g w y) / (Fintype.card W : ℝ)) *
    (Fintype.card W : ℝ) = _
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hcard.ne']

theorem mimoRateAchievable_sum_le {K M N : ℕ} {H : ConstantMimoChannel K M N}
    {P : ℝ} {R : Fin K → ℝ} (hP : 0 ≤ P) (hR : mimoRateAchievable H P R) :
    (∑ i, R i) ≤ 1 + Real.log 2 + (K : ℝ)*N*Real.log (2*(mimoEnvelopeVariance H P : ℝ)) := by
  obtain ⟨n,hn,hb⟩ := ((eventually_ge_atTop (1 : ℕ)).and (hR (1/2) (by norm_num))).exists
  obtain ⟨code,hcode,hr,he⟩ := hb
  let W := ∀ i, Fin (code.messages i)
  let v : ℝ := mimoEnvelopeVariance H P
  have hv : 1 ≤ v := by
    have h₀ := mimoGainEnergy_nonneg H
    dsimp [v]
    rw [mimoEnvelopeVariance_val H hP]
    nlinarith
  have hv₂ : 0 < 2*v := by linarith
  have hc : (0 : ℝ) ≤ Fintype.card W := by positivity
  have hsize : Real.exp ((n : ℝ) * ∑ i, R i) ≤ Fintype.card W := by
    rw [Finset.mul_sum,Real.exp_sum,Fintype.card_pi,Nat.cast_prod]
    simp only [Fintype.card_fin]
    exact Finset.prod_le_prod₀ (fun i _ => Real.exp_nonneg _) (fun i _ => hr i)
  have hb := coherentCode_success_bound H code hP hcode
  have hh : (Fintype.card W : ℝ)/2 ≤ Real.sqrt (2*v)^(K*n*N*2) * Real.exp n :=
    (show (Fintype.card W : ℝ)/2 ≤ (1 - code.averageError H) * (Fintype.card W : ℝ) by
       nlinarith [mul_nonneg (show 0 ≤ (1/2 : ℝ)-code.averageError H from sub_nonneg.mpr he.le) hc]).trans hb
  have hlog := Real.log_le_log (Real.exp_pos _) (hsize.trans (show
    (Fintype.card W : ℝ) ≤ 2 * (Real.sqrt (2*v)^(K*n*N*2) * Real.exp n) by linarith))
  rw [Real.log_exp,Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity),
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,
    Real.log_sqrt hv₂.le,Real.log_exp] at hlog
  push_cast at hlog
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_contra! h
  have hp := mul_lt_mul_of_pos_left h hn₀
  nlinarith [mul_nonneg (sub_nonneg.mpr hn') h2]

open Lean in
run_cmd do
  for decl in #[``mimoEnvelopeVariance_val, ``coherentMean_energy_div_bound, ``mimoRateAchievable_sum_le] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MimoIcConstantDof
