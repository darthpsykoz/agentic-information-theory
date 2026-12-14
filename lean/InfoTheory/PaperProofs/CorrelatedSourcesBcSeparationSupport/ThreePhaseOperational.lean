import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.AsymmetricOperationalBound

/-! The operational three-block limit and the asymmetric LP lower bound. -/

open InfoTheory.Bridge InfoTheory.Problems.CorrelatedSourcesOverBc Filter
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private def phaseSimplex (p : Fin 3 → ℝ) : Prop :=
  (∀ j, 0 ≤ p j) ∧ p 0+p 1+p 2 = 1

private noncomputable def phaseLength (p : Fin 3 → ℝ) (n : ℕ) : Fin 3 → ℕ :=
  ![⌊p 0*(n : ℝ)⌋₊,⌊p 1*(n : ℝ)⌋₊,n-(⌊p 0*(n : ℝ)⌋₊+⌊p 1*(n : ℝ)⌋₊)]

private theorem phaseLength_casts {p : Fin 3 → ℝ} (hp : phaseSimplex p) (n : ℕ) :
    phaseLength p n 0 + phaseLength p n 1 + phaseLength p n 2 = n ∧
      ∀ j, |(phaseLength p n j : ℝ) - p j*n| ≤ 2 := by
  let x := p 0*(n : ℝ)
  let y := p 1*(n : ℝ)
  have h₁ : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (mul_nonneg (hp.1 0) (Nat.cast_nonneg n))
  have h₂ : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (mul_nonneg (hp.1 1) (Nat.cast_nonneg n))
  have h₁' := Nat.lt_floor_add_one x
  have h₂' := Nat.lt_floor_add_one y
  have hP := hp.2
  have hp₂ := hp.1 2
  have hneg : 0 ≤ p 2*(n : ℝ) := by positivity
  have he : x+y+p 2*(n : ℝ) = n := by dsimp [x,y]; linear_combination (n : ℝ) * hP
  have hN : ⌊x⌋₊+⌊y⌋₊ ≤ n := by exact_mod_cast (show (⌊x⌋₊ : ℝ)+(⌊y⌋₊ : ℝ) ≤ n by linarith)
  refine ⟨Nat.add_sub_of_le hN,?_⟩
  intro j
  fin_cases j
  · change |(⌊x⌋₊ : ℝ)-x| ≤ 2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change |(⌊y⌋₊ : ℝ)-y| ≤ 2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · change |((n-(⌊x⌋₊+⌊y⌋₊) : ℕ) : ℝ)-p 2*n| ≤ 2
    rw [Nat.cast_sub hN,Nat.cast_add]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private noncomputable def phaseSourceLength (p : Fin 3 → ℝ) (ρ : ℝ) (n : ℕ) (j : Fin 3) : ℕ :=
  ⌊ρ*(phaseLength p n j : ℝ)⌋₊

private theorem phaseSourceLength_estimate {p : Fin 3 → ℝ} {ρ : ℝ} (hp : phaseSimplex p) (hρ : 0 ≤ ρ)
    (n : ℕ) (j : Fin 3) : |(phaseSourceLength p ρ n j : ℝ)-ρ*p j*n| ≤ 2*ρ+1 := by
  let k := phaseSourceLength p ρ n j
  let x := (phaseLength p n j : ℝ)
  have hL := abs_le.mp ((phaseLength_casts hp n).2 j)
  have h₁ : (k : ℝ) ≤ ρ*x := Nat.floor_le (mul_nonneg hρ (Nat.cast_nonneg _))
  have h₂ : ρ*x < k+1 := Nat.lt_floor_add_one _
  have hl := mul_le_mul_of_nonneg_left hL.1 hρ
  have hu := mul_le_mul_of_nonneg_left hL.2 hρ
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem phaseLengths_eventually_large {p : Fin 3 → ℝ} {ρ : ℝ} (hp : phaseSimplex p)
    (hp' : ∀ j, 0 < p j) (hρ : 0 < ρ) (N K : ℕ) (j : Fin 3) :
    ∀ᶠ n : ℕ in atTop, N ≤ phaseLength p n j ∧ K ≤ phaseSourceLength p ρ n j := by
  let B := max (N : ℝ) ((K : ℝ)/ρ)
  obtain ⟨L,hL⟩ := exists_nat_ge ((B+2)/p j)
  filter_upwards [eventually_ge_atTop L] with n hn
  have hbig := (div_le_iff₀ (hp' j)).mp (hL.trans (show (L : ℝ) ≤ n by exact_mod_cast hn))
  have hl := (abs_le.mp ((phaseLength_casts hp n).2 j)).1
  have hB : B ≤ (phaseLength p n j : ℝ) := by linarith
  refine ⟨?_,?_⟩
  · exact_mod_cast ((le_max_left (N : ℝ) ((K : ℝ)/ρ)).trans hB)
  · exact Nat.le_floor (by rw [mul_comm ρ]; exact (div_le_iff₀ hρ).mp ((le_max_right (N : ℝ) ((K : ℝ)/ρ)).trans hB))

private noncomputable def phaseDot (p H : Fin 3 → ℝ) : ℝ := ∑ j, p j*H j

private theorem phase_rpow_small {p : Fin 3 → ℝ} {ρ r ε : ℝ} (H : Fin 3 → ℝ)
    (hp : phaseSimplex p) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (he : 0 < ε)
    (hgap : r = 0 ∨ r < ρ * phaseDot p H) : ∀ᶠ n : ℕ in atTop,
    ((messageCount n r : ℝ)-1) * (2 : ℝ)^(-(∑ j, (phaseSourceLength p ρ n j : ℝ) * H j)) ≤ ε := by
  by_cases hz : r = 0
  · simp [hz,he.le]
  let D := ρ*phaseDot p H-r
  have hd : 0 < D := sub_pos.mpr (hgap.resolve_left hz)
  let B := (2*ρ+1) * ∑ j, |H j|
  obtain ⟨K,hK⟩ := exists_nat_ge ((B-log2 ε)/D)
  filter_upwards [eventually_ge_atTop K] with n hn
  have hlarge := (div_le_iff₀ hd).mp (hK.trans (show (K : ℝ) ≤ n by exact_mod_cast hn))
  have hc (j : Fin 3) : ρ*p j*n*H j - (phaseSourceLength p ρ n j : ℝ)*H j ≤ (2*ρ+1)*|H j| := by
    have h := mul_le_mul_of_nonneg_right (phaseSourceLength_estimate hp hρ n j) (abs_nonneg (H j))
    rw [← abs_mul, sub_mul] at h
    linarith only [(neg_le_abs _).trans h]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hmul : (∑ j, ρ*p j*(n : ℝ)*H j) = n*(ρ*phaseDot p H) := by
    unfold phaseDot
    rw [Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hmul] at hsum
  have hExp : (n : ℝ)*r - (∑ j, (phaseSourceLength p ρ n j : ℝ)*H j) ≤ log2 ε := by
    change _ - _ ≤ B at hsum
    dsimp only [D] at hlarge
    nlinarith only [hlarge,hsum]
  have hx : 1 ≤ (2 : ℝ)^((n : ℝ)*r) := Real.one_le_rpow (by norm_num) (by positivity)
  have hcount : (messageCount n r : ℝ) ≤ (2 : ℝ)^((n : ℝ)*r) := by
    unfold messageCount
    rw [Nat.cast_max]
    exact max_le hx (Nat.floor_le (by linarith))
  have hrpow : (2 : ℝ) ^ log2 ε = ε := Real.rpow_logb (by norm_num) (by norm_num) he
  calc
    _ ≤ (2 : ℝ)^((n : ℝ)*r) * (2 : ℝ)^(-(∑ j, (phaseSourceLength p ρ n j : ℝ)*H j)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = (2 : ℝ)^((n : ℝ)*r - (∑ j, (phaseSourceLength p ρ n j : ℝ)*H j)) := by
      rw [sub_eq_add_neg,Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ)^log2 ε := Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
    _ = ε := hrpow

private theorem phaseDot_three (p : Fin 3 → ℝ) (a b c : ℝ) :
    phaseDot p ![a,b,c] = p 0*a+p 1*b+p 2*c := by simp [phaseDot,Fin.sum_univ_three]

private theorem exponent_slack {ρ r₀ r₁ r₂ : ℝ} (p : Fin 3 → ℝ) (H₀ H₁ H₂ H₃ : Fin 3 → ℝ)
    (hρ : 0 < ρ)
    (h₀₁ : r₀ = 0 ∨ r₀ < ρ*phaseDot p H₀) (h₀₂ : r₀ = 0 ∨ r₀ < ρ*phaseDot p H₁)
    (h₁ : r₁ = 0 ∨ r₁ < ρ*phaseDot p H₂) (h₂ : r₂ = 0 ∨ r₂ < ρ*phaseDot p H₃) :
    ∃ δ > 0, (r₀ = 0 ∨ r₀ < ρ*(phaseDot p H₀ - 3*δ)) ∧
      (r₀ = 0 ∨ r₀ < ρ*(phaseDot p H₁ - 3*δ)) ∧
      (r₁ = 0 ∨ r₁ < ρ*(phaseDot p H₂ - 3*δ)) ∧
      (r₂ = 0 ∨ r₂ < ρ*(phaseDot p H₃ - 3*δ)) := by
  let g (r : ℝ) (H : Fin 3 → ℝ) := if r = 0 then 1 else ρ*phaseDot p H-r
  have gpos (r : ℝ) (H : Fin 3 → ℝ) (hr : r = 0 ∨ r < ρ*phaseDot p H) : 0 < g r H := by
    unfold g
    split_ifs with h
    · norm_num
    · exact sub_pos.mpr (hr.resolve_left h)
  let c := min (min (g r₀ H₀) (g r₀ H₁)) (min (g r₁ H₂) (g r₂ H₃))
  let δ := c/(6*ρ)
  have hc : 0 < c := lt_min (lt_min (gpos _ _ h₀₁) (gpos _ _ h₀₂)) (lt_min (gpos _ _ h₁) (gpos _ _ h₂))
  have hd : 0 < δ := div_pos hc (by positivity)
  have hmul : 6*ρ*δ = c := mul_div_cancel₀ _ (by positivity)
  have hgo (r : ℝ) (H : Fin 3 → ℝ) (hb : c ≤ g r H) : r = 0 ∨ r < ρ*(phaseDot p H - 3*δ) := by
    by_cases h : r = 0
    · exact Or.inl h
    · right
      dsimp only [g] at hb
      rw [ite_eq_right h] at hb
      linarith only [hb,hmul,mul_pos hρ hd]
  exact ⟨δ,hd,hgo _ _ ((min_le_left _ _).trans (min_le_left _ _)),
    hgo _ _ ((min_le_left _ _).trans (min_le_right _ _)),
    hgo _ _ ((min_le_right _ _).trans (min_le_left _ _)),hgo _ _ ((min_le_right _ _).trans (min_le_right _ _))⟩

section Information

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V] [Nonempty X]

omit [Nonempty X] in
set_option maxHeartbeats 1800000 in
/-- The strict rate constraints of the three common-bearing phases. -/
theorem three_phase_interior_achievable (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    {ρ : ℝ} (r : Rates) (p : Fin 3 → ℝ) (hρ : 0 < ρ) (hp : phaseSimplex p) (hp' : ∀ j, 0 < p j)
    (hBC : IsBcTransmissibleAtRatio P W ρ) (hr : ∀ j, 0 ≤ r j)
    (h₀₁ : r 0 = 0 ∨ r 0 < ρ*phaseDot p ![shannonEntropy P.fst,mutualInfo P,shannonEntropy P.fst])
    (h₀₂ : r 0 = 0 ∨ r 0 < ρ*phaseDot p ![mutualInfo P,shannonEntropy P.snd,shannonEntropy P.snd])
    (h₁ : r 1 = 0 ∨ r 1 < ρ*phaseDot p ![0,shannonEntropy P-shannonEntropy P.snd,0])
    (h₂ : r 2 = 0 ∨ r 2 < ρ*phaseDot p ![shannonEntropy P-shannonEntropy P.fst,0,0]) :
    IsCommonPrivateAchievable W r := by
  let a := shannonEntropy P-shannonEntropy P.snd
  let b := shannonEntropy P-shannonEntropy P.fst
  let I := mutualInfo P
  let HU := shannonEntropy P.fst
  let HV := shannonEntropy P.snd
  obtain ⟨δ,hδ,g₀₁,g₀₂,g₁,g₂⟩ := exponent_slack p _ _ _ _ hρ h₀₁ h₀₂ h₁ h₂
  have he₁ : phaseDot p ![HU-δ,I-3*δ,HU-δ] ≥ phaseDot p ![HU,I,HU]-3*δ := by
    simp only [phaseDot_three]
    nlinarith only [hp.2,mul_nonneg hδ.le (hp.1 0),mul_nonneg hδ.le (hp.1 2),congrArg (δ*·) hp.2]
  have he₂ : phaseDot p ![I-3*δ,HV-δ,HV-δ] ≥ phaseDot p ![I,HV,HV]-3*δ := by
    simp only [phaseDot_three]
    nlinarith only [mul_nonneg hδ.le (hp.1 1),mul_nonneg hδ.le (hp.1 2),congrArg (δ*·) hp.2]
  have he₃ : phaseDot p ![0,a-2*δ,0] ≥ phaseDot p ![0,a,0]-3*δ := by
    simp only [phaseDot_three]
    nlinarith only [mul_nonneg hδ.le (hp.1 0),mul_nonneg hδ.le (hp.1 2),hδ,congrArg (δ*·) hp.2]
  have he₄ : phaseDot p ![b-2*δ,0,0] ≥ phaseDot p ![b,0,0]-3*δ := by
    simp only [phaseDot_three]
    nlinarith only [mul_nonneg hδ.le (hp.1 1),mul_nonneg hδ.le (hp.1 2),hδ,congrArg (δ*·) hp.2]
  let H₀₁ : Fin 3 → ℝ := ![HU-δ,I-3*δ,HU-δ]
  let H₀₂ : Fin 3 → ℝ := ![I-3*δ,HV-δ,HV-δ]
  let H₁ : Fin 3 → ℝ := ![0,a-2*δ,0]
  let H₂ : Fin 3 → ℝ := ![b-2*δ,0,0]
  have relax (x A B : ℝ) (hg : x=0 ∨ x < ρ*A) (he : A ≤ B) : x=0 ∨ x < ρ*B :=
    hg.imp id (fun h => h.trans_le (mul_le_mul_of_nonneg_left he hρ.le))
  refine ⟨hr,fun ε hε => ?_⟩
  obtain ⟨K,hK⟩ := joint_aep_prob_tendsto_one P hδ (show 0 < ε/16 by positivity)
  obtain ⟨N,hN⟩ := hBC.2 (ε/16) (by positivity)
  have hf₁ := phase_rpow_small H₀₁ hp hρ.le (hr 0) (show 0 < ε/16 by positivity) (relax _ _ _ g₀₁ he₁)
  have hf₂ := phase_rpow_small H₀₂ hp hρ.le (hr 0) (show 0 < ε/16 by positivity) (relax _ _ _ g₀₂ he₂)
  have hf₃ := phase_rpow_small H₁ hp hρ.le (hr 1) (show 0 < (ε/8)^2 by positivity) (relax _ _ _ g₁ he₃)
  have hf₄ := phase_rpow_small H₂ hp hρ.le (hr 2) (show 0 < (ε/8)^2 by positivity) (relax _ _ _ g₂ he₄)
  apply eventually_atTop.mp
  filter_upwards [phaseLengths_eventually_large hp hp' hρ N K 0, phaseLengths_eventually_large hp hp' hρ N K 1,
    phaseLengths_eventually_large hp hp' hρ N K 2,hf₁,hf₂,hf₃,hf₄] with n hL₁ hL₂ hL₃ f₁ f₂ f₃ f₄
  let n₁ := phaseLength p n 0
  let n₂ := phaseLength p n 1
  let n₃ := phaseLength p n 2
  let k₁ := phaseSourceLength p ρ n 0
  let k₂ := phaseSourceLength p ρ n 1
  let k₃ := phaseSourceLength p ρ n 2
  let M₀ := messageCount n (r 0)
  let M₁ := messageCount n (r 1)
  let M₂ := messageCount n (r 2)
  have hM (x : ℝ) : (messageCount n x) ≠ 0 := (Nat.zero_lt_one.trans_le (le_max_left 1 _)).ne'
  let : NeZero M₀ := ⟨hM (r 0)⟩
  let : NeZero M₁ := ⟨hM (r 1)⟩
  let : NeZero M₂ := ⟨hM (r 2)⟩
  obtain ⟨enc₁,d₁₁,d₁₂,e₁⟩ := hN n₁ hL₁.1
  obtain ⟨enc₂,d₂₁,d₂₂,e₂⟩ := hN n₂ hL₂.1
  obtain ⟨enc₃,d₃₁,d₃₂,e₃⟩ := hN n₃ hL₃.1
  obtain ⟨C,hC⟩ := exists_threePhase_code (M₀ := M₀) (M₁ := M₁) (M₂ := M₂)
    P W δ enc₁ enc₂ enc₃ d₁₁ d₁₂ d₂₁ d₂₂ d₃₁ d₃₂
  have hprim : ((M₀ : ℝ)-1) * threePhasePackingBound P k₁ k₂ k₃ δ ≤ ε/8 := by
    unfold threePhasePackingBound
    simp only [Fin.sum_univ_three,H₀₁,H₀₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons] at f₁ f₂
    rw [show -(k₁*(shannonEntropy P.fst-δ))-k₂*(mutualInfo P-3*δ)-k₃*(shannonEntropy P.fst-δ) =
      -(k₁*(HU-δ)+k₂*(I-3*δ)+k₃*(HU-δ)) by dsimp [HU,I]; ring,
      show -(k₁*(mutualInfo P-3*δ))-k₂*(shannonEntropy P.snd-δ)-k₃*(shannonEntropy P.snd-δ) =
      -(k₁*(I-3*δ)+k₂*(HV-δ)+k₃*(HV-δ)) by dsimp [HV,I]; ring]
    change ((M₀ : ℝ)-1)*(2 : ℝ)^(-(k₁*(HU-δ)+k₂*(I-3*δ)+k₃*(HU-δ))) ≤ ε/16 at f₁
    change ((M₀ : ℝ)-1)*(2 : ℝ)^(-(k₁*(I-3*δ)+k₂*(HV-δ)+k₃*(HV-δ))) ≤ ε/16 at f₂
    linarith only [f₁,f₂]
  simp only [Fin.sum_univ_three,H₁,H₂,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons,mul_zero,zero_add,add_zero] at f₃ f₄
  have hh₁ := Real.sqrt_le_sqrt f₃
  have hh₂ := Real.sqrt_le_sqrt f₄
  simp only [Real.sqrt_sq (show 0 ≤ ε/8 by positivity)] at hh₁ hh₂
  change Real.sqrt (((M₁ : ℝ)-1)*(2 : ℝ)^(-(k₂*(a-2*δ)))) ≤ ε/8 at hh₁
  change Real.sqrt (((M₂ : ℝ)-1)*(2 : ℝ)^(-(k₁*(b-2*δ)))) ≤ ε/8 at hh₂
  have ht₁ := hK k₁ hL₁.2
  have ht₂ := hK k₂ hL₂.2
  have ht₃ := hK k₃ hL₃.2
  have hC' : C.averageError ≤ ε := by
    change bcJsccError P W k₁ n₁ enc₁ d₁₁ d₁₂ ≤ ε/16 at e₁
    change bcJsccError P W k₂ n₂ enc₂ d₂₁ d₂₂ ≤ ε/16 at e₂
    change bcJsccError P W k₃ n₃ enc₃ d₃₁ d₃₂ ≤ ε/16 at e₃
    change C.averageError ≤
      (bcJsccError P W k₁ n₁ enc₁ d₁₁ d₁₂ +
        2 * (1 - ∑ z ∈ jointTypicalSet P k₁ δ, (jointIidDist P k₁).pmf z) +
        (1/2)*Real.sqrt (((M₂ : ℝ)-1) * (2 : ℝ)^(-(k₁*(b-2*δ))))) +
      (bcJsccError P W k₂ n₂ enc₂ d₂₁ d₂₂ +
        2 * (1 - ∑ z ∈ jointTypicalSet P k₂ δ, (jointIidDist P k₂).pmf z) +
        (1/2)*Real.sqrt (((M₁ : ℝ)-1) * (2 : ℝ)^(-(k₂*(a-2*δ))))) +
      (bcJsccError P W k₃ n₃ enc₃ d₃₁ d₃₂ +
        (1 - ∑ z ∈ jointTypicalSet P k₃ δ, (jointIidDist P k₃).pmf z)) +
      ((M₀ : ℝ)-1)*threePhasePackingBound P k₁ k₂ k₃ δ at hC
    linarith only [hC,e₁,e₂,e₃,ht₁,ht₂,ht₃,hprim,hh₁,hh₂,hε]
  change ∃ C : CommonPrivateCode W n M₀ M₁ M₂, C.averageError ≤ ε
  rw [← (phaseLength_casts hp n).1]
  exact ⟨C,hC'⟩

private theorem three_phase_point_interior (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hh : (sourceLpEntropies P).InOpenCone) (hρ : 0 < optimalBcTransmissionRatio P W)
    (p : Fin 3 → ℝ) (hp : phaseSimplex p) (hp' : ∀ j, 0 < p j) :
    optimalBcTransmissionRatio P W • threePhasePoint (sourceLpEntropies P) (p 0) (p 1) (p 2) ∈
      commonPrivateCapacity W := by
  let h := sourceLpEntropies P
  let ρ := optimalBcTransmissionRatio P W
  let x := threePhasePoint h (p 0) (p 1) (p 2)
  have hP : 0 < shannonEntropy P := h.h₁₂_pos hh
  have hset : {s : ℝ | IsBcTransmissibleAtRatio P W s}.Nonempty := ⟨0,zero_transmissible P W⟩
  have hbd := bcTransmissibleRates_bddAbove P W hP
  have hx (j : Fin 3) : 0 ≤ x j := by
    have hh₁ := h.h₁_pos hh
    have hh₂ := h.h₂_pos hh
    fin_cases j
    · change 0 ≤ min (p 0*h.h₁+p 1*h.i+p 2*h.h₁) (p 0*h.i+p 1*h.h₂+p 2*h.h₂)
      exact le_min (add_nonneg (add_nonneg (mul_nonneg (hp.1 0) hh₁.le)
        (mul_nonneg (hp.1 1) hh.2.2.le)) (mul_nonneg (hp.1 2) hh₁.le))
        (add_nonneg (add_nonneg (mul_nonneg (hp.1 0) hh.2.2.le)
          (mul_nonneg (hp.1 1) hh₂.le)) (mul_nonneg (hp.1 2) hh₂.le))
    · exact mul_nonneg (hp.1 1) hh.1.le
    · exact mul_nonneg (hp.1 0) hh.2.1.le
  let G (s : ℝ) := s • x
  have hG : Continuous G := continuous_id.smul continuous_const
  have hcl : ρ ∈ closure (Set.Ioo (0 : ℝ) ρ) := by
    rw [closure_Ioo hρ.ne]
    exact ⟨hρ.le,le_rfl⟩
  change G ρ ∈ closure {z | IsCommonPrivateAchievable W z}
  refine closure_mono ?_ (mem_closure_image hG.continuousAt hcl)
  rintro _ ⟨s,⟨hs₀,hsρ⟩,rfl⟩
  obtain ⟨ρ',hBC,hs'⟩ := exists_lt_of_lt_csSup hset hsρ
  have hρ' : 0 < ρ' := hs₀.trans hs'
  have hstrict (j : Fin 3) (H : ℝ) (hH : x j ≤ H) : s*x j = 0 ∨ s*x j < ρ'*H := by
    rcases eq_or_lt_of_le (hx j) with he|he
    · exact Or.inl (by rw [← he,mul_zero])
    · exact Or.inr ((mul_lt_mul_of_pos_right hs' he).trans_le (mul_le_mul_of_nonneg_left hH hρ'.le))
  refine three_phase_interior_achievable P W (G s) p hρ' hp hp' hBC
    (fun j => mul_nonneg hs₀.le (hx j)) (hstrict 0 _ ?_) (hstrict 0 _ ?_) (hstrict 1 _ ?_) (hstrict 2 _ ?_)
  · rw [phaseDot_three]
    exact min_le_left _ _
  · rw [phaseDot_three]
    exact min_le_right _ _
  · rw [phaseDot_three,mul_zero,mul_zero,zero_add,add_zero]
    exact le_rfl
  · rw [phaseDot_three,mul_zero,mul_zero,add_zero,add_zero]
    exact le_rfl

private theorem continuous_scaledThreePhasePoint (h : LPEntropies) (s : ℝ) :
    Continuous (fun z : Fin 3 → ℝ => s • threePhasePoint h (z 0) (z 1) (z 2)) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp only [threePhasePoint, rates, Pi.smul_apply] <;> fun_prop

private theorem approximate_phaseSimplex (p : Fin 3 → ℝ) (hp : phaseSimplex p) :
    ∃ q : ℕ → Fin 3 → ℝ, Tendsto q atTop (𝓝 p) ∧
      (∀ n, phaseSimplex (q n)) ∧ ∀ n j, 0 < q n j := by
  let d (n : ℕ) : ℝ := 1/(n+2 : ℕ)
  let q (n : ℕ) (j : Fin 3) := (1-d n)*p j + d n/3
  have hd : Tendsto d atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)
  have hd' (n : ℕ) : d n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn : (1 : ℝ) < (n+2 : ℕ) := by exact_mod_cast (show 1 < n+2 by omega)
    exact ⟨by dsimp [d]; positivity,(div_lt_one (by linarith)).mpr hn⟩
  have hq (n : ℕ) (j : Fin 3) : 0 < q n j :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (hd' n).2.le) (hp.1 j))
      (div_pos (hd' n).1 (by norm_num))
  have hq' (n : ℕ) : phaseSimplex (q n) := by
    refine ⟨fun j => (hq n j).le,?_⟩
    change (1-d n)*p 0+d n/3+((1-d n)*p 1+d n/3)+((1-d n)*p 2+d n/3) = 1
    linear_combination (1-d n) * hp.2
  have hlim : Tendsto q atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr
    intro j
    have h : Tendsto (fun n => (1-d n)*p j + d n/3) atTop (𝓝 ((1-0)*p j+0/3)) :=
      ((tendsto_const_nhds.sub hd).mul tendsto_const_nhds).add (hd.div_const 3)
    simpa only [sub_zero,one_mul,zero_div,add_zero] using h
  exact ⟨q,hlim,hq',hq⟩

/-- The printed three-phase common/private point belongs to the actual closed
capacity region for all phase fractions, including zero-length phases. -/
theorem three_phase_ratePoint_mem_capacity (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hh : (sourceLpEntropies P).InOpenCone) (hρ : 0 < optimalBcTransmissionRatio P W)
    (α β γ : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ) (hs : α+β+γ = 1) :
    optimalBcTransmissionRatio P W • threePhasePoint (sourceLpEntropies P) α β γ ∈ commonPrivateCapacity W := by
  let p : Fin 3 → ℝ := ![α,β,γ]
  have hp : phaseSimplex p := by
    refine ⟨fun j => ?_,hs⟩
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  obtain ⟨q,hq,hq',hqpos⟩ := approximate_phaseSimplex p hp
  let f (z : Fin 3 → ℝ) := optimalBcTransmissionRatio P W • threePhasePoint (sourceLpEntropies P) (z 0) (z 1) (z 2)
  have hf : Continuous f := continuous_scaledThreePhasePoint _ _
  have hlim : Tendsto (f ∘ q) atTop (𝓝 (f p)) := hf.continuousAt.tendsto.comp hq
  have hclosed : IsClosed (commonPrivateCapacity W) := isClosed_closure
  have hmem (n : ℕ) : (f ∘ q) n ∈ commonPrivateCapacity W :=
    three_phase_point_interior P W hh hρ (q n) (hq' n) (hqpos n)
  change f p ∈ commonPrivateCapacity W
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem)

/-- The operational lower inequality in Theorem 4(1) for the full asymmetric LP. -/
theorem asymmetric_lp_operational_lower [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (hh : (sourceLpEntropies P).InOpenCone) (hρ : 0 < optimalBcTransmissionRatio P W) :
    kappaLP (sourceLpEntropies P) ≤ separationRatio P W / optimalBcTransmissionRatio P W :=
  asymmetric_lp_operational_lower_of_threePhase P W hh hρ (three_phase_ratePoint_mem_capacity P W hh hρ)

end Information

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
