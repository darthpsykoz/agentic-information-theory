import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.TwoEndedScalars

/-! The analytic case split in the block lemma. -/

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The fallback after the direct matching gain fails, with the printed
lower bound on the excess profile. -/
theorem pairBlock_profile_lower {θ x k H₀ Hk : ℝ} (hθ : 0 < θ)
    (hy : θ < pairGain+pairAlpha*x)
    (h₂ : pairGain+pairAlpha*x-θ/2 < pairYmax)
    (hk : 1 ≤ k) (hH₀ : x+1/4 ≤ H₀)
    (hnear : |k-1/(1-2*(pairGain+pairAlpha*x-θ/2))| ≤ θ/4)
    (hfail : (max (H₀-Hk-θ/4) 0)^2 < k*(pairGain+pairAlpha*x-θ)) :
    4*pairScale (pairGain+pairAlpha*x-θ/2) + 3.69*θ ≤ Hk := by
  let y := pairGain+pairAlpha*x
  let y₂ := y-θ/2
  let k₂ := 1/(1-2*y₂)
  have hy₂ : 0 < y₂ := by dsimp [y₂,y]; linarith only [hy,hθ]
  have hy₂' : y₂ < 0.02607 := lt_trans h₂ pairScalarBounds.2.2.2.2.2
  have hden : 0 < 1-2*y₂ := by linarith only [hy₂']
  have hk₂ : 1 ≤ k₂ := (le_div_iff₀ hden).mpr (by linarith only [hy₂])
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hsc : Real.sqrt y₂ ≤ 0.18 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith only [hy₂']⟩
  have hrootk : 1 ≤ Real.sqrt k := by simpa using (Real.sqrt_le_sqrt hk)
  have hroot₂ : 1 ≤ Real.sqrt k₂ := by simpa using (Real.sqrt_le_sqrt hk₂)
  have hrootdiff : Real.sqrt k-Real.sqrt k₂ ≤ θ/8 := by
    by_cases h : Real.sqrt k₂ ≤ Real.sqrt k
    · have he₁ := Real.sq_sqrt hk₀
      have he₂ := Real.sq_sqrt (show 0 ≤ k₂ by linarith only [hk₂])
      have hnear' : k-k₂ ≤ θ/4 := (abs_le.mp hnear).2
      nlinarith only [he₁,he₂,hnear',mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ Real.sqrt k+Real.sqrt k₂-2 by linarith only [hrootk,hroot₂])]
    · linarith only [lt_of_not_ge h,hθ]
  have hsq : (max (H₀-Hk-θ/4) 0)^2 ≤ k*y₂ := by
    have hm := mul_le_mul_of_nonneg_left (show y-θ ≤ y₂ by dsimp [y₂]; linarith only [hθ]) hk₀
    exact hfail.le.trans hm
  have hrootgain : H₀-Hk-θ/4 ≤ Real.sqrt (k*y₂) :=
    (le_max_left _ _).trans ((Real.le_sqrt (le_max_right _ _) (mul_nonneg hk₀ hy₂.le)).mpr hsq)
  have hreal : k₂*y₂ = pairScale y₂ := by dsimp [k₂,pairScale]; ring
  have hroot : Real.sqrt (k*y₂) ≤ Real.sqrt (pairScale y₂)+0.09*(θ/4) := by
    rw [← hreal,Real.sqrt_mul hk₀,Real.sqrt_mul (show 0 ≤ k₂ by linarith only [hk₂])]
    have hm := mul_le_mul_of_nonneg_right hrootdiff (Real.sqrt_nonneg y₂)
    have hn := mul_le_mul_of_nonneg_left hsc (show 0 ≤ θ/8 by positivity)
    nlinarith only [hm,hn]
  have hα := pairScalarBounds.1
  have ha := pairScalarBounds.2.1
  have hαp : 0 < pairAlpha := by linarith only [hα]
  have hdiv : 3.97*θ ≤ θ/(2*pairAlpha) := by
    apply (le_div_iff₀ (show 0 < 2*pairAlpha by positivity)).mpr
    have hh := mul_nonneg hθ.le (show 0 ≤ 1-3.97*(2*pairAlpha) by linarith only [ha])
    nlinarith only [hh]
  have htan := pairCost_tangent (y:=y₂) ⟨hy₂.le,h₂.le⟩
  have hd : (y₂-pairGain)/pairAlpha = x-θ/(2*pairAlpha) := by
    dsimp [y₂,y]
    field_simp [hαp.ne'] <;> ring
  rw [hd] at htan
  unfold pairCost at htan
  change 4*pairScale y₂+3.69*θ ≤ Hk
  linarith only [htan,hdiv,hroot,hrootgain,hH₀,hθ]

/-- The printed lower bound on the two-ended gain in the fallback case. -/
theorem pairBlock_twoEnded_gain {θ y k Hk V : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1/100))
    (hy : y ∈ Set.Ioo (0 : ℝ) pairYmax) (hk : k ≤ 1.07)
    (hnear : |k-1/(1-2*y)| ≤ θ/4) (hV : V ∈ Set.Icc (0 : ℝ) 1) (hH₁ : Hk ≤ 2)
    (hH₂ : 4*pairScale y + 3.69*θ ≤ Hk) :
    let β := θ/4
    let τ := θ/40
    let S := Hk+k*V
    let u := (1-2*τ)/(2+S)
    1+y ≤ 2*u*(1+3/4*(S-β)-V/4) := by
  let β := θ/4
  let τ := θ/40
  let k₂ := 1/(1-2*y)
  let S := Hk+k*V
  let a := 1/2-y
  let Q := 1+3/4*(S-β)-V/4
  have hymax : y < 0.02607 := hy.2.trans pairScalarBounds.2.2.2.2.2
  have hden : 0 < 1-2*y := by linarith only [hymax]
  have hak : a*k₂ = 1/2 := by dsimp [a,k₂]; field_simp
  have ha : 0.47 < a := by dsimp [a]; linarith only [hymax]
  have ha₀ : 0 ≤ a := by linarith only [ha]
  have hθ₀ : 0 ≤ θ := hθ.1.le
  have ha' : a ≤ 1/2 := by dsimp [a]; linarith only [hy.1]
  have hS : S ≤ 3.07 := by
    have hkV : k*V ≤ 1.07 := (mul_le_mul_of_nonneg_right hk hV.1).trans (by nlinarith only [hV.2])
    dsimp only [S]
    linarith only [hH₁,hkV]
  have hSc : 0 ≤ pairScale y := div_nonneg hy.1.le hden.le
  have hHk : 0 ≤ Hk := by linarith only [hH₂,hSc,hθ.1]
  have hk₂ : 1 ≤ k₂ := (le_div_iff₀ hden).mpr (by linarith only [hy.1])
  have hk' : 0 ≤ k := by
    have hh : -(θ/4) ≤ k-k₂ := (abs_le.mp hnear).1
    linarith only [hk₂,hh,hθ.2]
  have hS' : 0 ≤ S := add_nonneg hHk (mul_nonneg hk' hV.1)
  have hSQ : 4*τ*Q ≤ 13.3*τ := by
    have hQ : 4*Q ≤ 13.3 := by dsimp [Q,β]; linarith only [hS,hV.1,hθ.1]
    have hh := mul_le_mul_of_nonneg_right hQ (show 0 ≤ τ by exact div_nonneg hθ₀ (by norm_num))
    nlinarith only [hh]
  have hlhs : 2*y+1.73*θ-θ/8 ≤ a*S - V/2 := by
    have hterm : a*(4*pairScale y) = 2*y := by dsimp [a,pairScale]; field_simp; ring
    have hθ' := mul_le_mul_of_nonneg_right ha.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3.69) hθ₀)
    have hprod := mul_le_mul_of_nonneg_left hH₂ (show 0 ≤ a by linarith only [ha])
    have hlo : -(θ/4) ≤ k-k₂ := (abs_le.mp hnear).1
    have hVk := mul_le_mul_of_nonneg_left hlo (mul_nonneg ha₀ hV.1)
    have hVa : a*V ≤ 1/2 := ((mul_le_mul_of_nonneg_left hV.2 ha₀).trans_eq (mul_one a)).trans ha'
    have hVt := mul_le_mul_of_nonneg_right hVa (div_nonneg hθ₀ (by norm_num : (0 : ℝ) ≤ 4))
    dsimp only [S]
    nlinarith only [hterm,hak,hθ',hprod,hVk,hVt,hθ.1]
  have hgoal : (1+y)*(2+S) ≤ 2*Q-13.3*τ := by
    dsimp only [a,Q,β,τ] at hlhs ⊢
    nlinarith only [hlhs,hθ.1]
  have hfin : (1+y)*(2+S) ≤ 2*(1-2*τ)*Q := by nlinarith only [hgoal,hSQ]
  change 1+y ≤ 2*((1-2*τ)/(2+S))*Q
  calc
    1+y ≤ (2*(1-2*τ)*Q)/(2+S) := (le_div_iff₀ (show 0 < 2+S by linarith only [hS'])).mpr hfin
    _ = _ := by ring

/-- The manuscript's finite grid contains a threshold within one mesh point
of the ideal multiplier. -/
theorem pairBlock_grid {θ y : ℝ} (hθ : 0 < θ) (hy : y ∈ Set.Ioo (0 : ℝ) pairYmax) :
    ∃ i ≤ ⌈(0.06 : ℝ)/(θ/4)⌉₊,
      let k := 1+(i : ℝ)*(θ/4)
      1 ≤ k ∧ k ≤ 1.06 ∧ |k-1/(1-2*y)| ≤ θ/4 := by
  let ξ := θ/4
  let k₂ := 1/(1-2*y)
  let z := (k₂-1)/ξ
  let i := ⌊z⌋₊
  have hy' := hy.2.trans pairScalarBounds.2.2.2.2.2
  have hξ : 0 < ξ := by dsimp [ξ]; positivity
  have hdy : 0 < 1-2*y := by linarith only [hy']
  have hl : 1 ≤ k₂ := (le_div_iff₀ hdy).mpr (by linarith only [hy.1])
  have hk₂ : k₂ ≤ 1.06 := (div_le_iff₀ hdy).mpr (by linarith only [hy'])
  have hz : 0 ≤ z := div_nonneg (sub_nonneg.mpr hl) hξ.le
  have hi : (i : ℝ) ≤ z := Nat.floor_le hz
  have hi' : z < (i : ℝ)+1 := Nat.lt_floor_add_one _
  have hK₁ := (le_div_iff₀ hξ).mp hi
  have hK₂ := (div_lt_iff₀ hξ).mp hi'
  have hn : (i : ℝ) ≤ (⌈(0.06 : ℝ)/ξ⌉₊ : ℕ) := hi.trans <|
    (div_le_div_of_nonneg_right (show k₂-1 ≤ 0.06 from by linarith only [hk₂]) hξ.le).trans (Nat.le_ceil _)
  refine ⟨i,by exact_mod_cast hn,?_,?_,?_⟩
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hξ.le)
  · change 1+(i : ℝ)*ξ ≤ 1.06
    linarith only [hK₁,hk₂]
  · change |1+(i : ℝ)*ξ-k₂| ≤ ξ
    exact abs_le.mpr ⟨by nlinarith only [hK₂],by linarith only [hK₁,hξ]⟩

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
