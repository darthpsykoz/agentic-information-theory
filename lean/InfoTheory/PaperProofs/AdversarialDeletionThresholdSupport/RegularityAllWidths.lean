import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.NestedPairing
import Mathlib.Data.Nat.Log

/-! Rounding a general deletion window to the dyadic progression. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- Every positive window is within `h/l` units of one progression width. -/
theorem regularity_progression_width {l h : ℕ} (hl : 0 < l) (hh : 0 < h) :
    ∃ a k : ℕ, 0 < a ∧ a ≤ 2*l ∧
      0 < pairingWidth a k ∧ pairingWidth a k ≤ h ∧ h-pairingWidth a k ≤ h/l := by
  by_cases hcase : h ≤ 2*l
  · exact ⟨h,0,hh,hcase,by simpa [pairingWidth] using hh,by simp [pairingWidth],by simp [pairingWidth]⟩
  let k := (h/l).log2
  let b := 2^k
  let a := h/b
  have hbp : 0 < b := by dsimp only [b]; positivity
  have hq : 0 < h/l := Nat.div_pos (by omega) hl
  have hblo : b ≤ h/l := Nat.log2_self_le hq.ne'
  have hbhi : h/l < b*2 := by
    rw [← pow_succ]
    exact (Nat.log2_lt hq.ne').mp (Nat.lt_succ_self k)
  have had : l*b ≤ h := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hl).mp hblo
  have hab : l ≤ a := (Nat.le_div_iff_mul_le hbp).mpr had
  have hu : h < (b*2)*l := (Nat.div_lt_iff_lt_mul hl).mp hbhi
  have haa : a < 2*l := (Nat.div_lt_iff_lt_mul hbp).mpr (by simpa only [Nat.mul_comm _ b,Nat.mul_assoc] using hu)
  have hwh : pairingWidth a k ≤ h := Nat.div_mul_le_self h b
  have hmod : h-pairingWidth a k = h%b := by
    have hm := Nat.mod_add_div h b
    unfold pairingWidth
    change h-(h/b)*b = h%b
    rw [Nat.mul_comm (h/b) b]
    omega
  exact ⟨a,k,hl.trans_le hab,haa.le,Nat.mul_pos (hl.trans_le hab) hbp,hwh,
    hmod ▸ (Nat.mod_lt h hbp).le.trans hblo⟩

private theorem widthDeficit_rounding_bound (g : ℤ → ℕ) (left : ℤ) {c : ℝ} (hc : 0 < c)
    {B N l w h : ℕ} (hl : 0 < l) (hw : 0 < w) (hwh : w≤h) (hround : h-w≤h/l)
    (hz : windowZeroCount (fun i => (g (left+(i : ℤ)) : ℝ)) 0 N ≤ 2*(B : ℝ)) :
    |slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) N c h -
      slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) N c w| ≤ c*(h : ℝ)/l+4*(B : ℝ)/l := by
  have hh : 0 < (h : ℝ) := Nat.cast_pos.mpr (hw.trans_le hwh)
  have hl' : 0 < (l : ℝ) := Nat.cast_pos.mpr hl
  have hround' : (h : ℝ)-(w : ℝ) ≤ (h : ℝ)/l := by
    have hδ : ((h-w : ℕ) : ℝ) ≤ ((h/l : ℕ) : ℝ) := Nat.cast_le.mpr hround
    rw [Nat.cast_sub hwh] at hδ
    exact hδ.trans ((le_div_iff₀ hl').mpr (by exact_mod_cast Nat.div_mul_le_self h l))
  have hwidth : (w : ℝ) ≤ h := Nat.cast_le.mpr hwh
  have hcoef : 0 ≤ (2*((h : ℝ)-(w : ℝ)))/(h : ℝ) := by positivity
  have hwidth' : (2*((h : ℝ)-(w : ℝ)))/(h : ℝ) ≤ 2/(l : ℝ) := by
    apply (div_le_iff₀ hh).mpr
    have he : 2/(l : ℝ)*(h : ℝ)=2*((h : ℝ)/l) := by ring
    rw [he]
    linarith only [hround']
  have hmain := integerIntervalDeficitLipschitz g (left:=left) (right:=left+(N : ℤ)) (by omega) hc hw hwh
  have hmain' : |slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) N c h -
      slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) N c w| ≤
      c*((h : ℝ)-(w : ℝ)) + (2*((h : ℝ)-(w : ℝ)))/(h : ℝ)*
      windowZeroCount (fun i => (g (left+(i : ℤ)) : ℝ)) 0 N := by
    simpa only [add_sub_cancel_left,Int.toNat_natCast] using hmain
  apply hmain'.trans
  have hc' := mul_le_mul_of_nonneg_left hround' hc.le
  have hz' := (mul_le_mul_of_nonneg_left hz hcoef).trans
    (mul_le_mul_of_nonneg_right hwidth' (by positivity : 0 ≤ 2*(B : ℝ)))
  ring_nf at hc' hz' ⊢
  linarith only [hc',hz']

/-- Extend the progression-width discrepancy to every width with the exact
constants in Proposition 3. -/
theorem regularity_allWidth_deficit (g : ℤ → ℕ) (left start : ℤ) {c : ℝ} (hc : 0 < c)
    {B N l h : ℕ} (hB : 0 < B) (hN : N≤B) (hl : 2≤l) (hh : 0<h) (hhB : h≤B)
    (hzB : windowZeroCount (fun i => (g (left+(i : ℤ)) : ℝ)) 0 B ≤ 2*(B : ℝ))
    (hzN : windowZeroCount (fun i => (g (start+(i : ℤ)) : ℝ)) 0 N ≤ 2*(B : ℝ))
    (hp : ∀ a k, 0<a → a≤2*l → pairingWidth a k≤B →
      |slidingDeficit (fun i => (g (start+(i : ℤ)) : ℝ)) N c (pairingWidth a k)-
        (N : ℝ)/(B : ℝ)*slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) B c (pairingWidth a k)| ≤
        c*(5*(B : ℝ)/l+2*pairingWidth a k)) :
    |slidingDeficit (fun i => (g (start+(i : ℤ)) : ℝ)) N c h -
      (N : ℝ)/(B : ℝ)*slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) B c h| ≤
      (5*c+8)*(B : ℝ)/l+3*c*h := by
  have hl' : 0 < l := by omega
  obtain ⟨a,k,ha,ha₂,hw,hwh,hround⟩ := regularity_progression_width hl' hh
  let w := pairingWidth a k
  let FB (k : ℕ) := slidingDeficit (fun i => (g (left+(i : ℤ)) : ℝ)) B c k
  let FN (k : ℕ) := slidingDeficit (fun i => (g (start+(i : ℤ)) : ℝ)) N c k
  let t := (N : ℝ)/(B : ℝ)
  let E := c*(h : ℝ)/l+4*(B : ℝ)/l
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_one (Nat.cast_pos.mpr hB)).mpr (Nat.cast_le.mpr hN)
  have hF₁ : |FN h-FN w| ≤ E := widthDeficit_rounding_bound g start hc hl' hw hwh hround hzN
  have hF₂ : |FB h-FB w| ≤ E := widthDeficit_rounding_bound g left hc hl' hw hwh hround hzB
  have hp' : |FN w-t*FB w| ≤ c*(5*(B : ℝ)/l+2*w) := hp a k ha ha₂ (hwh.trans hhB)
  have hF₂' : |t*(FB h-FB w)| ≤ E := by
    rw [abs_mul,abs_of_nonneg ht₀]
    exact (mul_le_mul_of_nonneg_left hF₂ ht₀).trans (mul_le_of_le_one_left (by dsimp [E]; positivity) ht₁)
  have hh' : (w : ℝ) ≤ h := Nat.cast_le.mpr hwh
  have hscale : 2/(l : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hl')).mpr (by exact_mod_cast hl)
  have hmul := mul_le_mul_of_nonneg_left hscale (show 0 ≤ c*(h : ℝ) by positivity)
  have hmul' := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 2*c by positivity)
  have he : FN h-t*FB h = (FN h-FN w)+(FN w-t*FB w)-t*(FB h-FB w) := by ring
  change |FN h-t*FB h| ≤ _
  rw [he]
  calc
    _ ≤ |FN h-FN w|+|FN w-t*FB w|+|t*(FB h-FB w)| :=
      (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ E+c*(5*(B : ℝ)/l+2*w)+E := by linarith only [hF₁,hp',hF₂']
    _ ≤ _ := by
      dsimp only [E]
      ring_nf at hmul hmul' ⊢
      linarith only [hmul,hmul']

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
