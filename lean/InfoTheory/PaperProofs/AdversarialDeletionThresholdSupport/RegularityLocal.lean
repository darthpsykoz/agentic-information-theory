import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityChildRun
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityInner
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.RegularityAllWidths

/-! Both exact local inequalities in the all-subinterval regularity proposition. -/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem windowZeroCount_gapCount (g : ℤ → ℕ) (left : ℤ) (N : ℕ) :
    windowZeroCount (fun j => (g (left+(j : ℤ)) : ℝ)) 0 N = (gapCount g left N : ℝ) := by
  simp [windowZeroCount,gapCount,Nat.cast_sum]

set_option maxHeartbeats 1600000 in
/-- A nonexceptional block with at most two zeros per unit satisfies both
printed all-subinterval inequalities. The label coordinates need only
include every progression width that fits inside the block. -/
theorem regularityLocal_bounds {J : Type*} [Fintype J] [DecidableEq J]
    (g : ℤ → ℕ) (cfg : J → RegularityLabelCoordinate) {L m b l : ℕ}
    (hL : ∀ j, (cfg j).last ≤ L) (hl : 2≤l) (hlm : l≤m) (hb : 0 < b)
    (left : ℤ) (Γ : Set ℝ) (hΓ : ∀ c ∈ Γ, 0 < c)
    (hcfg : ∀ c ∈ Γ, ∀ a k, 0 < a → a≤2*l → pairingWidth a k≤m*b →
      ∃ j, (cfg j).base=a ∧ k≤(cfg j).last ∧ ((cfg j).numerator : ℝ)/(cfg j).denominator=c)
    (hρ : (gapCount g left (m*b) : ℝ)/((m*b : ℕ) : ℝ) ≤ 2)
    (hD : ∀ j : Fin m,
      |(gapCount g (left+((j.val*b : ℕ) : ℤ)) b : ℝ)/(b : ℝ)-
        (gapCount g left (m*b) : ℝ)/((m*b : ℕ) : ℝ)| ≤ 1/(l : ℝ))
    (hTV : ∀ i : Fin m,
      tvDistance (regularityIntervalLabelLaw g cfg hL hb (left+((i.val*b : ℕ) : ℤ)))
        (regularityIntervalLabelLaw g cfg hL (Nat.mul_pos (Nat.lt_of_lt_of_le (by omega : 0 < l) hlm) hb) left) ≤ 1/(l : ℝ)) :
    let B := m*b
    let ρ := (gapCount g left B : ℝ)/(B : ℝ)
    let a (i : ℕ) := (g (left+(i : ℤ)) : ℝ)
    (∀ start N, start+N≤B → |windowZeroCount a start N-ρ*(N : ℝ)| ≤ 7*(B : ℝ)/l) ∧
    (∀ start N, start+N≤B → ∀ c ∈ Γ, ∀ h, 0<h → h≤B →
      |slidingDeficit (fun i => a (start+i)) N c h-(N : ℝ)/(B : ℝ)*slidingDeficit a B c h| ≤
        (5*c+8)*(B : ℝ)/l+3*c*h) := by
  let B := m*b
  let a (i : ℕ) := (g (left+(i : ℤ)) : ℝ)
  let ρ := (gapCount g left B : ℝ)/(B : ℝ)
  have hl' : 0 < l := by omega
  have hm : 0 < m := hl'.trans_le hlm
  have hB : 0 < B := Nat.mul_pos hm hb
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hρ₀ : 0 ≤ ρ := div_nonneg (Nat.cast_nonneg _) hB'.le
  have hBz : (gapCount g left B : ℝ) ≤ 2*(B : ℝ) := (div_le_iff₀ hB').mp hρ
  have hwin (start N : ℕ) : windowZeroCount a start N = (gapCount g (left+(start : ℤ)) N : ℝ) := by
    unfold windowZeroCount gapCount a
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    rw [add_assoc]
  have hshift (start i : ℕ) : a (start+i) = (g (left+(start : ℤ)+(i : ℤ)) : ℝ) := by
    dsimp only [a]
    push_cast
    rw [add_assoc]
  constructor
  · intro start N hN
    rw [hwin]
    exact regularity_zeroCount g left hm hb hl' hN hlm ρ ⟨hρ₀,hρ⟩ hD
  intro start N hN c hc h hh hhB
  change |slidingDeficit (fun i => a (start+i)) N c h-(N : ℝ)/(B : ℝ)*slidingDeficit a B c h| ≤ _
  simp_rw [hshift start]
  have hzB : windowZeroCount a 0 B ≤ 2*(B : ℝ) := by rw [hwin]; simpa only [Nat.cast_zero,add_zero] using hBz
  have hzN : windowZeroCount (fun i => (g (left+(start : ℤ)+(i : ℤ)) : ℝ)) 0 N ≤ 2*(B : ℝ) := by
    rw [windowZeroCount_gapCount]
    exact (Nat.cast_le.mpr (regularityGapCount_inner_le g left hN)).trans hBz
  apply regularity_allWidth_deficit g left (left+(start : ℤ)) (hΓ c hc) hB (by omega) hl hh hhB hzB hzN
  intro a₀ k ha₀ ha₀' hwB
  obtain ⟨j,hbase,hlast,hc'⟩ := hcfg c hc a₀ k ha₀ ha₀' hwB
  let j₀ := regularityFirstChild start b
  let n := regularityRunCount start N b
  let head := regularityHeadWidth start N b
  let U := n*b
  let w := pairingWidth a₀ k
  have hw : 0 < w := Nat.mul_pos ha₀ (by positivity)
  obtain ⟨hj,hfit,hmiss,hU,_,_⟩ := regularityChildRun_geometry start N hb hN
  change j₀+n≤m at hj
  change head+U≤N at hfit
  change N-U≤2*b at hmiss
  change 0<n → start+head=j₀*b at hU
  have hbBl : (b : ℝ) ≤ (B : ℝ)/l := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hl')).mpr
    dsimp only [B]
    push_cast
    rw [mul_comm (b : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlm) (Nat.cast_nonneg b)
  have hmissing : (N : ℝ)-U ≤ 2*(B : ℝ)/l := by
    have hn : ((N-U : ℕ) : ℝ) ≤ 2*(b : ℝ) := by exact_mod_cast hmiss
    rw [Nat.cast_sub (by omega : U≤N)] at hn
    ring_nf at hbBl ⊢
    linarith only [hn,hbBl]
  have hinner : |slidingDeficit (fun i => a (start+head+i)) U c w-
    (U : ℝ)/(B : ℝ)*slidingDeficit a B c w| ≤ c*((B : ℝ)/l+2*w) := by
    by_cases hn : 0<n
    · have hlocal := regularity_inner_progression_width g cfg hL hm hb (first:=j₀) (count:=n) hj
        left j hlast (show 0 ≤ 1/(l : ℝ) by positivity) hTV
      dsimp only at hlocal
      rw [hbase,hc',one_div_mul_eq_div] at hlocal
      have hshiftU (i : ℕ) : a (start+head+i) = (g (left+((j₀*b : ℕ) : ℤ)+(i : ℤ)) : ℝ) := by
        rw [hshift (start+head) i,hU hn]
      simpa only [hshiftU] using hlocal
    · have hzero : U=0 := by simp [U,show n=0 by omega]
      rw [hzero]
      have hF : slidingDeficit (fun i => a (start+head+i)) 0 c w = 0 := by
        unfold slidingDeficit
        rw [show 0+1-w=0 by omega]
        simp
      rw [hF]
      simp only [Nat.cast_zero,zero_div,zero_mul,sub_zero,abs_zero]
      exact mul_nonneg (hΓ c hc).le (by positivity)
  have hprog := slidingDeficit_progression_of_inner a (fun i => Nat.cast_nonneg _) (hΓ c hc).le
    hB hw hN hfit hmissing hinner
  simpa only [hshift start] using hprog

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
