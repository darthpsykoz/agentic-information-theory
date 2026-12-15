import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTwoEndedActual
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTwoEndedParameters
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairReverse

/-! The local block theorem for the actual word pair in Lemma 11. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

/-- The two all-subinterval estimates of Proposition 3 on a complete block. -/
def PairBlockLocalEstimates (gaps : List ℕ) (l : ℕ) (Γ : Set ℝ) : Prop :=
  let B := gaps.length
  let g := fun j => (gaps.getD j 0 : ℝ)
  (∀ a N, a+N≤B → |windowZeroCount g a N-pairBlockDensity g B*N| ≤ 7*(B : ℝ)/l) ∧
  (∀ a N, a+N≤B → ∀ c ∈ Γ, ∀ h, 0 < h → h ≤ B →
    |slidingDeficit (fun j => g (a+j)) N c h - (N : ℝ)/B*slidingDeficit g B c h|
      ≤ (5*c+8)*(B : ℝ)/l+3*c*h)

private theorem pairDensity_reverse (gaps : List ℕ) :
    pairBlockDensity (fun j => (gaps.reverse.getD j 0 : ℝ)) gaps.reverse.length =
        pairBlockDensity (fun j => (gaps.getD j 0 : ℝ)) gaps.length := by
  rw [List.length_reverse]
  unfold pairBlockDensity
  rw [windowZeroCount_reverse gaps (by simp)]
  simp only [zero_add,Nat.sub_self]

private theorem pairLocalEstimates_reverse (gaps : List ℕ) (l : ℕ) (Γ : Set ℝ)
    (h : PairBlockLocalEstimates gaps l Γ) : PairBlockLocalEstimates gaps.reverse l Γ := by
  unfold PairBlockLocalEstimates at h ⊢
  simpa only [List.length_reverse] using pairLocalRegularity_reverse gaps Γ l h.1 h.2

set_option maxHeartbeats 2000000 in
/-- Lemma 11 with explicit stage inequalities, for the actual two complete
unit-gap words. The common density and profiles are the recorded fields of
the pair-signature class. -/
theorem pairTwoEnded_block_of_stage (first second : List ℕ) {l ν : ℕ} (Γ : Set ℝ)
    (hsize : second.length = first.length) (hν : 0 < ν) (hl : 110 ≤ l) (hBl : l ≤ first.length)
    (hloc₁ : PairBlockLocalEstimates first l Γ) (hloc₂ : PairBlockLocalEstimates second l Γ)
    {k β τ : ℝ} (hk : k ∈ Set.Ioc (0 : ℝ) 2) (hβ : 0 < β) (hτ : τ ∈ Set.Ioo (0 : ℝ) (1/8))
    (hΓ₀ : 1 ∈ Γ) (hΓk : 1+k ∈ Γ) (hΓkβ : 1+(k+β) ∈ Γ)
    (hwidth : pairSelectedWidth (fun j => (second.getD j 0 : ℝ)) second.length =
      pairSelectedWidth (fun j => (first.getD j 0 : ℝ)) first.length)
    (hv : 0 < pairSelectedWidth (fun j => (first.getD j 0 : ℝ)) first.length)
    (hρ : pairBlockDensity (fun j => (first.getD j 0 : ℝ)) first.length ≤ 2)
    (hx : pairBlockDensity (fun j => (first.getD j 0 : ℝ)) first.length-1 > -(181/1000 : ℝ))
    (hρ₂ : pairBlockDensity (fun j => (second.getD j 0 : ℝ)) second.length =
      pairBlockDensity (fun j => (first.getD j 0 : ℝ)) first.length)
    (hprofile : ∀ a ∈ ({k,k+β} : Set ℝ),
      pairNormalizedExcess (fun j => (second.getD j 0 : ℝ)) second.length
        (pairSelectedWidth (fun j => (second.getD j 0 : ℝ)) second.length) a =
      pairNormalizedExcess (fun j => (first.getD j 0 : ℝ)) first.length
        (pairSelectedWidth (fun j => (first.getD j 0 : ℝ)) first.length) a)
    (hE : pairMarkPhaseError first.length l k β ≤ 4*τ*(first.length : ℝ))
    (hΛ : pairMarkError first.length l ν k β ≤ 3*τ*(first.length : ℝ)/4)
    (hD : (1/4 : ℝ)+1361/(τ*(l : ℝ)) ≤ 1) :
    let B := first.length
    let g := fun j => (first.getD j 0 : ℝ)
    let H := pairNormalizedExcess g B (pairSelectedWidth g B)
    let V := (H k-H (k+β))/β
    let S := H k+k*V
    let u := (1-2*τ)/(2+S)
    let D := (1/4 : ℝ)+1361/(τ*(l : ℝ))
    let Λ := pairMarkError B l ν k β
    let Ω := 2*u*(1+3/4*(S-β)-V/4)
    Ω*(B : ℝ)-2*(Λ+4*(D-1/4)*(B : ℝ)+(4+β))-
      12*(B : ℝ)*(32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2)) ≤
        (pairLcsLength (unitGapWord false first) (unitGapWord false second) : ℝ) := by
  classical
  let B := first.length
  let g (gaps : List ℕ) := fun j => (gaps.getD j 0 : ℝ)
  let v := pairSelectedWidth (g first) B
  let H := pairNormalizedExcess (g first) B v
  let V := (H k-H (k+β))/β
  let S := H k+k*V
  let u := (1-2*τ)/(2+S)
  let D := (1/4 : ℝ)+1361/(τ*(l : ℝ))
  let Λ := pairMarkError B l ν k β
  let A := ⌊u*(B : ℝ)⌋₊
  let T := ⌊τ*(B : ℝ)⌋₊
  have hl' : 0 < l := by omega
  have hB : 0 < B := hl'.trans_le hBl
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr hB
  have hτ' := hτ.1
  have hΓk' : 1+k ∈ Γ := hΓk
  obtain ⟨hV,hSmin,hSmax,hu,humax,humul⟩ := pairTwoEnded_parameter_bounds (g first)
    (fun _ => Nat.cast_nonneg _) hB hl Γ hv hρ hx hloc₁.1 hloc₁.2 hk hβ hτ hΓk' hΓkβ hE
  have hS' : 0 ≤ 2+S := by linarith only [hSmin,hτ.2]
  have hS : -4 ≤ S ∧ S ≤ 4 := ⟨by linarith only [hSmin,hτ.2],hSmax⟩
  have hA : (A : ℝ) ≤ u*(B : ℝ) := Nat.floor_le (mul_nonneg hu.le hB'.le)
  have hA' : u*(B : ℝ) ≤ (A : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hAhalf : (A : ℝ) ≤ (B : ℝ)/2 := by
    have hm := mul_le_mul_of_nonneg_right humax hB'.le
    linarith only [hA,hm]
  have hAB : A ≤ B := by exact_mod_cast (show (A : ℝ) ≤ B by linarith only [hAhalf,hB'])
  have hT : (T : ℝ) ≤ τ*(B : ℝ) := Nat.floor_le (mul_nonneg hτ'.le hB'.le)
  have hskip : τ*(B : ℝ) ≤ (T : ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hvrev (gaps : List ℕ) : pairSelectedWidth (g gaps.reverse) gaps.reverse.length =
      pairSelectedWidth (g gaps) gaps.length := by simpa only [List.length_reverse] using (pairProfile_reverse gaps v k).1
  have hlocR (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) : PairBlockLocalEstimates gaps l Γ := by
    simp at hg
    rcases hg with rfl | rfl
    · exact hloc₁
    · exact pairLocalEstimates_reverse second l Γ hloc₂
  have hlen (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) : gaps.length = B := by
    simp at hg
    rcases hg with rfl | rfl
    · rfl
    · simpa using hsize
  have hsame (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) :
      pairBlockDensity (g gaps) gaps.length = pairBlockDensity (g first) B ∧
      pairSelectedWidth (g gaps) gaps.length = v ∧
      ∀ a ∈ ({k,k+β} : Set ℝ), pairNormalizedExcess (g gaps) gaps.length v a = H a := by
    simp at hg
    rcases hg with rfl | rfl
    · exact ⟨rfl,rfl,fun _ _ => rfl⟩
    · refine ⟨(pairDensity_reverse second).trans hρ₂,(hvrev second).trans hwidth,?_⟩
      intro a ha
      rw [List.length_reverse]
      exact (pairProfile_reverse second v a).2.trans (by simpa only [hwidth] using hprofile a ha)
  have hz (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) (a N : ℕ) (h : a+N ≤ B) :
      windowZeroCount (g gaps) a N ≤ 2*(N : ℝ)+7*(B : ℝ)/l := by
    have hh := (abs_le.mp ((hlocR gaps hg).1 a N ((hlen gaps hg).symm ▸ h))).2
    have hh' := mul_le_mul_of_nonneg_right ((hsame gaps hg).1.trans_le hρ) (Nat.cast_nonneg N)
    rw [hlen gaps hg] at hh hh'
    dsimp only [g] at hh' ⊢
    linarith only [hh,hh']
  have hZ (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) : ((gaps.take A).sum : ℝ) ≤ 3*(B : ℝ) := by
    have hh := hz gaps hg 0 A (by simpa using hAB)
    rw [windowZeroCount_list,List.drop_zero] at hh
    have hhelp : 7*(B : ℝ)/l ≤ (B : ℝ) := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hl')).mpr
      have h7 : (7 : ℝ) ≤ l := by exact_mod_cast (show 7≤l by omega)
      simpa only [mul_comm (7 : ℝ)] using mul_le_mul_of_nonneg_left h7 hB'.le
    linarith only [hh,hhelp,hAhalf,hB']
  have hstats (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) :=
    pairPrefixMarkActualStats gaps (A:=A) hν hl (by simpa only [hlen gaps hg] using hBl)
      (by simpa only [hlen gaps hg] using hAB) (by simpa only [hlen gaps hg] using hAhalf) Γ hk.1.le hβ hτ'
      hΓk hΓkβ v (hsame gaps hg).2.1.symm hv
      ((hsame gaps hg).1.trans_le hρ) (by rwa [(hsame gaps hg).1]) (hlocR gaps hg).1 (hlocR gaps hg).2
  have hstats' (gaps : List ℕ) (hg : gaps ∈ [first,second.reverse]) :
      let p := pairPrefixMarkWeight gaps A ν v k β
      let e := pairPrefixMarkedExcess gaps A ν v
      let w := pairPrefixMarkedWidth gaps A ν v
      let μ := ∑ ω, p ω*e ω
      (∑ ω, p ω*w ω) ≤ (A : ℝ)*V+Λ ∧ (A : ℝ)*(S-β)-Λ ≤ μ ∧ μ ≤ (A : ℝ)*S+Λ ∧
        (∑ ω, if μ+τ*(B : ℝ)/4 < e ω then p ω else 0) ≤
          32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2) := by
    have hh := hstats gaps hg
    have h₁ := (hsame gaps hg).2.2 k (by simp)
    have h₂ := (hsame gaps hg).2.2 (k+β) (by simp)
    dsimp only at hh ⊢
    have h₁' : pairNormalizedExcess (g gaps) B v k = H k := by
      simpa only [hlen gaps hg] using h₁
    have h₂' : pairNormalizedExcess (g gaps) B v (k+β) = H (k+β) := by
      simpa only [hlen gaps hg] using h₂
    dsimp only [g] at h₁' h₂'
    simpa only [hlen gaps hg,h₁',h₂',V,S,Λ] using hh
  have hD₀ : 1/4 ≤ D := by dsimp only [D]; exact le_add_of_nonneg_right (by positivity)
  have hscale : (v : ℝ) < 110*(B : ℝ)/l :=
    (pairPhaseAveragedExcess (g first) (fun _ => Nat.cast_nonneg _) hB (by omega) Γ
      hv hρ hloc₁.1 hloc₁.2).2.2.2.2.2 hx hl
  have hFollower (follower : List ℕ) (hf : follower=second ∨ follower=first.reverse) :
      follower.length=B ∧ pairSelectedWidth (g follower) follower.length=v ∧ PairBlockLocalEstimates follower l Γ := by
    rcases hf with rfl | rfl
    · exact ⟨hsize,hwidth,hloc₂⟩
    · exact ⟨List.length_reverse,hvrev first,pairLocalEstimates_reverse first l Γ hloc₁⟩
  apply pairTwoEnded_actual_averaging first second rfl hsize hAB hB (by omega) hν hv hA hA' hT hτ' hβ.le
    hV hS hS' humul hΛ ⟨hD₀,hD⟩ hZ hstats'
  intro leader follower hor ω hω hgood
  have hLeader : leader ∈ [first,second.reverse] := by rcases hor with h | h <;> simp [h.1]
  have hFollows : follower=second ∨ follower=first.reverse := hor.imp And.right And.right
  obtain ⟨hfLen,hfw,hfLoc⟩ := hFollower follower hFollows
  apply exists_pairTwoEnded_good_plan leader follower (hlen leader hLeader) hfLen hAB hν hv hl' hB
    hk.1.le hβ hτ' hA hT hskip hS' humul hΛ hscale (hz leader hLeader) _ _ ω hω hgood
  · intro h hh hB'
    have hcut := (pairSelectedWidth_spec (g follower) follower.length).2.2 h
    rw [hfLen] at hcut
    have hv' : pairSelectedWidth (g follower) B = v := by simpa only [hfLen] using hfw
    exact (hcut (by rwa [hv']) hB').le
  · intro a N ha h hp hb
    have h := hfLoc.2 a N (hfLen ▸ ha) 1 hΓ₀ h hp (hfLen ▸ hb)
    simpa only [hfLen,mul_one,show (5 : ℝ)+8=13 by norm_num] using h

/-- Lemma 11. For fixed slope, marking, skip and piece parameters, every
word pair in a common regular signature class has the printed two-ended
LCS lower bound at all sufficiently large stages. -/
theorem pairTwoEnded_block (ν : ℕ) {k β τ : ℝ}
    (hν : 0 < ν) (hk : k ∈ Set.Ioc (0 : ℝ) 2) (hβ : 0 < β) (hτ : τ ∈ Set.Ioo (0 : ℝ) (1/8)) :
    ∃ C : ℝ, ∀ (l : ℕ), C ≤ (l : ℝ) → ∀ (first second : List ℕ) (Γ : Set ℝ),
      l ≤ first.length → second.length = first.length →
      PairBlockLocalEstimates first l Γ → PairBlockLocalEstimates second l Γ →
      1 ∈ Γ → 1+k ∈ Γ → 1+(k+β) ∈ Γ →
      let B := first.length
      let g := fun j => (first.getD j 0 : ℝ)
      let h := fun j => (second.getD j 0 : ℝ)
      let v := pairSelectedWidth g B
      let H := pairNormalizedExcess g B v
      let V := (H k-H (k+β))/β
      let S := H k+k*V
      let u := (1-2*τ)/(2+S)
      let Ω := 2*u*(1+3/4*(S-β)-V/4)
      0 < v → pairSelectedWidth h second.length = v →
      pairBlockDensity g B ≤ 2 → -(181/1000 : ℝ) < pairBlockDensity g B-1 →
      pairBlockDensity h second.length = pairBlockDensity g B →
      (∀ a ∈ ({k,k+β} : Set ℝ), pairNormalizedExcess h second.length
        (pairSelectedWidth h second.length) a = H a) →
      (Ω-384/((ν : ℝ)*τ^2)-C/(l : ℝ))*(B : ℝ) ≤
        (pairLcsLength (unitGapWord false first) (unitGapWord false second) : ℝ) := by
  let E := 34+5*(k+β)+110*(8+4*(k+β))
  let L := (ν : ℝ)*(1+2*(1+k)/β)*E
  let K := 2*L+8*1361/τ+2*(4+β)
  let C := max 110 (max (E/(4*τ)) (max (L/(3*τ/4)) (max (1361/(3*τ/4)) (K+31104*(ν : ℝ)/τ^2))))
  have hτ' : 0 < τ := hτ.1
  refine ⟨C,?_⟩
  intro l hl first second Γ hBl hlen hf hs hΓ₀ hΓk hΓkβ B g h v H V S u Ω hv hwidth hρ hx hρ₂ hprof
  have h110 : (110 : ℝ) ≤ l := (le_max_left _ _).trans hl
  have h110' : 110 ≤ l := by exact_mod_cast h110
  have hl' : 0 < (l : ℝ) := by linarith only [h110]
  have hl₁ : 1 ≤ (l : ℝ) := by linarith only [h110]
  have hB : 0 ≤ (B : ℝ) := Nat.cast_nonneg _
  have hB' : (l : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBl
  have ht₄ : 0 < 4*τ := by positivity
  have ht₃ : 0 < 3*τ/4 := by positivity
  have hEr : E/(4*τ) ≤ (l : ℝ) := le_trans (le_max_left _ _) ((le_max_right _ _).trans hl)
  have hEr' : E ≤ 4*τ*(l : ℝ) := by
    have h := (div_le_iff₀ ht₄).mp hEr
    rwa [mul_comm] at h
  have hE : pairMarkPhaseError B l k β ≤ 4*τ*(B : ℝ) := by
    change E*(B : ℝ)/l ≤ _
    apply (div_le_iff₀ hl').mpr
    calc
      _ ≤ (4*τ*(l : ℝ))*(B : ℝ) := mul_le_mul_of_nonneg_right hEr' hB
      _ = _ := by ring
  have hLr : L/(3*τ/4) ≤ (l : ℝ) := le_trans (le_max_left _ _)
    ((le_max_right _ _).trans ((le_max_right _ _).trans hl))
  have hLr' : L ≤ 3*τ/4*(l : ℝ) := by
    have h := (div_le_iff₀ ht₃).mp hLr
    rwa [mul_comm] at h
  have hLeq : pairMarkError B l ν k β = L*(B : ℝ)/l := by
    unfold pairMarkError pairMarkPhaseError L E
    ring
  have hΛ : pairMarkError B l ν k β ≤ 3*τ*(B : ℝ)/4 := by
    rw [hLeq]
    apply (div_le_iff₀ hl').mpr
    calc
      _ ≤ (3*τ/4*(l : ℝ))*(B : ℝ) := mul_le_mul_of_nonneg_right hLr' hB
      _ = _ := by ring
  have hDr : 1361/(3*τ/4) ≤ (l : ℝ) := le_trans (le_max_left _ _)
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hl)))
  have hD : (1/4 : ℝ)+1361/(τ*(l : ℝ)) ≤ 1 := by
    have hd : 1361 ≤ 3/4*(τ*(l : ℝ)) := by
      nlinarith only [(div_le_iff₀ ht₃).mp hDr]
    have h := (div_le_iff₀ (mul_pos hτ' hl')).mpr hd
    linarith only [h]
  have hfinite := pairTwoEnded_block_of_stage first second Γ hlen hν h110' hBl hf hs hk hβ hτ
    hΓ₀ hΓk hΓkβ hwidth hv hρ hx hρ₂ hprof hE hΛ hD
  change Ω*(B : ℝ)-2*(pairMarkError B l ν k β+4*((1/4 : ℝ)+1361/(τ*(l : ℝ))-1/4)*(B : ℝ)+(4+β))-
      12*(B : ℝ)*(32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2)) ≤ _ at hfinite
  rw [hLeq] at hfinite
  have hconst : 2*(4+β) ≤ 2*(4+β)*(B : ℝ)/l := by
    apply (le_div_iff₀ hl').mpr
    exact mul_le_mul_of_nonneg_left hB' (by positivity)
  have hgain : 2*(L*(B : ℝ)/l+4*((1/4 : ℝ)+1361/(τ*(l : ℝ))-1/4)*(B : ℝ)+(4+β)) ≤ K*(B : ℝ)/l := by
    calc
      _ ≤ 2*(L*(B : ℝ)/l+4*((1/4 : ℝ)+1361/(τ*(l : ℝ))-1/4)*(B : ℝ)) + 2*(4+β)*(B : ℝ)/l := by
        linarith only [hconst]
      _ = _ := by dsimp only [K]; ring
  have hbound := pairTwoEnded_tail_constants hB hl₁ hτ' (Nat.cast_nonneg ν)
    (C:=K) (Ω:=Ω) (by linarith only [hgain,hfinite])
  have hC : K+31104*(ν : ℝ)/τ^2 ≤ C :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine le_trans ?_ hbound
  have hCr := div_le_div_of_nonneg_right hC hl'.le
  exact mul_le_mul_of_nonneg_right (by linarith only [hCr]) hB

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
