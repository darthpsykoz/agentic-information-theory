import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairTwoEndedFull
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairBlockGain
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairBlockZeroWidth

/-! The actual block-word estimate from the two matching mechanisms. -/

open scoped BigOperators List

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem pairBlock_mean_of_pointwise {X : Type*} (C : Finset X) (hC : C.Nonempty)
    (f : X → X → ℝ) (z : ℝ) (h : ∀ a ∈ C, ∀ b ∈ C, z ≤ f a b) : z ≤ pairMean C f := by
  unfold pairMean
  apply (le_div_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr hC.card_pos))).mpr
  have hh := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => h a ha b hb
  simpa only [Finset.sum_const,nsmul_eq_mul,pow_two,mul_assoc,mul_comm,mul_left_comm] using hh

/-- Every pair can match the ones of all its complete units. -/
theorem pairBlock_mean_one {X : Type*} (C : Finset X) (hC : C.Nonempty) (gaps : X → List ℕ)
    (B : ℕ) (hlen : ∀ w ∈ C, (gaps w).length = B) :
    (B : ℝ) ≤ pairMean C (fun a b =>
      pairLcsLength (unitGapWord false (gaps a)) (unitGapWord false (gaps b))) := by
  apply pairBlock_mean_of_pointwise C hC
  intro a ha b hb
  have ha' : List.replicate B true <+ unitGapWord false (gaps a) := by simp [List.replicate_sublist_iff,hlen a ha]
  have hb' : List.replicate B true <+ unitGapWord false (gaps b) := by simp [List.replicate_sublist_iff,hlen b hb]
  exact_mod_cast (by simpa using le_pairLcsLength ha' hb' : B ≤ _)

set_option maxHeartbeats 1800000 in
/-- The block lemma with the explicit stage error conditions used in its proof.
The width, density and required profile coordinates are the common signature
fields on actual complete gap words. -/
theorem pairBlock_mean_of_stage (C : Finset (List Bool)) (hC : C.Nonempty) (gaps : List Bool → List ℕ)
    {B l v ν : ℕ} {θ ρ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1/100))
    (hν : 0 < ν) (hl : 110 ≤ l) (hBl : l ≤ B) (hρ : ρ ≤ 2) (Γ : Set ℝ) (hΓ₀ : 1 ∈ Γ)
    (hlen : ∀ w ∈ C, (gaps w).length = B)
    (hcommon : ∀ w ∈ C, pairSelectedWidth (fun j => ((gaps w).getD j 0 : ℝ)) B = v ∧
      pairBlockDensity (fun j => ((gaps w).getD j 0 : ℝ)) B = ρ)
    (hreg : ∀ w ∈ C, PairBlockLocalEstimates (gaps w) l Γ)
    (H : ℝ → ℝ)
    (hH : ∀ w ∈ C, ∀ t ≥ 0, 1+t ∈ Γ →
      pairNormalizedExcess (fun j => ((gaps w).getD j 0 : ℝ)) B v t = H t)
    (hgrid : ∀ i ≤ ⌈(0.06 : ℝ)/(θ/4)⌉₊,
      let k := 1+(i : ℝ)*(θ/4)
      let β := θ/4
      let τ := θ/40
      let D := (1/4 : ℝ)+1361/(τ*(l : ℝ))
      let Λ := pairMarkError B l ν k β
      1+k ∈ Γ ∧ 1+(k+β) ∈ Γ ∧
      pairMarkPhaseError B l k β ≤ 4*τ*(B : ℝ) ∧ Λ ≤ 3*τ*(B : ℝ)/4 ∧ D ≤ 1 ∧
      (pairPhaseError B l v 0+pairPhaseError B l v k)/(B : ℝ) ≤ θ/4 ∧
      2*(Λ+4*(D-1/4)*(B : ℝ)+(4+β))+
        12*(B : ℝ)*(32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2)) ≤ θ/2*(B : ℝ)) :
    (1+pairGain+pairAlpha*(ρ-1)-θ)*(B : ℝ) ≤ pairMean C (fun a b =>
      pairLcsLength (unitGapWord false (gaps a)) (unitGapWord false (gaps b))) := by
  classical
  let x := ρ-1
  let y := pairGain+pairAlpha*x
  let B' := (B : ℝ)
  let L (a b : List Bool) := (pairLcsLength (unitGapWord false (gaps a)) (unitGapWord false (gaps b)) : ℝ)
  have hB : 0 < B := by omega
  have hB' : 0 < B' := Nat.cast_pos.mpr hB
  have hθ' : 0 < θ := hθ.1
  have hsum (w : List Bool) (hw : w ∈ C) : ((gaps w).sum : ℝ) = ρ*B' := by
    have hh := (hcommon w hw).2
    unfold pairBlockDensity at hh
    rw [windowZeroCount_list,List.drop_zero,← hlen w hw,List.take_length] at hh
    exact (div_eq_iff hB'.ne').mp (by simpa only [hlen w hw] using hh)
  rw [add_assoc]
  change (1+y-θ)*B' ≤ pairMean C L
  by_cases hsmall : y ≤ θ
  · exact (by nlinarith only [mul_nonneg (sub_nonneg.mpr hsmall) hB'.le] : (1+y-θ)*B' ≤ B').trans
      (pairBlock_mean_one C hC gaps B hlen)
  by_cases hxsmall : y-θ ≤ x
  · apply pairBlock_mean_of_pointwise C hC L
    intro a ha b hb
    have hsum' : (gaps a).sum = (gaps b).sum := by exact_mod_cast ((hsum a ha).trans (hsum b hb).symm)
    have ha' : List.replicate (gaps a).sum false <+ unitGapWord false (gaps a) := by simp [List.replicate_sublist_iff]
    have hb' : List.replicate (gaps a).sum false <+ unitGapWord false (gaps b) := by simp [List.replicate_sublist_iff,hsum']
    have hL : ((gaps a).sum : ℝ) ≤ L a b := by
      dsimp only [L]
      exact_mod_cast (show (gaps a).sum ≤ _ from by simpa only [List.length_replicate] using le_pairLcsLength ha' hb')
    rw [hsum a ha] at hL
    exact (by dsimp [x] at hxsmall; nlinarith only [mul_nonneg (sub_nonneg.mpr hxsmall) hB'.le] :
      (1+y-θ)*B' ≤ ρ*B').trans hL
  have hy : θ < y := lt_of_not_ge hsmall
  have hx : x < y-θ := lt_of_not_ge hxsmall
  have ha : 0 < pairAlpha := by linarith only [pairScalarBounds.1]
  have ha₁ : pairAlpha < 1 := by linarith only [pairScalarBounds.2.1]
  have hymax : y < pairYmax := by
    apply (lt_div_iff₀ (sub_pos.mpr ha₁)).mpr
    have hh := mul_lt_mul_of_pos_left (show x < y by linarith only [hx,hθ']) ha
    linarith only [hh,show y = pairGain+pairAlpha*x from rfl]
  have hxlow : -(181/1000 : ℝ) < x := by
    have hh := (div_lt_iff₀ ha).mp pairScalarBounds.2.2.2.2.1
    by_contra! hlower
    have ht := mul_le_mul_of_nonneg_left hlower ha.le
    nlinarith only [hh,hy,hθ',ht,show y = pairGain+pairAlpha*x from rfl]
  by_cases hvzero : v = 0
  · have hh := pairBlock_zeroWidth_mean C hC gaps hB hlen
      (fun w hw => (hcommon w hw).1.trans hvzero)
    have hsmall : 1+y-θ ≤ 1+9/16 := by linarith only [hymax,pairScalarBounds.2.2.2.2.2,hθ']
    exact (mul_le_mul_of_nonneg_right hsmall hB'.le).trans hh
  have hv : 0 < v := Nat.pos_of_ne_zero hvzero
  let y₂ := y-θ/2
  have hy₂ : y₂ ∈ Set.Ioo (0 : ℝ) pairYmax := by dsimp only [y₂]; exact ⟨by linarith only [hy,hθ'],by linarith only [hymax,hθ']⟩
  obtain ⟨i,hi,hk₀,hk₁,hnear⟩ := pairBlock_grid hθ' hy₂
  let k := 1+(i : ℝ)*(θ/4)
  let β := θ/4
  let τ := θ/40
  let D := (1/4 : ℝ)+1361/(τ*(l : ℝ))
  let Λ := pairMarkError B l ν k β
  change 1 ≤ k at hk₀
  change k ≤ 1.06 at hk₁
  have hk : k ∈ Set.Ioc (0 : ℝ) 2 := ⟨by linarith only [hk₀],by linarith only [hk₁]⟩
  have hβ : 0 < β := div_pos hθ' (by norm_num)
  have hτ : τ ∈ Set.Ioo (0 : ℝ) (1/8) := ⟨div_pos hθ' (by norm_num),by dsimp [τ]; linarith only [hθ.2]⟩
  obtain ⟨hΓk,hΓkβ,hE,hΛ,hD,hErr,hfinal⟩ := hgrid i hi
  let U := max (H 0-H k-θ/4) 0
  by_cases hd : k*(y-θ) ≤ U^2
  · have hD' := pairDirect_mean C hC gaps (l:=l) hB hv (by omega) Γ hk.1 hΓ₀ hΓk (H 0) (H k) hlen
      (fun w hw => ⟨(hcommon w hw).1,hH w hw 0 le_rfl (by simpa using hΓ₀),hH w hw k hk.1.le hΓk⟩)
      (fun w hw => by
        have hh := hreg w hw
        unfold PairBlockLocalEstimates at hh
        exact ⟨(hcommon w hw).2.trans_le hρ,
          by simpa only [hlen w hw] using hh.1,by simpa only [hlen w hw] using hh.2⟩)
    have hU : U ≤ max (H 0-H k-(pairPhaseError B l v 0+pairPhaseError B l v k)/B') 0 :=
      max_le_max (by linarith only [hErr]) le_rfl
    have hD'' := hd.trans (pow_le_pow_left₀ (le_max_right _ _) hU 2)
    have hm := mul_le_mul_of_nonneg_left hD'' (show 0 ≤ B'/k from div_nonneg hB'.le hk.1.le)
    have he : B'/k*(k*(y-θ)) = B'*(y-θ) := by field_simp [hk.1.ne']
    rw [he] at hm
    change B'+B'/k*max (H 0-H k-(pairPhaseError B l v 0+pairPhaseError B l v k)/B') 0^2 ≤ _ at hD'
    exact le_trans (by nlinarith only [hm]) hD'
  have hCn := hC
  obtain ⟨w,hw⟩ := hCn
  let g := fun j => ((gaps w).getD j 0 : ℝ)
  have hvw : pairSelectedWidth g B = v := (hcommon w hw).1
  have hphase := pairPhaseAveragedExcess g (fun _ => Nat.cast_nonneg _) (l:=l) hB (by omega) Γ
    (hvw.symm ▸ hv) ((hcommon w hw).2.trans_le hρ)
    (by have hh := (hreg w hw).1; simpa only [hlen w hw] using hh)
    (by have hh := (hreg w hw).2; simpa only [hlen w hw] using hh)
  have hH₀ : x+1/4 ≤ H 0 := by
    have hh := hphase.2.2.2.1
    rw [hvw,(hcommon w hw).2,hH w hw 0 le_rfl (by simpa using hΓ₀)] at hh
    exact hh
  have hH₀' : H 0 ≤ 2 := by
    have hh := hphase.2.2.2.2.1
    rw [hvw,(hcommon w hw).2,hH w hw 0 le_rfl (by simpa using hΓ₀)] at hh
    exact hh.trans hρ
  have hHk : H k ≤ 2 := by
    have hh := hphase.2.1 (show (0 : ℝ) ∈ Set.Ici 0 by simp) hk.1.le hk.1.le
    rw [hvw,hH w hw k hk.1.le hΓk,hH w hw 0 le_rfl (by simpa using hΓ₀)] at hh
    exact hh.trans hH₀'
  have hkβ : 0 ≤ k+β := add_nonneg hk.1.le hβ.le
  have hek : k ≤ k+β := le_add_of_nonneg_right hβ.le
  let V := (H k-H (k+β))/β
  let S := H k+k*V
  let u := (1-2*τ)/(2+S)
  let Ω := 2*u*(1+3/4*(S-β)-V/4)
  have hV : V ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · have hh := hphase.2.1 hk.1.le hkβ hek
      rw [hvw,hH w hw k hk.1.le hΓk,hH w hw (k+β) hkβ hΓkβ] at hh
      exact div_nonneg (sub_nonneg.mpr hh) hβ.le
    · have hh := hphase.2.2.1.dist_le_mul k hk.1.le (k+β) hkβ
      rw [hvw,hH w hw k hk.1.le hΓk,hH w hw (k+β) hkβ hΓkβ,Real.dist_eq,Real.dist_eq] at hh
      have habs : |k-(k+β)| = β := by rw [show k-(k+β) = -β by ring,abs_neg,abs_of_pos hβ]
      rw [habs,NNReal.coe_one,one_mul] at hh
      exact (div_le_one hβ).mpr ((le_abs_self (H k-H (k+β))).trans hh)
  have hprof₀ := pairBlock_profile_lower hθ' hy hy₂.2 hk₀ hH₀ hnear (lt_of_not_ge hd)
  have hΩ : 1+y₂ ≤ Ω := pairBlock_twoEnded_gain hθ hy₂ (by linarith only [hk₁]) hnear hV hHk hprof₀
  apply pairBlock_mean_of_pointwise C hC L
  intro a ha b hb
  let ga := fun j => ((gaps a).getD j 0 : ℝ)
  let gb := fun j => ((gaps b).getD j 0 : ℝ)
  have hwidtha : pairSelectedWidth ga (gaps a).length = v := by simpa only [hlen a ha] using (hcommon a ha).1
  have hwidthb : pairSelectedWidth gb (gaps b).length = v := by simpa only [hlen b hb] using (hcommon b hb).1
  have hρa : pairBlockDensity ga (gaps a).length = ρ := by simpa only [hlen a ha] using (hcommon a ha).2
  have hρb : pairBlockDensity gb (gaps b).length = ρ := by simpa only [hlen b hb] using (hcommon b hb).2
  have hprofiles (c : ℝ) (hc : c ∈ ({k,k+β} : Set ℝ)) :
      pairNormalizedExcess gb (gaps b).length (pairSelectedWidth gb (gaps b).length) c =
      pairNormalizedExcess ga (gaps a).length (pairSelectedWidth ga (gaps a).length) c := by
    rw [hwidtha,hwidthb,hlen a ha,hlen b hb]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl
    · exact (hH b hb _ hk.1.le hΓk).trans (hH a ha _ hk.1.le hΓk).symm
    · exact (hH b hb _ hkβ hΓkβ).trans (hH a ha _ hkβ hΓkβ).symm
  have hh := pairTwoEnded_block_of_stage (gaps a) (gaps b) Γ ((hlen b hb).trans (hlen a ha).symm) hν hl
    ((hlen a ha).symm ▸ hBl) (hreg a ha) (hreg b hb) hk hβ hτ hΓ₀ hΓk hΓkβ
    (hwidthb.trans hwidtha.symm) (hwidtha.symm ▸ hv) (hρa.trans_le hρ)
    (by rwa [hρa]) (hρb.trans hρa.symm) hprofiles
    (by simpa only [hlen a ha] using hE) (by simpa only [hlen a ha] using hΛ) hD
  dsimp only at hh
  have hkH : pairNormalizedExcess ga B v k = H k := hH a ha _ hk.1.le hΓk
  have hkβH : pairNormalizedExcess ga B v (k+β) = H (k+β) := hH a ha _ hkβ hΓkβ
  have hwidtha' : pairSelectedWidth ga B = v := (hcommon a ha).1
  rw [hlen a ha,hwidtha',hkH,hkβH] at hh
  change Ω*B'-2*(Λ+4*(D-1/4)*B'+(4+β))-
    12*B'*(32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2)) ≤ L a b at hh
  have hhΩ := mul_le_mul_of_nonneg_right hΩ hB'.le
  dsimp only [y₂] at hhΩ
  change 2*(Λ+4*(D-1/4)*B'+(4+β))+
    12*B'*(32/((ν : ℝ)*τ^2)+2592*(ν : ℝ)/(τ^2*(l : ℝ)^2)) ≤ θ/2*B' at hfinal
  nlinarith only [hh,hhΩ,hfinal]

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
