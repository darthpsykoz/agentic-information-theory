import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.PairMain
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.Prod

/-! Independent draws and the collision correction in the single-ended direct match. -/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold

private theorem multiDirect_singleCollision {W : Type*} [Fintype W] [DecidableEq W]
    {j : ℕ} (a b : Fin j) (hab : a≠b) :
    (Finset.univ.filter fun f : Fin j → W => f a=f b).card ≤ (Fintype.card W)^(j-1) := by
  classical
  let F := Finset.univ.filter fun f : Fin j → W => f a=f b
  let e (f : ↥F) (i : {i : Fin j // i≠a}) := f.val i.val
  have he : Function.Injective e := by
    intro f g hfg
    apply Subtype.ext
    funext i
    by_cases hi : i=a
    · subst i
      have hf := (Finset.mem_filter.mp f.property).2
      have hg := (Finset.mem_filter.mp g.property).2
      rw [hf,hg]
      exact congrFun hfg ⟨b,hab.symm⟩
    · exact congrFun hfg ⟨i,hi⟩
  have hc : Fintype.card {i : Fin j // i≠a} = j-1 := by
    rw [Fintype.card_subtype_compl (·=a), Fintype.card_subtype_eq, Fintype.card_fin]
  simpa only [Fintype.card_coe,Fintype.card_fun,hc] using Fintype.card_le_of_injective e he

/-- At most `choose j 2 * K^(j-1)` of the `K^j` ordered draws collide. -/
theorem multiDirect_collision_card {W : Type*} [Fintype W] (j : ℕ) :
    let bad := (Finset.univ : Finset (Fin j → W)).filter fun f => ¬Function.Injective f
    bad.card ≤ (j.choose 2)*(Fintype.card W)^(j-1) := by
  classical
  let P : Finset (Fin j × Fin j) := Finset.univ.filter fun p => p.1<p.2
  let B (p : Fin j × Fin j) := (Finset.univ : Finset (Fin j → W)).filter fun f => f p.1=f p.2
  have hsub : (Finset.univ.filter fun f : Fin j → W => ¬Function.Injective f) ⊆ P.biUnion B := by
    intro f hf
    have hn := (Finset.mem_filter.mp hf).2
    simp only [Function.Injective,not_forall,not_imp] at hn
    obtain ⟨a,b,he,hn⟩ := hn
    rcases lt_or_gt_of_ne hn with hab|hba
    · exact Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(b,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hba⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,he.symm⟩⟩
  have hc : P.card = j.choose 2 := by
    simpa only [P,Fintype.card_fin] using (Fintype.card_product_filter_lt (α:=Fin j))
  refine (Finset.card_le_card hsub).trans ?_
  rw [← hc]
  exact Finset.card_biUnion_le_card_mul P B _ fun p hp =>
    multiDirect_singleCollision p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)

/-- The uniform expectation of an independent product is the power of
the single-draw mean. -/
theorem multiDirect_product_mean {W : Type*} [Fintype W] (j : ℕ) (a : W → ℝ) :
    (∑ f : Fin j → W, ∏ i, a (f i)) / (Fintype.card W : ℝ)^j =
      ((∑ w, a w) / (Fintype.card W : ℝ))^j := by
  rw [div_pow, ← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Jensen with unused capacity assigned to a zero contribution. -/
theorem multiDirect_weighted_power {I : Type*} [Fintype I] (j : ℕ) (hj : 0<j) (c p : I → ℝ) (T : ℝ)
    (hT : 0<T) (hc : ∀ i, 0≤c i) (hp : ∀ i, 0≤p i) (hcap : ∑ i, c i ≤ T) :
    (∑ i, c i*p i)^j / T^(j-1) ≤ ∑ i, c i*(p i)^j := by
  classical
  let w : Option I → ℝ
    | none => 1-(∑ i, c i)/T
    | some i => c i/T
  let z : Option I → ℝ
    | none => 0
    | some i => p i
  have hw₀ (i : Option I) : 0≤w i := by
    cases i with
    | none => exact sub_nonneg.mpr ((div_le_one hT).mpr hcap)
    | some i => exact div_nonneg (hc i) hT.le
  have hw₁ : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]
    simp only [w,← Finset.sum_div]
    ring
  have hz (i : Option I) : 0≤z i := by cases i with | none => exact le_rfl | some i => exact hp i
  have hJ := Real.pow_arith_mean_le_arith_mean_pow Finset.univ w z
    (fun i _ => hw₀ i) hw₁ (fun i _ => hz i) j
  rw [Fintype.sum_option,Fintype.sum_option] at hJ
  simp only [w,z,mul_zero,zero_add,zero_pow hj.ne'] at hJ
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div] at hJ
  rw [div_pow] at hJ
  have hpow : T^j=T^(j-1)*T := by
    nth_rw 1 [show j=(j-1)+1 by omega]
    rw [pow_succ]
  rw [hpow,← div_div] at hJ
  exact (div_le_div_iff_of_pos_right hT).mp hJ

/-- The strict upper expectation under absence of a common subsequence
for distinct draws, with the exact collision correction. -/
theorem multiDirect_mean_lt_of_injective {W : Type*} [Fintype W] [Nonempty W] {j : ℕ}
    (hj : 0<j) (M r : ℝ) (hM : 0<M) (hr : 0<r) (G : (Fin j → W) → ℝ)
    (hG : ∀ f, G f≤M) (hgood : ∀ f, Function.Injective f → G f<r*M) :
    (∑ f, G f) / (Fintype.card W : ℝ)^j <
      r*M+(j.choose 2 : ℝ)/(Fintype.card W : ℝ)*M := by
  classical
  let K : ℝ := Fintype.card W
  have hK : 0<K := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : 0<K^j := pow_pos hK _
  let B := (Finset.univ : Finset (Fin j → W)).filter fun f => ¬Function.Injective f
  have hsum : (∑ f, G f) < ∑ f : Fin j → W, (r*M + if ¬Function.Injective f then M else 0) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro f hf
    by_cases hi : Function.Injective f
    · simpa only [not_false_eq_true,hi,not_true_eq_false,if_false,add_zero] using hgood f hi
    · simp only [hi,not_false_eq_true,if_true]
      exact (hG f).trans_lt (by linarith [mul_pos hr hM])
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    ← Finset.sum_filter] at hsum
  have hcard : (B.card : ℝ) ≤ (j.choose 2 : ℝ)*K^(j-1) := by
    have h := multiDirect_collision_card (W:=W) j
    change B.card ≤ (j.choose 2)*(Fintype.card W)^(j-1) at h
    dsimp only [K]
    exact_mod_cast h
  change (∑ f, G f) < ((Fintype.card W)^j : ℕ) • (r*M) + ∑ _ ∈ B, M at hsum
  rw [Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow] at hsum
  apply (div_lt_iff₀ hpos).mpr
  refine hsum.trans_le ?_
  rw [show K^j=K^(j-1)*K by nth_rw 1 [show j=(j-1)+1 by omega]; rw [pow_succ]]
  have hh := mul_le_mul_of_nonneg_right hcard hM.le
  change K^(j-1)*K*(r*M)+(B.card : ℝ)*M ≤ _
  calc
    _ ≤ K^(j-1)*K*(r*M)+((j.choose 2 : ℝ)*K^(j-1))*M := by linarith
    _ = _ := by
      change _ = (r*M+(j.choose 2 : ℝ)/K*M)*(K^(j-1)*K)
      field_simp

/-- Proposition 2's averaging and strict power bound for any common
partition into capped pieces. The pointwise witness uses a product of
normalized credits, which is at most the minimum credit in each piece. -/
theorem multiDirect_truncatedTotal_bound {W I : Type*} [Fintype W] [Nonempty W] [Fintype I]
    {j : ℕ} (hj : 0<j) {m k r M L : ℝ} (hmk : m*k ∈ Set.Ioc 0 1) (hr : 0<r) (hM : 0<M)
    (c : I → ℝ) (u : W → I → ℝ) (hc : ∀ i, 0≤c i) (hu : ∀ w i, u w i ∈ Set.Icc 0 1)
    (hcapacity : ∑ i, c i ≤ (m*k)*M)
    (hL : ∀ w, ∑ i, c i*u w i = L)
    (hbad : ∀ f : Fin j → W, Function.Injective f →
      (∑ i, c i*(∏ a, u (f a) i)) < r*M) :
    L/M < (m*k)^(1-1/(j : ℝ)) * (r+(j.choose 2 : ℝ)/(Fintype.card W : ℝ))^(1/(j : ℝ)) := by
  classical
  let K : ℝ := Fintype.card W
  let G (f : Fin j → W) := ∑ i, c i * ∏ a, u (f a) i
  let p (i : I) := (∑ w, u w i)/K
  have hK : 0<K := Nat.cast_pos.mpr Fintype.card_pos
  have hi (f : Fin j → W) (i : I) : (∏ a, u (f a) i) ≤ (1 : ℝ) := by
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ) (g:=fun _ : Fin j => (1 : ℝ))
      (fun a _ => (hu (f a) i).1) (fun a _ => (hu (f a) i).2)
  have hG (f : Fin j → W) : G f≤M := calc
    _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hi f i) (hc i)
    _ ≤ (m*k)*M := hcapacity
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hmk.2 hM.le
  have hupper := multiDirect_mean_lt_of_injective hj M r hM hr G hG hbad
  have hsum : (∑ f, G f) = ∑ i, c i*(∑ f : Fin j → W, ∏ a, u (f a) i) := by
    unfold G
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hmean : (∑ f, G f)/K^j = ∑ i, c i*(p i)^j := by
    rw [hsum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_div_assoc]
    exact congrArg (c i * ·) (multiDirect_product_mean j (fun w => u w i))
  have hmeanL : ∑ i, c i*p i = L := calc
    _ = (∑ i, ∑ w, c i*u w i)/K := by
      simp only [p, mul_div_assoc, Finset.sum_div, Finset.mul_sum]
    _ = L := by
      rw [Finset.sum_comm]
      simp only [hL,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hK.ne'
  have hp (i : I) : 0≤p i := div_nonneg (Finset.sum_nonneg fun w _ => (hu w i).1) hK.le
  have hL₀ : 0≤L := by
    rw [← hmeanL]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hp i)
  have hT : 0<(m*k)*M := mul_pos hmk.1 hM
  have hjensen := multiDirect_weighted_power j hj c p _ hT hc hp hcapacity
  rw [hmeanL,← hmean] at hjensen
  have hstrict := hjensen.trans_lt hupper
  let Q := r+(j.choose 2 : ℝ)/K
  have hQ : 0<Q := by
    dsimp [Q]
    positivity
  have hmul : L^j < Q*(m*k)^(j-1)*M^j := by
    have ht := (div_lt_iff₀ (pow_pos hT (j-1))).mp hstrict
    change L^j < (r*M+(j.choose 2 : ℝ)/K*M)*((m*k)*M)^(j-1) at ht
    convert ht using 1
    have hpow : M^j=M^(j-1)*M := by
      nth_rw 1 [show j=(j-1)+1 by omega]
      rw [pow_succ]
    rw [hpow,mul_pow]
    dsimp [Q]
    ring
  have hpow : (L/M)^j < Q*(m*k)^(j-1) := by
    rw [div_pow]
    exact (div_lt_iff₀ (pow_pos hM _)).mpr hmul
  have hroot : 0<1/(j : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hj)
  have hh := Real.rpow_lt_rpow (pow_nonneg (div_nonneg hL₀ hM.le) _) hpow hroot
  rw [← Real.rpow_natCast,← Real.rpow_mul (div_nonneg hL₀ hM.le),
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hj.ne'),Real.rpow_one] at hh
  rw [Real.mul_rpow hQ.le (pow_nonneg hmk.1.le _),← Real.rpow_natCast,
    ← Real.rpow_mul hmk.1.le, Nat.cast_sub (show 1≤j by omega), Nat.cast_one,
    sub_mul,one_mul,mul_one_div_cancel (Nat.cast_ne_zero.mpr hj.ne'),mul_comm] at hh
  exact hh

end InfoTheory.PaperProofs.AdversarialDeletionThreshold
