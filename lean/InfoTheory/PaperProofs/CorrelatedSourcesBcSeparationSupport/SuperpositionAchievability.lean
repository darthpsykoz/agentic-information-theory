import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.StabilityGamma
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.RegionBounds
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.EntropyBounds

/-! The degraded-message-set superposition lower bound with the actual
common/private decoders of the separation region. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open InfoTheory.Problems.CorrelatedSourcesOverBc
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

section Coding

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

/-- Maximal marginal errors in equation (1) of Körner–Marton (1977).
The second private index is the unique element of Fin 1. -/
def DegradedMessageMaximalErrors {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ : ℕ}
    (C : CommonPrivateCode W n m₀ m₁ 1) (ε : ℝ) : Prop :=
  ∀ m : Fin m₀ × Fin m₁ × Fin 1,
    (∑ y : Fin n → Y₁, if C.decode₁ y ≠ (m.1,m.2.1) then
      ((marginalFst W).power n).trans (C.encode m) y else 0) ≤ ε ∧
    (∑ y : Fin n → Y₂, if C.decode₂ y ≠ (m.1,m.2.2) then
      ((marginalSnd W).power n).trans (C.encode m) y else 0) ≤ ε

/-- CITED: the direct part of the theorem in Körner and Marton, *General
Broadcast Channels with Degraded Message Sets*, IEEE Transactions on Information
Theory 23(1), 60–64 (1977), DOI 10.1109/TIT.1977.1055655. The unnumbered theorem
on p. 60, with its information inequalities restated as (2) on p. 61, and
the maximal-error convention (1) on p. 60. This is the restriction to the
manuscript's fixed auxiliary alphabet within the paper's |X|+4 bound. On
finite nonempty message alphabets, the disjoint decoding sets from (1) may be
completed by assigning unclaimed outputs to any message. Rates are stated
using the original asymptotic log-size lower bounds with arbitrary slack. -/
def CitedKornerMarton1977Achievability (W : BroadcastChannel X Y₁ Y₂) : Prop :=
  ∀ (Q : ProbDist (Fin (Fintype.card X + 1) × X)) (r₀ r₁ : ℝ),
    0 ≤ r₀ → 0 ≤ r₁ →
    r₀ ≤ superpositionCommonInfo W Q →
    r₁ ≤ superpositionPrivateInfo W Q →
    r₀ + r₁ ≤ (marginalFst W).mutualInfo Q.snd →
    ∀ ε > 0, ∀ δ > 0, ∃ N : ℕ, ∀ n ≥ N,
      ∃ m₀ m₁ : ℕ, 0 < m₀ ∧ 0 < m₁ ∧
        (n : ℝ) * (r₀ - δ) ≤ log2 (m₀ : ℝ) ∧
        (n : ℝ) * (r₁ - δ) ≤ log2 (m₁ : ℝ) ∧
        ∃ C : CommonPrivateCode W n m₀ m₁ 1, DegradedMessageMaximalErrors C ε

private theorem degradedMessage_joint_error_le {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ : ℕ}
    (C : CommonPrivateCode W n m₀ m₁ 1) {ε : ℝ} (h : DegradedMessageMaximalErrors C ε)
    (m : Fin m₀ × Fin m₁ × Fin 1) : C.errorAt m ≤ 2 * ε := by
  let a := fun y : Fin n → Y₁ => C.decode₁ y ≠ (m.1,m.2.1)
  let b := fun y : Fin n → Y₂ => C.decode₂ y ≠ (m.1,m.2.2)
  let cost := (W.power n).trans (C.encode m)
  have hsum : C.errorAt m ≤
      (∑ y : Fin n → Y₁ × Y₂, if a (fun i => (y i).1) then cost y else 0) +
      (∑ y : Fin n → Y₁ × Y₂, if b (fun i => (y i).2) then cost y else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    dsimp only [CommonPrivateCode.errorAt,a,b,cost]
    have hn := (W.power n).nonneg (C.encode m) y
    by_cases ha : C.decode₁ (fun i => (y i).1) = (m.1,m.2.1) <;>
      by_cases hb : C.decode₂ (fun i => (y i).2) = (m.1,m.2.2) <;> simp [ha,hb,hn]
  have ha := sum_ite_fst_power W (C.encode m) a
  have hb := sum_ite_snd_power W (C.encode m) b
  rw [ha,hb] at hsum
  exact hsum.trans ((add_le_add (h m).1 (h m).2).trans_eq (by ring))

private theorem exists_split_common_private {r₀ r₁ C I : ℝ} (hr₁ : 0 ≤ r₁) (hI : 0 ≤ I)
    (hC : r₀ ≤ C) (hCI : r₀ + r₁ ≤ C + I) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ r₁ ∧ r₀ + t ≤ C ∧ r₁ - t ≤ I := by
  refine ⟨max 0 (r₁ - I), le_max_left _ _, max_le hr₁ (sub_le_self _ hI), ?_, ?_⟩
  · have h := max_le (sub_nonneg.mpr hC) (show r₁ - I ≤ C - r₀ by linarith)
    linarith
  · linarith [le_max_right 0 (r₁ - I)]

private theorem messageCount_le_pow (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (messageCount n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) := by
  simp only [messageCount, Nat.cast_max, Nat.cast_one, max_le_iff]
  exact ⟨Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hr),
    Nat.floor_le (by positivity)⟩

private theorem messageCount_pos (n : ℕ) (r : ℝ) : 0 < messageCount n r :=
  Nat.zero_lt_one.trans_le (le_max_left _ _)

private noncomputable def ceilingMessageCount (n : ℕ) (r : ℝ) : ℕ :=
  ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊

private theorem ceilingMessageCount_pos (n : ℕ) (r : ℝ) : 0 < ceilingMessageCount n r := by
  exact Nat.ceil_pos.mpr (by positivity)

private theorem ceilingMessageCount_le_twice_pow (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (ceilingMessageCount n r : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * r) := by
  have h₁ := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) (mul_nonneg (Nat.cast_nonneg n) hr)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ ((n : ℝ) * r) by positivity)
  dsimp only [ceilingMessageCount]
  linarith

private theorem split_private_count_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    messageCount n (a + b) ≤ ceilingMessageCount n a * ceilingMessageCount n b := by
  exact_mod_cast (calc
    (messageCount n (a + b) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (a + b)) := messageCount_le_pow n (add_nonneg ha hb)
    _ = (2 : ℝ) ^ ((n : ℝ) * a) * (2 : ℝ) ^ ((n : ℝ) * b) := by
      rw [mul_add, Real.rpow_add (by norm_num)]
    _ ≤ (ceilingMessageCount n a : ℝ) * (ceilingMessageCount n b : ℝ) :=
      mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (Nat.cast_nonneg _))

private theorem exists_count_margin {t r δ : ℝ} (h : δ < (1 - t) * r) :
    ∃ N : ℕ, ∀ n ≥ N,
      2 * (2 : ℝ) ^ ((n : ℝ) * (t * r)) ≤ (2 : ℝ) ^ ((n : ℝ) * (r - δ)) := by
  have hgap : 0 < (1 - t) * r - δ := sub_pos.mpr h
  obtain ⟨N,hN⟩ := exists_nat_ge (1 / ((1 - t) * r - δ))
  refine ⟨N,fun n hn => ?_⟩
  have hn' : (1 / ((1 - t) * r - δ)) ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  have hm := (div_le_iff₀ hgap).mp hn'
  calc
    _ = (2 : ℝ) ^ (1 + (n : ℝ) * (t * r)) := by rw [Real.rpow_add (by norm_num),Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hm])

private theorem nat_pow_le_of_log2_bound {e : ℝ} {m : ℕ} (hm : 0 < m)
    (h : e ≤ log2 (m : ℝ)) : (2 : ℝ) ^ e ≤ m := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  convert Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h using 1
  unfold log2
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2),
    div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne',
    Real.exp_log hm']

private noncomputable def rateCountMargin (t r : ℝ) : ℝ :=
  if r = 0 then 1 else (1-t)*r/2

private theorem rateCountMargin_pos {t r : ℝ} (ht : t < 1) (hr : 0 ≤ r) :
    0 < rateCountMargin t r := by
  unfold rateCountMargin
  split_ifs with h
  · norm_num
  · exact div_pos (mul_pos (sub_pos.mpr ht) (lt_of_le_of_ne hr (Ne.symm h))) (by norm_num)

private theorem exists_cloud_count_bound {t a b δ : ℝ}
    (ht : 0 ≤ t) (hlt : t < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hδ : δ ≤ rateCountMargin t (a+b)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (m : ℕ), 0 < m →
      (n : ℝ) * (a+b-δ) ≤ log2 (m : ℝ) →
      messageCount n (t*a) * ceilingMessageCount n (t*b) ≤ m := by
  by_cases hz : a + b = 0
  · have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    refine ⟨0,fun n _ m hm _ => ?_⟩
    simpa [ha',hb',ceilingMessageCount] using (Nat.succ_le_iff.mpr hm)
  · have hlt' : δ < (1-t)*(a+b) := by
      have hpos := mul_pos (sub_pos.mpr hlt) (lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hz))
      unfold rateCountMargin at hδ
      rw [ite_eq_right hz] at hδ
      linarith
    obtain ⟨N,hN⟩ := exists_count_margin hlt'
    refine ⟨N,fun n hn m hm hlog => ?_⟩
    exact_mod_cast (calc
      (messageCount n (t*a) : ℝ) * (ceilingMessageCount n (t*b) : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ)*(t*a)) * (2 * (2 : ℝ) ^ ((n : ℝ)*(t*b))) :=
        mul_le_mul (messageCount_le_pow n (mul_nonneg ht ha))
          (ceilingMessageCount_le_twice_pow n (mul_nonneg ht hb)) (Nat.cast_nonneg _)
          (by positivity)
      _ = 2 * (2 : ℝ) ^ ((n : ℝ)*(t*(a+b))) := by
        rw [show ((n : ℝ)*(t*(a+b))) = n*(t*a)+n*(t*b) by ring, Real.rpow_add (by norm_num)]
        ring
      _ ≤ _ := (hN n hn).trans (nat_pow_le_of_log2_bound hm hlog))

private theorem commonPrivateCode_averageError_le_of_forall
    {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ m₂ : ℕ}
    (C : CommonPrivateCode W n m₀ m₁ m₂) {ε : ℝ}
    (h : ∀ m, C.errorAt m ≤ ε) (hpos : 0 < m₀ * m₁ * m₂) : C.averageError ≤ ε := by
  unfold CommonPrivateCode.averageError
  rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
  calc
    _ ≤ ∑ _m : Fin m₀ × Fin m₁ × Fin m₂, ε := Finset.sum_le_sum fun m _ => h m
    _ = _ := by simp [Fintype.card_prod,nsmul_eq_mul,mul_comm,mul_left_comm]

private theorem split_common_cloud_code {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ a b M₀ M₁ : ℕ}
    (C : CommonPrivateCode W n M₀ M₁ 1)
    (h₀ : 0 < m₀) (h₁ : 0 < m₁) (hc : m₀*a ≤ M₀) (hp : m₁ ≤ a*b) (hs : b ≤ M₁)
    {ε : ℝ} (h : ∀ m, C.errorAt m ≤ ε) :
    ∃ D : CommonPrivateCode W n m₀ m₁ 1, D.averageError ≤ ε := by
  let : Nonempty (Fin m₀) := ⟨⟨0,h₀⟩⟩
  let : Nonempty (Fin m₁) := ⟨⟨0,h₁⟩⟩
  have hprod : 0 < a*b := h₁.trans_le hp
  have ha : 0 < a := Nat.pos_of_mul_pos_right hprod
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let cloud : Fin m₀ × Fin a ↪ Fin M₀ :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hc)
  let bin : Fin m₁ ↪ Fin a × Fin b :=
    (Fin.castLEEmb hp).trans finProdFinEquiv.symm.toEmbedding
  let sat : Fin b ↪ Fin M₁ := Fin.castLEEmb hs
  let msg (p : Fin m₀ × Fin m₁) := (cloud (p.1,(bin p.2).1),sat (bin p.2).2)
  have hmsg : Function.Injective msg := by
    intro p q he
    have hl := cloud.injective (congrArg Prod.fst he)
    have hr := sat.injective (congrArg Prod.snd he)
    have h₁ : p.1 = q.1 := congrArg (Prod.fst : Fin m₀ × Fin a → Fin m₀) hl
    have h₂ : (bin p.2).1 = (bin q.2).1 := congrArg Prod.snd hl
    have h₃ : p.2 = q.2 := bin.injective (Prod.ext h₂ hr)
    exact Prod.ext h₁ h₃
  let D : CommonPrivateCode W n m₀ m₁ 1 :=
    ⟨fun m => C.encode ((msg (m.1,m.2.1)).1, (msg (m.1,m.2.1)).2, 0),
     fun y => Function.invFun msg (C.decode₁ y),
     fun y => ((Function.invFun cloud (C.decode₂ y).1).1,0)⟩
  refine ⟨D,commonPrivateCode_averageError_le_of_forall D ?_ (by positivity)⟩
  rintro ⟨r,s,j⟩
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  let m := ((msg (r,s)).1,(msg (r,s)).2,(0 : Fin 1))
  refine le_trans ?_ (h m)
  unfold CommonPrivateCode.errorAt
  apply Finset.sum_le_sum
  intro y _
  let y₁ := fun i => (y i).1
  let y₂ := fun i => (y i).2
  change (if D.decode₁ y₁ = (r,s) ∧ D.decode₂ y₂ = (r,0) then 0 else
     (W.power n).trans (C.encode m) y) ≤
    (if C.decode₁ y₁ = (m.1,m.2.1) ∧ C.decode₂ y₂ = (m.1,m.2.2) then 0 else
     (W.power n).trans (C.encode m) y)
  by_cases hc' : C.decode₁ y₁ = (m.1,m.2.1) ∧ C.decode₂ y₂ = (m.1,m.2.2)
  · have hg₁ : D.decode₁ y₁ = (r,s) := by
      change Function.invFun msg (C.decode₁ y₁) = _
      rw [hc'.1]
      exact Function.leftInverse_invFun hmsg (r,s)
    have hg₂ : D.decode₂ y₂ = (r,0) := by
      change ((Function.invFun cloud (C.decode₂ y₂).1).1, 0) = _
      rw [hc'.2]
      have he := Function.leftInverse_invFun cloud.injective (r,(bin s).1)
      exact congrArg (fun z : Fin m₀ × Fin a => (z.1,(0 : Fin 1))) he
    simp [hc',hg₁,hg₂]
  · rw [ite_eq_right hc']
    split_ifs
    · exact (W.power n).nonneg _ _
    · exact le_rfl

/-- The rate-splitting step of Theorem 5(1), with the floor message counts of
the actual common/private capacity region. The only external input is the
maximal-error two-message achievability theorem of Körner–Marton. -/
theorem commonPrivateCapacity_superposition (W : BroadcastChannel X Y₁ Y₂)
    (cite : CitedKornerMarton1977Achievability W) (Q : ProbDist (Fin (Fintype.card X + 1) × X))
    {r₀ r₁ : ℝ} (h₀ : 0 ≤ r₀) (h₁ : 0 ≤ r₁)
    (hc : r₀ ≤ superpositionCommonInfo W Q)
    (ht : r₀ + r₁ ≤ superpositionCommonInfo W Q + superpositionPrivateInfo W Q)
    (hi : r₀ + r₁ ≤ (marginalFst W).mutualInfo Q.snd) :
    rates r₀ r₁ 0 ∈ commonPrivateCapacity W := by
  obtain ⟨s,hs,hs₁,hsC,hsI⟩ := exists_split_common_private h₁ (condMutualInfo_nonneg _) hc ht
  let p := r₁ - s
  have hp : 0 ≤ p := sub_nonneg.mpr hs₁
  have hpI : p ≤ superpositionPrivateInfo W Q := hsI
  have hsum : r₀ + s + p = r₀ + r₁ := by dsimp [p]; ring
  have hscaled {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t < 1) :
      IsCommonPrivateAchievable W (rates (t*r₀) (t*r₁) 0) := by
    refine ⟨?_,fun ε hε => ?_⟩
    · intro i
      fin_cases i
      · exact mul_nonneg ht₀ h₀
      · exact mul_nonneg ht₀ h₁
      · exact le_rfl
    let δ := min (rateCountMargin t (r₀+s)) (rateCountMargin t p)
    have hδ : 0 < δ := lt_min (rateCountMargin_pos ht₁ (add_nonneg h₀ hs)) (rateCountMargin_pos ht₁ hp)
    obtain ⟨N,hN⟩ := cite Q (r₀+s) p (add_nonneg h₀ hs) hp hsC hpI (hsum.trans_le hi)
      (ε/2) (by positivity) δ hδ
    obtain ⟨N₀,hN₀⟩ := exists_cloud_count_bound ht₀ ht₁ h₀ hs (show δ ≤ _ from min_le_left _ _)
    obtain ⟨N₁,hN₁⟩ := exists_cloud_count_bound ht₀ ht₁ (le_refl (0 : ℝ)) hp
      (show δ ≤ rateCountMargin t (0+p) by simp [δ])
    refine ⟨max N (max N₀ N₁),fun n hn => ?_⟩
    obtain ⟨M₀,M₁,hM₀,hM₁,hlog₀,hlog₁,C,herr⟩ := hN n ((le_max_left _ _).trans hn)
    have hcl := hN₀ n ((le_max_left N₀ N₁).trans ((le_max_right N _).trans hn)) M₀ hM₀ hlog₀
    have hsat := hN₁ n ((le_max_right N₀ N₁).trans ((le_max_right N _).trans hn)) M₁ hM₁
      (by simpa only [zero_add] using hlog₁)
    simp only [mul_zero,messageCount_zero,one_mul] at hsat
    have hspl := split_private_count_le n (mul_nonneg ht₀ hs) (mul_nonneg ht₀ hp)
    rw [← mul_add, show s+p=r₁ by dsimp [p]; ring] at hspl
    change ∃ D : CommonPrivateCode W n (messageCount n (t*r₀)) (messageCount n (t*r₁))
      (messageCount n 0), D.averageError ≤ ε
    rw [messageCount_zero]
    exact split_common_cloud_code C (messageCount_pos _ _) (messageCount_pos _ _) hcl hspl hsat
      (fun m => (degradedMessage_joint_error_le C herr m).trans_eq (by ring))
  have hfun : Continuous (fun t : ℝ => t • rates r₀ r₁ 0) := continuous_id.smul continuous_const
  have hclos : (1 : ℝ) ∈ closure (Set.Ico 0 1) := by
    rw [closure_Ico (by norm_num)]
    exact ⟨zero_le_one,le_rfl⟩
  have him : (1 : ℝ) • rates r₀ r₁ 0 ∈ closure ((fun t : ℝ => t • rates r₀ r₁ 0) '' Set.Ico 0 1) :=
    mem_closure_image hfun.continuousAt hclos
  rw [one_smul] at him
  refine closure_mono ?_ him
  rintro _ ⟨t,ht₀,rfl⟩
  have he : t • rates r₀ r₁ 0 = rates (t*r₀) (t*r₁) 0 := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact mul_zero _
  change IsCommonPrivateAchievable W (t • rates r₀ r₁ 0)
  rw [he]
  exact hscaled ht₀.1 ht₀.2

end Coding

section Swap

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

private def swapPrivateRates (r : Rates) : Rates :=
  rates (r 0) (r 2) (r 1)

private def undoSwapCode {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ m₂ : ℕ}
    (C : CommonPrivateCode (swapBroadcast W) n m₀ m₁ m₂) : CommonPrivateCode W n m₀ m₂ m₁ :=
  ⟨fun m => C.encode (m.1,m.2.2,m.2.1),C.decode₂,C.decode₁⟩

private theorem undoSwapCode_errorAt {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ m₂ : ℕ}
    (C : CommonPrivateCode (swapBroadcast W) n m₀ m₁ m₂) (m : Fin m₀ × Fin m₂ × Fin m₁) :
    (undoSwapCode C).errorAt m = C.errorAt (m.1,m.2.2,m.2.1) := by
  unfold CommonPrivateCode.errorAt
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ : Fin n => Equiv.prodComm Y₁ Y₂))
    _ _ (fun y => ?_)
  exact ite_congr (propext and_comm) (fun _ => rfl) (fun _ => rfl)

private theorem undoSwapCode_averageError {W : BroadcastChannel X Y₁ Y₂} {n m₀ m₁ m₂ : ℕ}
    (C : CommonPrivateCode (swapBroadcast W) n m₀ m₁ m₂) :
    (undoSwapCode C).averageError = C.averageError := by
  simp only [CommonPrivateCode.averageError, undoSwapCode_errorAt]
  rw [show m₀*m₂*m₁ = m₀*m₁*m₂ by ac_rfl]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)) _ _ (fun _ => rfl)

private theorem undoSwapAchievable {W : BroadcastChannel X Y₁ Y₂} {r : Rates}
    (h : IsCommonPrivateAchievable (swapBroadcast W) r) :
    IsCommonPrivateAchievable W (swapPrivateRates r) := by
  refine ⟨fun i => ?_,fun ε hε => ?_⟩
  · fin_cases i
    · exact h.1 0
    · exact h.1 2
    · exact h.1 1
  · obtain ⟨N,hN⟩ := h.2 ε hε
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨C,hC⟩ := hN n hn
    exact ⟨undoSwapCode C, (undoSwapCode_averageError C).le.trans hC⟩

private theorem undoSwapCapacity {W : BroadcastChannel X Y₁ Y₂} {r : Rates}
    (h : r ∈ commonPrivateCapacity (swapBroadcast W)) :
    swapPrivateRates r ∈ commonPrivateCapacity W := by
  have hf : Continuous swapPrivateRates := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 2
    · exact continuous_apply 1
  refine closure_mono ?_ (mem_closure_image hf.continuousAt h)
  rintro _ ⟨r',hr',rfl⟩
  exact undoSwapAchievable hr'

end Swap

section Source

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]

private theorem superpositionGamma_zero_nonneg [Nonempty X] (P : ProbDist (U × V))
    (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P) :
    0 ≤ superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0 := by
  obtain ⟨Q,hΓ,_⟩ := superpositionGamma_attains W (shannonEntropy P.snd) (shannonEntropy P) 0
  have hc : 0 ≤ superpositionCommonInfo W Q := mutualInfo_nonneg _
  have hp : 0 ≤ superpositionPrivateInfo W Q := condMutualInfo_nonneg _
  have hi : 0 ≤ (marginalFst W).mutualInfo Q.snd := mutualInfo_nonneg _
  rw [hΓ]
  unfold superpositionGammaValue
  dsimp only
  rw [add_zero]
  have hB := div_nonneg (add_nonneg hc hp) hH.le
  have hC := div_nonneg hi hH.le
  split_ifs
  · exact le_min hB hC
  · exact le_min (div_nonneg hc (shannonEntropy_nonneg _)) (le_min hB hC)

private theorem superpositionGamma_scaled_vertex [Nonempty X]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂)
    (cite : CitedKornerMarton1977Achievability W) (hH : 0 < shannonEntropy P) :
    superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0 • trivialVertices P 2 ∈
      commonPrivateCapacity W := by
  let H := shannonEntropy P
  let HV := shannonEntropy P.snd
  let ρ := superpositionGamma W HV H 0
  have hρ : 0 ≤ ρ := superpositionGamma_zero_nonneg P W hH
  obtain ⟨Q,hΓ,_⟩ := superpositionGamma_attains W HV H 0
  have hPV : HV ≤ H := by
    have := condEntropy_nonneg P
    exact sub_nonneg.mp this
  have hG : ρ = min ((superpositionCommonInfo W Q + superpositionPrivateInfo W Q) / H)
      ((marginalFst W).mutualInfo Q.snd / H) ∨
      ρ = min (superpositionCommonInfo W Q / HV)
        (min ((superpositionCommonInfo W Q + superpositionPrivateInfo W Q) / H)
          ((marginalFst W).mutualInfo Q.snd / H)) := by
    change ρ = _ at hΓ
    unfold superpositionGammaValue at hΓ
    dsimp only at hΓ
    rw [add_zero] at hΓ
    split_ifs at hΓ
    · exact Or.inl hΓ
    · exact Or.inr hΓ
  have hB : ρ * H ≤ superpositionCommonInfo W Q + superpositionPrivateInfo W Q := by
    apply (le_div_iff₀ hH).mp
    rcases hG with h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hC : ρ * H ≤ (marginalFst W).mutualInfo Q.snd := by
    apply (le_div_iff₀ hH).mp
    rcases hG with h | h
    · rw [h]; exact min_le_right _ _
    · rw [h]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hA : ρ * HV ≤ superpositionCommonInfo W Q := by
    by_cases hz : HV = 0
    · rw [hz,mul_zero]
      exact mutualInfo_nonneg _
    · apply (le_div_iff₀ (lt_of_le_of_ne (shannonEntropy_nonneg P.snd) (Ne.symm hz))).mp
      change ρ = _ at hΓ
      unfold superpositionGammaValue at hΓ
      dsimp only at hΓ
      rw [ite_eq_right hz] at hΓ
      rw [hΓ]
      exact min_le_left _ _
  have he : ρ • trivialVertices P 2 = rates (ρ*HV) (ρ*(H-HV)) 0 := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact mul_zero _
  rw [he]
  have hsum : ρ*HV + ρ*(H-HV) = ρ*H := by ring
  exact commonPrivateCapacity_superposition W cite Q
    (mul_nonneg hρ (shannonEntropy_nonneg P.snd)) (mul_nonneg hρ (sub_nonneg.mpr hPV))
    hA (hsum.trans_le hB) (hsum.trans_le hC)

/-- Theorem 5(1)'s superposition lower bound on the actual trivial-split
separation ratio, conditional on the two uses of the published channel
coding theorem. The source vectors are exactly the two marginal vertices. -/
theorem max_superpositionGamma_le_trivialSeparationRatio [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (cite : CitedKornerMarton1977Achievability W)
    (citeSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
      (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0) ≤
        trivialSeparationRatio P W := by
  have hbdd : BddAbove (feasibleRatios (trivialSplitRegion P) (commonPrivateCapacity W)) := by
    refine (separationRatios_bddAbove P W hH).mono ?_
    rintro ρ ⟨hρ,r,hr,hchan⟩
    exact ⟨hρ,r,trivialSplitRegion_subset_grayWynerRegion P hr,hchan⟩
  unfold trivialSeparationRatio
  refine max_le ?_ ?_
  · exact le_csSup hbdd ⟨superpositionGamma_zero_nonneg P W hH,
      trivialVertices P 2,trivialVertex_mem_trivialSplitRegion P 2,
      superpositionGamma_scaled_vertex P W cite hH⟩
  · let P' := P.map Prod.swap
    let W' := swapBroadcast W
    have hH' : 0 < shannonEntropy P' := by simpa only [P',shannonEntropy_swap] using hH
    let ρ := superpositionGamma W' (shannonEntropy P'.snd) (shannonEntropy P') 0
    have he : ρ = superpositionGamma W' (shannonEntropy P.fst) (shannonEntropy P) 0 := by
      dsimp only [ρ,P']
      rw [snd_map_swap,shannonEntropy_swap]
    have hc' := undoSwapCapacity (superpositionGamma_scaled_vertex P' W' citeSwap hH')
    change swapPrivateRates (ρ • trivialVertices P' 2) ∈ commonPrivateCapacity W at hc'
    have hvec : swapPrivateRates (ρ • trivialVertices P' 2) = ρ • trivialVertices P 1 := by
      funext i
      fin_cases i
      · change ρ*shannonEntropy P'.snd = ρ*shannonEntropy P.fst
        dsimp only [P']
        rw [snd_map_swap]
      · rfl
      · change ρ*(shannonEntropy P' - shannonEntropy P'.snd) =
          ρ*(shannonEntropy P - shannonEntropy P.fst)
        dsimp only [P']
        rw [snd_map_swap,shannonEntropy_swap]
    rw [hvec] at hc'
    change superpositionGamma W' (shannonEntropy P.fst) (shannonEntropy P) 0 ≤ _
    rw [← he]
    exact le_csSup hbdd ⟨superpositionGamma_zero_nonneg P' W' hH',
      trivialVertices P 1,trivialVertex_mem_trivialSplitRegion P 1,hc'⟩

end Source

section Stability

variable {U V X Y₁ Y₂ : Type*} [Fintype U] [Fintype V] [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable [DecidableEq U] [DecidableEq V] [Nonempty U] [Nonempty V]
variable [Nonempty X] [Nonempty Y₁] [Nonempty Y₂]

/-- The two upper inequalities in the operational stability sandwich. The
source comparison uses only the verified inclusion of the trivial splits
in the general Gray–Wyner region. -/
theorem separationGap_le_superposition_and_defect
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (cite : CitedKornerMarton1977Achievability W)
    (citeSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    let R := optimalBcTransmissionRatio P W
    let G := max (superpositionGamma W (shannonEntropy P.snd) (shannonEntropy P) 0)
      (superpositionGamma (swapBroadcast W) (shannonEntropy P.fst) (shannonEntropy P) 0)
    let D := min (moreCapableDefect (marginalFst W) (marginalSnd W))
      (moreCapableDefect (marginalSnd W) (marginalFst W))
    R - separationRatio P W ≤ R - G ∧ R - G ≤ D / shannonEntropy P := by
  have h := (max_superpositionGamma_le_trivialSeparationRatio P W hH cite citeSwap).trans
    (trivialSeparationRatio_le P W hH)
  exact ⟨sub_le_sub_left h _, optimalBcTransmissionRatio_sub_max_superpositionGamma_le_defect P W hH⟩

/-- The lower bound on the relative separation ratio in Theorem 5(3). -/
theorem relativeSeparationRatio_ge_one_sub_defect
    (P : ProbDist (U × V)) (W : BroadcastChannel X Y₁ Y₂) (hH : 0 < shannonEntropy P)
    (hR : 0 < optimalBcTransmissionRatio P W)
    (cite : CitedKornerMarton1977Achievability W)
    (citeSwap : CitedKornerMarton1977Achievability (swapBroadcast W)) :
    let R := optimalBcTransmissionRatio P W
    let D := min (moreCapableDefect (marginalFst W) (marginalSnd W))
      (moreCapableDefect (marginalSnd W) (marginalFst W))
    1 - D / (R * shannonEntropy P) ≤ separationRatio P W / R := by
  let R := optimalBcTransmissionRatio P W
  let D := min (moreCapableDefect (marginalFst W) (marginalSnd W))
    (moreCapableDefect (marginalSnd W) (marginalFst W))
  have h := separationGap_le_superposition_and_defect P W hH cite citeSwap
  have hsep : R - separationRatio P W ≤ D / shannonEntropy P := h.1.trans h.2
  change 1 - D / (R * shannonEntropy P) ≤ separationRatio P W / R
  apply (le_div_iff₀ hR).mpr
  have hcancel : D / (R * shannonEntropy P) * R = D / shannonEntropy P := by
    have hne : R ≠ 0 := hR.ne'
    field_simp [hne,hH.ne']
  rw [sub_mul,one_mul,hcancel]
  linarith only [hsep]

end Stability

section Extremal

open Filter
open scoped Topology

/-- The asymptotic necessary defect in Theorem 5(4). The alphabets may vary
along the sequence. The little-o formulation is expressed by the eventually
valid bound for each positive tolerance. -/
theorem nearExtremal_defect_eventually_ge
    {U V X Y₁ Y₂ : ℕ → Type*}
    [∀ m, Fintype (U m)] [∀ m, Fintype (V m)] [∀ m, Fintype (X m)]
    [∀ m, Fintype (Y₁ m)] [∀ m, Fintype (Y₂ m)] [∀ m, DecidableEq (U m)] [∀ m, DecidableEq (V m)]
    [∀ m, Nonempty (U m)] [∀ m, Nonempty (V m)] [∀ m, Nonempty (X m)]
    [∀ m, Nonempty (Y₁ m)] [∀ m, Nonempty (Y₂ m)]
    (P : ∀ m, ProbDist (U m × V m)) (W : ∀ m, BroadcastChannel (X m) (Y₁ m) (Y₂ m))
    (hH : ∀ m, 0 < shannonEntropy (P m)) (hR : ∀ m, optimalBcTransmissionRatio (P m) (W m) = 1)
    (cite : ∀ m, CitedKornerMarton1977Achievability (W m))
    (citeSwap : ∀ m, CitedKornerMarton1977Achievability (swapBroadcast (W m)))
    (hsep : Tendsto (fun m => separationRatio (P m) (W m)) atTop (𝓝 separationConstant)) :
    ∀ η > 0, ∀ᶠ m : ℕ in atTop,
      ((Real.sqrt 2 - 1) / 2 - η) * shannonEntropy (P m) ≤
        min (moreCapableDefect (marginalFst (W m)) (marginalSnd (W m)))
          (moreCapableDefect (marginalSnd (W m)) (marginalFst (W m))) := by
  intro η hη
  have hlim := (tendsto_order.1 hsep).2 (separationConstant + η) (lt_add_of_pos_right _ hη)
  filter_upwards [hlim] with m hm
  have hgap := separationGap_le_superposition_and_defect (P m) (W m) (hH m) (cite m) (citeSwap m)
  dsimp only at hgap
  have hg := (le_div_iff₀ (hH m)).mp (hgap.1.trans hgap.2)
  rw [hR m] at hg
  have hs : (Real.sqrt 2 - 1) / 2 - η ≤ 1 - separationRatio (P m) (W m) := by
    unfold separationConstant at hm
    linarith only [hm]
  exact (mul_le_mul_of_nonneg_right hs (hH m).le).trans hg

end Extremal

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
