import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.CloudPacking
import Mathlib.Algebra.Group.Fin.Basic

/-! Operational time sharing for the common/private broadcast capacity region. -/

open InfoTheory.Bridge Filter
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

private abbrev Messages (k₀ k₁ k₂ : ℕ) := Fin k₀ × Fin k₁ × Fin k₂

private def shiftedEmbedding {M K : ℕ} [NeZero K] (h : M ≤ K) (s : Fin K) : Fin M ↪ Fin K :=
  ⟨fun m => s + Fin.castLE h m, fun _ _ he => Fin.castLE_injective h (add_left_cancel he)⟩

section FiniteCodes

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable {W : BroadcastChannel X Y₁ Y₂}

private noncomputable def CommonPrivateCode.restrict {n M₀ M₁ M₂ K₀ K₁ K₂ : ℕ}
    [NeZero M₀] [NeZero M₁] [NeZero M₂] (C : CommonPrivateCode W n K₀ K₁ K₂)
    (e₀ : Fin M₀ ↪ Fin K₀) (e₁ : Fin M₁ ↪ Fin K₁) (e₂ : Fin M₂ ↪ Fin K₂) :
    CommonPrivateCode W n M₀ M₁ M₂ where
  encode m := C.encode (e₀ m.1,e₁ m.2.1,e₂ m.2.2)
  decode₁ y := (Function.invFun e₀ (C.decode₁ y).1, Function.invFun e₁ (C.decode₁ y).2)
  decode₂ y := (Function.invFun e₀ (C.decode₂ y).1, Function.invFun e₂ (C.decode₂ y).2)

private theorem CommonPrivateCode.restrict_errorAt_le {n M₀ M₁ M₂ K₀ K₁ K₂ : ℕ}
    [NeZero M₀] [NeZero M₁] [NeZero M₂] (C : CommonPrivateCode W n K₀ K₁ K₂)
    (e₀ : Fin M₀ ↪ Fin K₀) (e₁ : Fin M₁ ↪ Fin K₁) (e₂ : Fin M₂ ↪ Fin K₂) (m : Messages M₀ M₁ M₂) :
    (C.restrict e₀ e₁ e₂).errorAt m ≤ C.errorAt (e₀ m.1,e₁ m.2.1,e₂ m.2.2) := by
  unfold CommonPrivateCode.errorAt
  apply Finset.sum_le_sum
  intro y _
  dsimp only [CommonPrivateCode.restrict]
  let good : Prop := C.decode₁ (fun i => (y i).1) = (e₀ m.1, e₁ m.2.1) ∧
    C.decode₂ (fun i => (y i).2) = (e₀ m.1, e₂ m.2.2)
  by_cases hg : good
  · have hl₀ := Function.leftInverse_invFun e₀.injective
    have hl₁ := Function.leftInverse_invFun e₁.injective
    have hl₂ := Function.leftInverse_invFun e₂.injective
    simp [hg.1,hg.2,hl₀ m.1,hl₁ m.2.1,hl₂ m.2.2]
  · have hg' : ¬ (C.decode₁ (fun i => (y i).1) = (e₀ m.1, e₁ m.2.1) ∧
      C.decode₂ (fun i => (y i).2) = (e₀ m.1, e₂ m.2.2)) := hg
    rw [ite_eq_right hg']
    let q : ℝ := (W.power n).trans (C.encode (e₀ m.1,e₁ m.2.1,e₂ m.2.2)) y
    let good' : Prop := (Function.invFun e₀ (C.decode₁ (fun i => (y i).1)).1,
        Function.invFun e₁ (C.decode₁ (fun i => (y i).1)).2) = (m.1,m.2.1) ∧
      (Function.invFun e₀ (C.decode₂ (fun i => (y i).2)).1,
        Function.invFun e₂ (C.decode₂ (fun i => (y i).2)).2) = (m.1,m.2.2)
    have hq : 0 ≤ q := (W.power n).nonneg _ _
    have hh := ite_le_sup (0 : ℝ) q good'
    rw [sup_eq_right.mpr hq] at hh
    exact hh

/-- Restrict all three message sets without increasing either the joint average
error criterion or the channel blocklength. -/
theorem exists_commonPrivate_restriction {n M₀ M₁ M₂ K₀ K₁ K₂ : ℕ}
    [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero K₀] [NeZero K₁] [NeZero K₂]
    (C : CommonPrivateCode W n K₀ K₁ K₂) (h₀ : M₀ ≤ K₀) (h₁ : M₁ ≤ K₁) (h₂ : M₂ ≤ K₂) :
    ∃ C' : CommonPrivateCode W n M₀ M₁ M₂, C'.averageError ≤ C.averageError := by
  classical
  let E (s : Messages K₀ K₁ K₂) (m : Messages M₀ M₁ M₂) : Messages K₀ K₁ K₂ :=
    (shiftedEmbedding h₀ s.1 m.1,shiftedEmbedding h₁ s.2.1 m.2.1,shiftedEmbedding h₂ s.2.2 m.2.2)
  let score (s : Messages K₀ K₁ K₂) := ∑ m : Messages M₀ M₁ M₂, C.errorAt (E s m)
  let newSize : ℝ := (M₀*M₁*M₂ : ℕ)
  let oldSize : ℝ := (K₀*K₁*K₂ : ℕ)
  have hn : 0 < newSize := by dsimp [newSize]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (NeZero.pos M₀) (NeZero.pos M₁)) (NeZero.pos M₂)
  have ho : 0 < oldSize := by dsimp [oldSize]; exact_mod_cast Nat.mul_pos (Nat.mul_pos (NeZero.pos K₀) (NeZero.pos K₁)) (NeZero.pos K₂)
  have hsum (m : Messages M₀ M₁ M₂) :
      ∑ s, C.errorAt (E s m) = ∑ s, C.errorAt s := by
    let e := (Equiv.addRight (Fin.castLE h₀ m.1)).prodCongr
      ((Equiv.addRight (Fin.castLE h₁ m.2.1)).prodCongr (Equiv.addRight (Fin.castLE h₂ m.2.2)))
    exact e.sum_comp C.errorAt
  have hc₁ : Fintype.card (Messages M₀ M₁ M₂) = M₀*M₁*M₂ := by simp [Messages,mul_assoc]
  have hc₂ : Fintype.card (Messages K₀ K₁ K₂) = K₀*K₁*K₂ := by simp [Messages,mul_assoc]
  have htot : (∑ s, score s) = newSize * ∑ m, C.errorAt m := by
    unfold score
    rw [Finset.sum_comm]
    simp_rw [hsum, Finset.sum_const, Finset.card_univ, hc₁, nsmul_eq_mul, newSize]
  obtain ⟨s,_,hs⟩ := Finset.exists_min_image (Finset.univ : Finset (Messages K₀ K₁ K₂))
    score Finset.univ_nonempty
  have hsum_le : oldSize * score s ≤ newSize * ∑ m, C.errorAt m := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Messages K₀ K₁ K₂))) (fun u hu => hs u hu)
    rw [htot, Finset.sum_const, Finset.card_univ, hc₂, nsmul_eq_mul] at h
    exact h
  let C' := C.restrict (shiftedEmbedding h₀ s.1) (shiftedEmbedding h₁ s.2.1) (shiftedEmbedding h₂ s.2.2)
  refine ⟨C',?_⟩
  have hle : ∑ m, C'.errorAt m ≤ score s :=
    Finset.sum_le_sum (fun m _ => C.restrict_errorAt_le _ _ _ m)
  exact (div_le_div_of_nonneg_right hle hn.le).trans ((div_le_div_iff₀ hn ho).mpr (by simpa [mul_comm] using hsum_le))

private def productMessages (M₀ M₁ M₂ K₀ K₁ K₂ : ℕ) :
    Messages (M₀*K₀) (M₁*K₁) (M₂*K₂) ≃ Messages M₀ M₁ M₂ × Messages K₀ K₁ K₂ where
  toFun m :=
    let a := finProdFinEquiv.symm m.1
    let b := finProdFinEquiv.symm m.2.1
    let c := finProdFinEquiv.symm m.2.2
    ((a.1,b.1,c.1),(a.2,b.2,c.2))
  invFun m := (finProdFinEquiv (m.1.1,m.2.1),finProdFinEquiv (m.1.2.1,m.2.2.1),
    finProdFinEquiv (m.1.2.2,m.2.2.2))
  left_inv m := by
    exact Prod.ext (finProdFinEquiv.apply_symm_apply m.1)
      (Prod.ext (finProdFinEquiv.apply_symm_apply m.2.1) (finProdFinEquiv.apply_symm_apply m.2.2))
  right_inv m := by simp

private def CommonPrivateCode.append {n k M₀ M₁ M₂ K₀ K₁ K₂ : ℕ}
    (C : CommonPrivateCode W n M₀ M₁ M₂) (D : CommonPrivateCode W k K₀ K₁ K₂) :
    CommonPrivateCode W (n+k) (M₀*K₀) (M₁*K₁) (M₂*K₂) where
  encode m :=
    let z := productMessages M₀ M₁ M₂ K₀ K₁ K₂ m
    Fin.append (C.encode z.1) (D.encode z.2)
  decode₁ y :=
    let a := C.decode₁ (fun i => y (Fin.castAdd k i))
    let b := D.decode₁ (fun i => y (Fin.natAdd n i))
    (finProdFinEquiv (a.1,b.1),finProdFinEquiv (a.2,b.2))
  decode₂ y :=
    let a := C.decode₂ (fun i => y (Fin.castAdd k i))
    let b := D.decode₂ (fun i => y (Fin.natAdd n i))
    (finProdFinEquiv (a.1,b.1),finProdFinEquiv (a.2,b.2))

private theorem CommonPrivateCode.append_errorAt {n k M₀ M₁ M₂ K₀ K₁ K₂ : ℕ}
    (C : CommonPrivateCode W n M₀ M₁ M₂) (D : CommonPrivateCode W k K₀ K₁ K₂)
    (m : Messages M₀ M₁ M₂) (m' : Messages K₀ K₁ K₂) :
    (C.append D).errorAt ((productMessages M₀ M₁ M₂ K₀ K₁ K₂).symm (m,m')) ≤ C.errorAt m + D.errorAt m' := by
  let bad₁ (y : Fin n → Y₁ × Y₂) := ¬ (C.decode₁ (fun i => (y i).1) = (m.1,m.2.1) ∧
    C.decode₂ (fun i => (y i).2) = (m.1,m.2.2))
  let bad₂ (y : Fin k → Y₁ × Y₂) := ¬ (D.decode₁ (fun i => (y i).1) = (m'.1,m'.2.1) ∧
    D.decode₂ (fun i => (y i).2) = (m'.1,m'.2.2))
  have h := concat_commonPrivate_errorAt_le W (C.append D)
    ((productMessages M₀ M₁ M₂ K₀ K₁ K₂).symm (m,m')) (C.encode m) (D.encode m')
    (by simp [append]) bad₁ bad₂ 0 le_rfl (by
      intro y₁ y₂ hf ha hb
      exfalso
      apply hf
      have ha' := not_not.mp ha
      have hb' := not_not.mp hb
      simp only [append, Fin.append_left, Fin.append_right, ha'.1, ha'.2, hb'.1, hb'.2,
        productMessages, Equiv.coe_fn_symm_mk, and_self])
  have h₁ : (∑ y, if bad₁ y then (W.power n).trans (C.encode m) y else 0) = C.errorAt m := by
    unfold CommonPrivateCode.errorAt
    apply Finset.sum_congr rfl
    intro y _
    unfold bad₁
    split_ifs <;> rfl
  have h₂ : (∑ y, if bad₂ y then (W.power k).trans (D.encode m') y else 0) = D.errorAt m' := by
    unfold CommonPrivateCode.errorAt
    apply Finset.sum_congr rfl
    intro y _
    unfold bad₂
    split_ifs <;> rfl
  rw [← h₁,← h₂]
  simp only [add_zero] at h
  convert h using 1
  congr
  all_goals funext y; split_ifs <;> rfl

/-- Time share two finite codes by taking the Cartesian product of each
message set and decoding the corresponding two subblocks. -/
theorem concat_commonPrivate_averageError_le {n k M₀ M₁ M₂ K₀ K₁ K₂ : ℕ}
    [NeZero M₀] [NeZero M₁] [NeZero M₂] [NeZero K₀] [NeZero K₁] [NeZero K₂]
    (C : CommonPrivateCode W n M₀ M₁ M₂) (D : CommonPrivateCode W k K₀ K₁ K₂) :
    ∃ E : CommonPrivateCode W (n+k) (M₀*K₀) (M₁*K₁) (M₂*K₂), E.averageError ≤ C.averageError + D.averageError := by
  refine ⟨C.append D,?_⟩
  have hC : (0 : ℝ) < (M₀*M₁*M₂ : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos (NeZero.pos M₀) (NeZero.pos M₁)) (NeZero.pos M₂)
  have hD : (0 : ℝ) < (K₀*K₁*K₂ : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.mul_pos (NeZero.pos K₀) (NeZero.pos K₁)) (NeZero.pos K₂)
  have hh : (∑ m, ∑ m', (C.append D).errorAt ((productMessages M₀ M₁ M₂ K₀ K₁ K₂).symm (m,m'))) ≤
      ∑ m, ∑ m', (C.errorAt m+D.errorAt m') := Finset.sum_le_sum (fun m _ =>
        Finset.sum_le_sum (fun m' _ => C.append_errorAt D m m'))
  unfold CommonPrivateCode.averageError
  rw [← (productMessages M₀ M₁ M₂ K₀ K₁ K₂).symm.sum_comp (C.append D).errorAt, Fintype.sum_prod_type]
  refine (div_le_div_of_nonneg_right hh (by positivity)).trans_eq ?_
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  push_cast at *
  field_simp [show (M₀ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne M₀,
    show (M₁ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne M₁, show (M₂ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne M₂,
    show (K₀ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne K₀, show (K₁ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne K₁,
    show (K₂ : ℝ) ≠ 0 by exact_mod_cast NeZero.ne K₂]

end FiniteCodes

section Operational

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]
variable {W : BroadcastChannel X Y₁ Y₂}

private instance messageCount_neZero (n : ℕ) (x : ℝ) : NeZero (messageCount n x) :=
  ⟨by unfold messageCount; omega⟩

private theorem messageCount_bounds (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (2 : ℝ)^((n : ℝ)*r) / 2 ≤ messageCount n r ∧
    (messageCount n r : ℝ) ≤ (2 : ℝ)^((n : ℝ)*r) := by
  let x := (2 : ℝ)^((n : ℝ)*r)
  have hx : 1 ≤ x := Real.one_le_rpow (by norm_num) (by positivity)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hfloor' : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfloor
  change x / 2 ≤ (max 1 ⌊x⌋₊ : ℕ) ∧ ((max 1 ⌊x⌋₊ : ℕ) : ℝ) ≤ x
  rw [max_eq_right hfloor]
  exact ⟨by linarith, Nat.floor_le (by linarith)⟩

private noncomputable def blockLeft (θ : ℝ) (n : ℕ) : ℕ := ⌊θ * (n : ℝ)⌋₊
private noncomputable def blockRight (θ : ℝ) (n : ℕ) : ℕ := n - blockLeft θ n

private theorem blockLength_sum {θ : ℝ} (hθ : θ ≤ 1) (n : ℕ) :
    blockLeft θ n + blockRight θ n = n := by
  apply Nat.add_sub_of_le
  simpa [blockLeft] using Nat.floor_mono (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) n) hθ)

private theorem blockLength_estimates {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    θ*(n : ℝ)-1 ≤ blockLeft θ n ∧ (1-θ)*(n : ℝ) ≤ blockRight θ n := by
  have h := Nat.lt_floor_add_one (θ * (n : ℝ))
  have h₁ : (blockLeft θ n : ℝ) ≤ θ * (n : ℝ) := Nat.floor_le (mul_nonneg hθ.1 (Nat.cast_nonneg _))
  have he := congrArg (fun k : ℕ => (k : ℝ)) (blockLength_sum hθ.2 n)
  push_cast at he
  exact ⟨by change _ ≤ (⌊θ * (n : ℝ)⌋₊ : ℝ); linarith, by linarith⟩

private theorem eventual_message_product {θ δ a b : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, messageCount n ((1-δ)*(θ*a+(1-θ)*b)) ≤
      messageCount (blockLeft θ n) a * messageCount (blockRight θ n) b := by
  let c := θ*a+(1-θ)*b
  have hc : 0 ≤ c := by dsimp [c]; exact add_nonneg (mul_nonneg hθ.1.le ha) (mul_nonneg (sub_nonneg.mpr hθ.2.le) hb)
  by_cases h : c = 0
  · refine Eventually.of_forall fun n => ?_
    change messageCount n ((1-δ)*c) ≤ _
    rw [h,mul_zero,messageCount_zero]
    exact Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have hc' : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
  let N : ℝ := (a+2)/(δ*c)
  obtain ⟨k,hk⟩ := exists_nat_ge N
  filter_upwards [eventually_ge_atTop k] with n hn
  have hlarge : N ≤ (n : ℝ) := hk.trans (by exact_mod_cast hn)
  have hh := (div_le_iff₀ (mul_pos hδ.1 hc')).mp hlarge
  obtain ⟨hl,hr⟩ := blockLength_estimates ⟨hθ.1.le,hθ.2.le⟩ n
  have hExp : (n : ℝ)*((1-δ)*c)+2 ≤ (blockLeft θ n : ℝ)*a + (blockRight θ n : ℝ)*b := by
    have hl' := mul_le_mul_of_nonneg_right hl ha
    have hr' := mul_le_mul_of_nonneg_right hr hb
    dsimp only [c] at hh ⊢
    nlinarith only [hh,hl',hr']
  change messageCount n ((1-δ)*c) ≤ _
  have hcount := (messageCount_bounds n (mul_nonneg (sub_nonneg.mpr hδ.2.le) hc)).2
  have hL := (messageCount_bounds (blockLeft θ n) ha).1
  have hR := (messageCount_bounds (blockRight θ n) hb).1
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hExp
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hpow
  norm_num1 at hpow
  exact_mod_cast hcount.trans ((show (2 : ℝ)^((n : ℝ)*((1-δ)*c)) ≤
    ((2 : ℝ)^((blockLeft θ n : ℝ)*a)/2) * ((2 : ℝ)^((blockRight θ n : ℝ)*b)/2) by linarith only [hpow]).trans
      (mul_le_mul hL hR (by positivity) (by positivity)))

private theorem blockLeft_eventually_ge {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k ≤ blockLeft θ n := by
  obtain ⟨j,hj⟩ := exists_nat_ge (((k : ℝ)+1)/θ)
  filter_upwards [eventually_ge_atTop j] with n hn
  have h := (div_le_iff₀ hθ.1).mp (hj.trans (show (j : ℝ) ≤ n by exact_mod_cast hn))
  have hh := (blockLength_estimates ⟨hθ.1.le,hθ.2.le⟩ n).1
  exact_mod_cast (show (k : ℝ) ≤ blockLeft θ n by nlinarith only [h,hh])

private theorem blockRight_eventually_ge {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k ≤ blockRight θ n := by
  obtain ⟨j,hj⟩ := exists_nat_ge ((k : ℝ)/(1-θ))
  filter_upwards [eventually_ge_atTop j] with n hn
  have h := (div_le_iff₀ (sub_pos.mpr hθ.2)).mp (hj.trans (show (j : ℝ) ≤ n by exact_mod_cast hn))
  have hh := (blockLength_estimates ⟨hθ.1.le,hθ.2.le⟩ n).2
  exact_mod_cast (show (k : ℝ) ≤ blockRight θ n by nlinarith only [h,hh])

private theorem CommonPrivateCode.cast_length {n k M₀ M₁ M₂ : ℕ}
    (h : n = k) (C : CommonPrivateCode W n M₀ M₁ M₂) :
    ∃ D : CommonPrivateCode W k M₀ M₁ M₂, D.averageError = C.averageError := by
  subst k
  exact ⟨C,rfl⟩

private theorem timeSharing_inner {θ δ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {r s : Rates} (hr : IsCommonPrivateAchievable W r) (hs : IsCommonPrivateAchievable W s) :
    IsCommonPrivateAchievable W ((1-δ) • (θ • r + (1-θ) • s)) := by
  refine ⟨fun j => mul_nonneg (sub_nonneg.mpr hδ.2.le)
    (add_nonneg (mul_nonneg hθ.1.le (hr.1 j)) (mul_nonneg (sub_nonneg.mpr hθ.2.le) (hs.1 j))),?_⟩
  intro ε hε
  obtain ⟨Nr,hr₀⟩ := hr.2 (ε/2) (by positivity)
  obtain ⟨Ns,hs₀⟩ := hs.2 (ε/2) (by positivity)
  apply eventually_atTop.mp
  filter_upwards [blockLeft_eventually_ge hθ Nr,blockRight_eventually_ge hθ Ns,
    eventual_message_product hθ hδ (hr.1 0) (hs.1 0),
    eventual_message_product hθ hδ (hr.1 1) (hs.1 1),
    eventual_message_product hθ hδ (hr.1 2) (hs.1 2)] with n hnr hns h₀ h₁ h₂
  obtain ⟨C,hC⟩ := hr₀ _ hnr
  obtain ⟨D,hD⟩ := hs₀ _ hns
  obtain ⟨E,hE⟩ := concat_commonPrivate_averageError_le C D
  have (a b : ℕ) (x y : ℝ) : NeZero (messageCount a x * messageCount b y) :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  obtain ⟨E',hE'⟩ := exists_commonPrivate_restriction E h₀ h₁ h₂
  obtain ⟨E'',hE''⟩ := E'.cast_length (blockLength_sum hθ.2.le n)
  exact ⟨E'', by linarith only [hC,hD,hE,hE',hE'']⟩

private theorem timeSharing_mem_closure {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {r s : Rates} (hr : IsCommonPrivateAchievable W r) (hs : IsCommonPrivateAchievable W s) :
    θ • r + (1-θ) • s ∈ commonPrivateCapacity W := by
  let x := θ • r + (1-θ) • s
  let δ (n : ℕ) := (1 : ℝ)/(n+2 : ℕ)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)
  have hδ' (n : ℕ) : δ n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn : (1 : ℝ) < (n+2 : ℕ) := by exact_mod_cast (show 1 < n+2 by omega)
    exact ⟨by dsimp [δ]; positivity, (div_lt_one (by linarith)).mpr hn⟩
  have hlim : Tendsto (fun n => (1-δ n) • x) atTop (𝓝 x) := by
    have ha : Tendsto (fun n => 1-δ n) atTop (𝓝 (1 : ℝ)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hδ
    simpa only [one_smul] using ha.smul (tendsto_const_nhds (x := x))
  exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n =>
    subset_closure (timeSharing_inner hθ (hδ' n) hr hs))

/-- The actual common/private capacity region is closed under operational time sharing,
including exact zero message streams. -/
theorem commonPrivateCapacity_timeSharing {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {r s : Rates} (hr : r ∈ commonPrivateCapacity W) (hs : s ∈ commonPrivateCapacity W) :
    θ • r + (1-θ) • s ∈ commonPrivateCapacity W := by
  rcases hθ.1.eq_or_lt with h₀ | h₀
  · rw [← h₀]
    simpa using hs
  rcases hθ.2.eq_or_lt with h₁ | h₁
  · rw [h₁]
    simpa using hr
  let f (rs : Rates × Rates) : Rates := θ • rs.1 + (1-θ) • rs.2
  have hleft : Continuous (fun z : Rates × Rates => θ • z.1) := continuous_fst.const_smul θ
  have hright : Continuous (fun z : Rates × Rates => (1-θ) • z.2) := continuous_snd.const_smul (1-θ)
  have hf : Continuous f := hleft.add hright
  let A := {x : Rates | IsCommonPrivateAchievable W x}
  have hpair : (r,s) ∈ closure (A ×ˢ A) := by rw [closure_prod_eq]; exact ⟨hr,hs⟩
  exact (closure_minimal (show f '' (A ×ˢ A) ⊆ commonPrivateCapacity W from by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    exact timeSharing_mem_closure ⟨h₀,h₁⟩ hu hv) isClosed_closure) (mem_closure_image hf.continuousAt hpair)

private theorem messageCount_mono (n : ℕ) {r s : ℝ} (h : r ≤ s) : messageCount n r ≤ messageCount n s := by
  unfold messageCount
  exact max_le_max_left 1 (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n))))

private theorem achievable_downward {r s : Rates} (hr : IsCommonPrivateAchievable W r)
    (hs : ∀ j, 0 ≤ s j) (hle : s ≤ r) : IsCommonPrivateAchievable W s := by
  refine ⟨hs, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hr.2 ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨C, hC⟩ := hN n hn
  obtain ⟨D, hD⟩ := exists_commonPrivate_restriction C (messageCount_mono n (hle 0))
    (messageCount_mono n (hle 1)) (messageCount_mono n (hle 2))
  exact ⟨D, hD.trans hC⟩

/-- The operational region is downward closed among nonnegative triples. -/
theorem commonPrivateCapacity_downward {r s : Rates} (hr : r ∈ commonPrivateCapacity W)
    (hs : ∀ j, 0 ≤ s j) (hle : s ≤ r) : s ∈ commonPrivateCapacity W := by
  let f (a : Rates) : Rates := fun j => min (s j) (a j)
  have hf : Continuous f := continuous_pi fun j => continuous_const.min (continuous_apply j)
  have hir : f r = s := by funext j; exact min_eq_left (hle j)
  let A := {a : Rates | IsCommonPrivateAchievable W a}
  have h : f '' A ⊆ commonPrivateCapacity W := by
    rintro _ ⟨a,ha,rfl⟩
    exact subset_closure (achievable_downward ha (fun i => le_min (hs i) (ha.1 i))
      (fun i => min_le_right _ _))
  rw [← hir]
  exact closure_minimal h isClosed_closure (mem_closure_image hf.continuousAt hr)

private def splitMessages (A B C M N : ℕ) : Messages A (B*M) (C*N) ≃ Messages (A*B*C) M N where
  toFun m :=
    let x := finProdFinEquiv.symm m.2.1
    let y := finProdFinEquiv.symm m.2.2
    (finProdFinEquiv (finProdFinEquiv (m.1,x.1),y.1),x.2,y.2)
  invFun m :=
    let z := finProdFinEquiv.symm m.1
    let ab := finProdFinEquiv.symm z.1
    (ab.1,finProdFinEquiv (ab.2,m.2.1),finProdFinEquiv (z.2,m.2.2))
  left_inv m := by
    simp only [Equiv.symm_apply_apply]
    exact Prod.ext rfl (Prod.ext (finProdFinEquiv.apply_symm_apply _) (finProdFinEquiv.apply_symm_apply _))
  right_inv m := by
    simp only [Equiv.symm_apply_apply]
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    let z : Fin (A*B) × Fin C := finProdFinEquiv.symm m.1
    change finProdFinEquiv (finProdFinEquiv (finProdFinEquiv.symm z.1),z.2) = m.1
    rw [Equiv.apply_symm_apply]
    exact finProdFinEquiv.apply_symm_apply m.1

private def CommonPrivateCode.splitCommon {n A B C M N : ℕ}
    (E : CommonPrivateCode W n (A*B*C) M N) : CommonPrivateCode W n A (B*M) (C*N) where
  encode m := E.encode (splitMessages A B C M N m)
  decode₁ y :=
    let d := E.decode₁ y
    let ab := finProdFinEquiv.symm (finProdFinEquiv.symm d.1).1
    (ab.1,finProdFinEquiv (ab.2,d.2))
  decode₂ y :=
    let d := E.decode₂ y
    let z := finProdFinEquiv.symm d.1
    (finProdFinEquiv.symm z.1 |>.1,finProdFinEquiv (z.2,d.2))

private theorem splitCommon_error_le {n A B C M N : ℕ}
    (E : CommonPrivateCode W n (A*B*C) M N) (m : Messages A (B*M) (C*N)) :
    E.splitCommon.errorAt m ≤ E.errorAt (splitMessages A B C M N m) := by
  unfold CommonPrivateCode.errorAt
  apply Finset.sum_le_sum
  intro y _
  let z := splitMessages A B C M N m
  let good := E.decode₁ (fun i => (y i).1) = (z.1,z.2.1) ∧
    E.decode₂ (fun i => (y i).2) = (z.1,z.2.2)
  let good' := E.splitCommon.decode₁ (fun i => (y i).1) = (m.1,m.2.1) ∧
    E.splitCommon.decode₂ (fun i => (y i).2) = (m.1,m.2.2)
  let p := (W.power n).trans (E.encode z) y
  change (if good' then 0 else p) ≤ (if good then 0 else p)
  by_cases h : good
  · have h' : good' := by
      dsimp only [good',CommonPrivateCode.splitCommon]
      rw [h.1,h.2]
      dsimp only [z,splitMessages,Equiv.coe_fn_mk]
      simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
      exact ⟨finProdFinEquiv.apply_symm_apply m.2.1,finProdFinEquiv.apply_symm_apply m.2.2⟩
    simp [h,h']
  · rw [ite_eq_right h]
    have hp : 0 ≤ p := (W.power n).nonneg _ _
    exact (ite_le_sup 0 p good').trans_eq (sup_eq_right.mpr hp)

private theorem splitCommon_averageError_le {n A B C M N : ℕ}
    (E : CommonPrivateCode W n (A*B*C) M N) : E.splitCommon.averageError ≤ E.averageError := by
  unfold CommonPrivateCode.averageError
  rw [show A*(B*M)*(C*N) = (A*B*C)*M*N by ac_rfl, ← (splitMessages A B C M N).sum_comp E.errorAt]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun m _ => splitCommon_error_le E m) (by positivity)

private theorem messageCount_product_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    messageCount n a * messageCount n b ≤ messageCount n (a+b) := by
  apply le_trans _ (le_max_right _ _)
  apply Nat.le_floor
  push_cast
  rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul (messageCount_bounds n ha).2 (messageCount_bounds n hb).2 (by positivity) (by positivity)

private theorem messageCount_split_eventual {δ a b : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᶠ n : ℕ in atTop, messageCount n ((1-δ)*(a+b)) ≤ messageCount n a * messageCount n b := by
  by_cases h : a+b = 0
  · refine Eventually.of_forall fun n => ?_
    rw [h,mul_zero,messageCount_zero]
    exact Nat.mul_pos (NeZero.pos _) (NeZero.pos _)
  have hab : 0 < a+b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  have hd : 0 < δ*(a+b) := mul_pos hδ.1 hab
  obtain ⟨K,hK⟩ := exists_nat_ge (2/(δ*(a+b)))
  filter_upwards [eventually_ge_atTop K] with n hn
  have h := (div_le_iff₀ hd).mp (hK.trans (show (K : ℝ) ≤ n by exact_mod_cast hn))
  have hs : (n : ℝ)*((1-δ)*(a+b))+2 ≤ (n : ℝ)*a+(n : ℝ)*b := by nlinarith only [h]
  have hp := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hs
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hp
  norm_num1 at hp
  have hpow : (2 : ℝ)^((n : ℝ)*((1-δ)*(a+b))) ≤
      ((2 : ℝ)^((n : ℝ)*a)/2) * ((2 : ℝ)^((n : ℝ)*b)/2) := by linarith only [hp]
  exact_mod_cast ((messageCount_bounds n (mul_nonneg (sub_nonneg.mpr hδ.2.le) hab.le)).2.trans
    (hpow.trans (mul_le_mul (messageCount_bounds n ha).1 (messageCount_bounds n hb).1 (by positivity) (by positivity))))

private noncomputable def splitRates (α β γ : ℝ) (r : Rates) : Rates :=
  rates (α*r 0) (β*r 0+r 1) (γ*r 0+r 2)

private theorem achievable_split_scaled {α β γ δ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ)
    (hfrac : α+β+γ = 1) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) {r : Rates} (hr : IsCommonPrivateAchievable W r) :
    IsCommonPrivateAchievable W ((1-δ) • splitRates α β γ r) := by
  have h₀ := mul_nonneg ha (hr.1 0)
  have h₁ := mul_nonneg hb (hr.1 0)
  have h₂ := mul_nonneg hc (hr.1 0)
  have hδ₀ : 0 ≤ 1-δ := sub_nonneg.mpr hδ.2.le
  refine ⟨?_,?_⟩
  · intro j
    fin_cases j
    · exact mul_nonneg hδ₀ h₀
    · exact mul_nonneg hδ₀ (add_nonneg h₁ (hr.1 1))
    · exact mul_nonneg hδ₀ (add_nonneg h₂ (hr.1 2))
  intro ε he
  obtain ⟨N,hN⟩ := hr.2 ε he
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop N,messageCount_split_eventual hδ h₁ (hr.1 1),
    messageCount_split_eventual hδ h₂ (hr.1 2)] with n hn hnc₁ hnc₂
  obtain ⟨E,hE⟩ := hN n hn
  have he₀ : (α*r 0+β*r 0)+γ*r 0 = r 0 := by
    linear_combination r 0 * hfrac
  have hcomm : messageCount n (α*r 0)*messageCount n (β*r 0)*messageCount n (γ*r 0) ≤ messageCount n (r 0) := by
    exact (Nat.mul_le_mul_right _ (messageCount_product_le n h₀ h₁)).trans
      ((messageCount_product_le n (add_nonneg h₀ h₁) h₂).trans_eq (congrArg (messageCount n) he₀))
  have (a b : ℕ) (x y : ℝ) : NeZero (messageCount a x * messageCount b y) :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have : NeZero (messageCount n (α*r 0)*messageCount n (β*r 0)*messageCount n (γ*r 0)) :=
    ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  obtain ⟨E',hE'⟩ := exists_commonPrivate_restriction E hcomm le_rfl le_rfl
  have hNC : messageCount n ((1-δ)*(α*r 0)) ≤ messageCount n (α*r 0) :=
    messageCount_mono n (mul_le_of_le_one_left h₀ (by linarith [hδ.1]))
  obtain ⟨D,hD⟩ := exists_commonPrivate_restriction E'.splitCommon hNC hnc₁ hnc₂
  exact ⟨D,hD.trans ((splitCommon_averageError_le E').trans (hE'.trans hE))⟩

private theorem splitRates_mem_closure {α β γ : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) (hc : 0 ≤ γ)
    (hfrac : α+β+γ = 1) {r : Rates} (hr : IsCommonPrivateAchievable W r) :
    splitRates α β γ r ∈ commonPrivateCapacity W := by
  let δ (n : ℕ) := (1 : ℝ)/(n+2 : ℕ)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 2)
  have hδ' (n : ℕ) : δ n ∈ Set.Ioo (0 : ℝ) 1 := by
    have hn : (1 : ℝ) < (n+2 : ℕ) := by exact_mod_cast (show 1 < n+2 by omega)
    exact ⟨by dsimp [δ]; positivity, (div_lt_one (by linarith)).mpr hn⟩
  have ha' : Tendsto (fun n => 1-δ n) atTop (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hδ
  have hlim : Tendsto (fun n => (1-δ n) • splitRates α β γ r) atTop (𝓝 (splitRates α β γ r)) := by
    simpa only [one_smul] using ha'.smul (tendsto_const_nhds (x := splitRates α β γ r))
  exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n =>
    subset_closure (achievable_split_scaled ha hb hc hfrac (hδ' n) hr))

/-- Transfer a common-message portion to each private stream. The encoder
packs the three portions into the old common message and each receiver retains
its own portion and its old private message. -/
theorem commonPrivateCapacity_rateSplit {r₀ r₁ r₂ s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (h : s₁+s₂ ≤ r₀) (hr : rates r₀ r₁ r₂ ∈ commonPrivateCapacity W) :
    rates (r₀-s₁-s₂) (s₁+r₁) (s₂+r₂) ∈ commonPrivateCapacity W := by
  rcases eq_or_lt_of_le (show 0 ≤ r₀ by linarith) with h₀ | h₀
  · have hs₁' : s₁ = 0 := by linarith
    have hs₂' : s₂ = 0 := by linarith
    simpa [hs₁',hs₂'] using hr
  let α := (r₀-s₁-s₂)/r₀
  let β := s₁/r₀
  let γ := s₂/r₀
  have ha : 0 ≤ α := div_nonneg (by linarith) h₀.le
  have hb : 0 ≤ β := div_nonneg hs₁ h₀.le
  have hc : 0 ≤ γ := div_nonneg hs₂ h₀.le
  have hfrac : α+β+γ = 1 := by dsimp [α,β,γ]; field_simp; ring
  let f := splitRates α β γ
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    fin_cases j <;> dsimp [f,splitRates,rates] <;> fun_prop
  have he : f (rates r₀ r₁ r₂) = rates (r₀-s₁-s₂) (s₁+r₁) (s₂+r₂) := by
    funext j
    fin_cases j <;> simp [f,splitRates,rates,α,β,γ,h₀.ne']
  let A := {a : Rates | IsCommonPrivateAchievable W a}
  have hi : f '' A ⊆ commonPrivateCapacity W := by
    rintro _ ⟨r,hr,rfl⟩
    exact splitRates_mem_closure ha hb hc hfrac hr
  rw [← he]
  exact closure_minimal hi isClosed_closure (mem_closure_image hf.continuousAt hr)

end Operational

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
