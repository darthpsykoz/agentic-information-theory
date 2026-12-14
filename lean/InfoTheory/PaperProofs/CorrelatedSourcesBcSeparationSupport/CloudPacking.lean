import InfoTheory.Bridge.ChannelCoding
import InfoTheory.Known.Operational
import InfoTheory.PaperProofs.CorrelatedSourcesBcSeparationSupport.Regions

/-! Independent common-message cloud centers and the finite packing average. -/

open InfoTheory.Bridge InfoTheory.Known.Operational
open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation

variable {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]

private noncomputable def cloudBookLaw (P : ProbDist A) : ProbDist (I → A) :=
  ⟨fun f => ∏ i, P.pmf (f i), fun f => Finset.prod_nonneg (fun i _ => P.nonneg _),
    by rw [← Fintype.prod_sum]; simp [P.sum_one]⟩

private theorem cloudBookLaw_assigned_mass (P : ProbDist A) (J : Finset I) (a : I → A) :
    (∑ f : I → A, (cloudBookLaw P).pmf f *
      (if ∀ i ∈ J, f i = a i then 1 else 0)) = ∏ i ∈ J, P.pmf (a i) := by
  let W (i : I) (x : A) := if i ∈ J → x = a i then P.pmf x else 0
  have hw (f : I → A) :
      (cloudBookLaw P).pmf f * (if ∀ i ∈ J, f i = a i then 1 else 0) = ∏ i, W i (f i) := by
    unfold W
    rw [Fintype.prod_ite_zero]
    by_cases h : ∀ i ∈ J, f i = a i <;> simp [h, cloudBookLaw]
  simp_rw [hw, ← Fintype.prod_sum W]
  have hsum (i : I) : ∑ x, W i x = if i ∈ J then P.pmf (a i) else 1 := by
    by_cases hi : i ∈ J
    · simp only [W, hi, true_implies, ite_true]
      rw [Finset.sum_eq_single (a i)]
      · simp
      · intro x _ hx; simp [hx]
      · simp
    · simp [W, hi, P.sum_one]
  simp_rw [hsum]
  rw [← Finset.prod_filter]
  simp

private theorem cloudBookLaw_map_apply (P : ProbDist A) (i : I) :
    (cloudBookLaw (I := I) P).map (fun f => f i) = P := by
  apply probDist_eq_of_pmf
  intro a
  have h := cloudBookLaw_assigned_mass P ({i} : Finset I) (fun _ => a)
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h
  simp only [ProbDist.map]
  exact (Finset.sum_congr rfl (fun f _ => by split_ifs <;> simp)).trans h

private theorem cloudBookLaw_map_pair (P : ProbDist A) {i j : I} (hij : i ≠ j) :
    (cloudBookLaw (I := I) P).map (fun f => (f i,f j)) = P.prod P := by
  apply probDist_eq_of_pmf
  intro a
  have h := cloudBookLaw_assigned_mass P ({i,j} : Finset I) (fun k => if k = i then a.1 else a.2)
  have htest (f : I → A) :
      (∀ k ∈ ({i,j} : Finset I), f k = (if k = i then a.1 else a.2)) ↔
        (f i,f j) = a := by
    simp [Ne.symm hij, Prod.ext_iff]
  simp_rw [htest] at h
  simp only [Finset.prod_pair hij, ite_eq_right hij.symm] at h
  unfold ProbDist.map ProbDist.prod
  dsimp only
  exact (Finset.sum_congr rfl (fun f _ => by split_ifs <;> simp)).trans h

set_option maxHeartbeats 800000 in
/-- The finite independent-cloud packing average. The local loss depends
only on the transmitted center and the private indices. The second term
counts spurious compatibility with each other center in the codebook. -/
theorem exists_cloud_book_packing {M : ℕ} [NeZero M] {J : Type*} [Fintype J] [Nonempty J]
    (P : ProbDist A) (loss : A → J → ℝ) (hit : A → A → J → ℝ) (B : ℝ)
    (hB : ∀ a j, ∑ a', P.pmf a' * hit a a' j ≤ B) :
    ∃ C : Fin M → A,
      (∑ m, ∑ j, (loss (C m) j + ∑ m' ∈ Finset.univ.erase m, hit (C m) (C m') j)) /
        ((M : ℝ) * Fintype.card J) ≤
      (∑ j, ∑ a, P.pmf a * loss a j) / (Fintype.card J : ℝ) + ((M : ℝ)-1)*B := by
  let Q := cloudBookLaw (I := Fin M) P
  let N : ℝ := Fintype.card J
  let score (C : Fin M → A) :=
    ∑ m, ∑ j, (loss (C m) j + ∑ m' ∈ Finset.univ.erase m, hit (C m) (C m') j)
  let E := ∑ j, ∑ a, P.pmf a * loss a j
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hlocal (m : Fin M) (j : J) :
      ∑ C, Q.pmf C * loss (C m) j = ∑ a, P.pmf a * loss a j := by
    rw [sum_pmf_mul_comp Q (fun C => C m) (fun a => loss a j),
      show Q.map (fun C => C m) = P from cloudBookLaw_map_apply P m]
  have hwrong (m m' : Fin M) (hm : m' ≠ m) (j : J) :
      ∑ C, Q.pmf C * hit (C m) (C m') j ≤ B := by
    rw [sum_pmf_mul_comp Q (fun C => (C m,C m')) (fun ab => hit ab.1 ab.2 j),
      show Q.map (fun C => (C m,C m')) = P.prod P from cloudBookLaw_map_pair P hm.symm,
      Fintype.sum_prod_type]
    change (∑ a, ∑ a', (P.pmf a * P.pmf a') * hit a a' j) ≤ B
    simp only [mul_assoc, ← Finset.mul_sum]
    refine (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hB a j) (P.nonneg a))).trans_eq ?_
    rw [← Finset.sum_mul, P.sum_one, one_mul]
  have hcost (m : Fin M) (j : J) :
      (∑ C, Q.pmf C * (loss (C m) j + ∑ m' ∈ Finset.univ.erase m, hit (C m) (C m') j)) ≤
        (∑ a, P.pmf a * loss a j) + ((M : ℝ)-1)*B := by
    simp only [mul_add, Finset.sum_add_distrib, hlocal]
    apply add_le_add le_rfl
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun m' hm' => hwrong m m' (Finset.mem_erase.mp hm').1 j)).trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ m),
      Finset.card_univ, Fintype.card_fin]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)), Nat.cast_one]
  have hnum : ∑ C, Q.pmf C * score C ≤ (M : ℝ) * (E + N * ((M : ℝ)-1) * B) := by
    calc
      _ = ∑ m, ∑ j, ∑ C, Q.pmf C * (loss (C m) j + ∑ m' ∈ Finset.univ.erase m, hit (C m) (C m') j) := by
        simp_rw [score, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun m _ => Finset.sum_comm)
      _ ≤ ∑ _m : Fin M, ∑ j, ((∑ a, P.pmf a * loss a j) + ((M : ℝ)-1)*B) :=
        Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun j _ => hcost m j))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, Fintype.card_fin, E, N, mul_assoc]
        ring
  obtain ⟨C,_,hC⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin M → A))
    score (by
      have hne : Nonempty A := by
        by_contra h
        have : IsEmpty A := not_nonempty_iff.mp h
        simpa using P.sum_one
      exact Finset.univ_nonempty)
  refine ⟨C, ?_⟩
  have hmin : (∑ C', Q.pmf C' * score C) ≤ ∑ C', Q.pmf C' * score C' :=
    Finset.sum_le_sum (fun C' hC' => mul_le_mul_of_nonneg_left (hC C' hC') (Q.nonneg C'))
  rw [← Finset.sum_mul, Q.sum_one, one_mul] at hmin
  apply (div_le_iff₀ (mul_pos hM hN)).mpr
  refine (hmin.trans hnum).trans_eq ?_
  field_simp [hN.ne']
  ring

section Concatenation

variable {X Y₁ Y₂ : Type*} [Fintype X] [Fintype Y₁] [Fintype Y₂]

private theorem broadcast_power_append (W : BroadcastChannel X Y₁ Y₂) {n₁ n₂ : ℕ}
    (x₁ : Fin n₁ → X) (x₂ : Fin n₂ → X) (y₁ : Fin n₁ → Y₁ × Y₂) (y₂ : Fin n₂ → Y₁ × Y₂) :
    (W.power (n₁+n₂)).trans (Fin.append x₁ x₂) (Fin.append y₁ y₂) =
      (W.power n₁).trans x₁ y₁ * (W.power n₂).trans x₂ y₂ := by
  change (∏ i, W.trans (Fin.append x₁ x₂ i) (Fin.append y₁ y₂ i)) = _
  rw [Fin.prod_univ_add]
  simp [DMC.power]

/-- A joint error from two independent channel blocks is bounded by the
individual bad events and a nonnegative bound on the remaining indicator. -/
theorem concat_commonPrivate_errorAt_le (W : BroadcastChannel X Y₁ Y₂) {n₁ n₂ M₀ M₁ M₂ : ℕ}
    (C : CommonPrivateCode W (n₁+n₂) M₀ M₁ M₂) (m : Fin M₀ × Fin M₁ × Fin M₂)
    (x₁ : Fin n₁ → X) (x₂ : Fin n₂ → X) (hx : C.encode m = Fin.append x₁ x₂)
    (bad₁ : (Fin n₁ → Y₁ × Y₂) → Prop) (bad₂ : (Fin n₂ → Y₁ × Y₂) → Prop)
    (extra : ℝ) (he : 0 ≤ extra)
    (h : ∀ (y₁ : Fin n₁ → Y₁ × Y₂) (y₂ : Fin n₂ → Y₁ × Y₂),
      ¬ (C.decode₁ (fun i => (Fin.append y₁ y₂ i).1) = (m.1,m.2.1) ∧
         C.decode₂ (fun i => (Fin.append y₁ y₂ i).2) = (m.1,m.2.2)) →
      ¬ bad₁ y₁ → ¬ bad₂ y₂ → 1 ≤ extra) :
    C.errorAt m ≤
      (∑ y, if bad₁ y then (W.power n₁).trans x₁ y else 0) +
      (∑ y, if bad₂ y then (W.power n₂).trans x₂ y else 0) + extra := by
  let p₁ := (W.power n₁).trans x₁
  let p₂ := (W.power n₂).trans x₂
  let e₁ y := if bad₁ y then (1 : ℝ) else 0
  let e₂ y := if bad₂ y then (1 : ℝ) else 0
  unfold CommonPrivateCode.errorAt
  rw [← (Fin.appendEquiv (α := Y₁ × Y₂) n₁ n₂).sum_comp, Fintype.sum_prod_type]
  have hone₁ : ∑ y, p₁ y = 1 := (W.power n₁).sum_one x₁
  have hone₂ : ∑ y, p₂ y = 1 := (W.power n₂).sum_one x₂
  calc
    _ ≤ ∑ y₁, ∑ y₂, p₁ y₁ * p₂ y₂ * (e₁ y₁ + e₂ y₂ + extra) := by
      refine Finset.sum_le_sum (fun y₁ _ => Finset.sum_le_sum (fun y₂ _ => ?_))
      simp only [Fin.appendEquiv, Equiv.coe_fn_mk, hx, broadcast_power_append]
      change (if C.decode₁ (fun i => (Fin.append y₁ y₂ i).1) = (m.1,m.2.1) ∧
        C.decode₂ (fun i => (Fin.append y₁ y₂ i).2) = (m.1,m.2.2) then 0 else p₁ y₁ * p₂ y₂) ≤ _
      have hnn := mul_nonneg ((W.power n₁).nonneg x₁ y₁) ((W.power n₂).nonneg x₂ y₂)
      split_ifs with hg
      · exact mul_nonneg hnn (add_nonneg (add_nonneg (by dsimp [e₁]; split_ifs <;> norm_num)
          (by dsimp [e₂]; split_ifs <;> norm_num)) he)
      · have hle : 1 ≤ e₁ y₁ + e₂ y₂ + extra := by
          by_cases hb₁ : bad₁ y₁
          · have h₂ : 0 ≤ e₂ y₂ := by dsimp [e₂]; split_ifs <;> norm_num
            simp only [e₁, hb₁, ite_true]
            linarith
          · by_cases hb₂ : bad₂ y₂
            · simp only [e₁, e₂, hb₁, hb₂, ite_true, ite_false]
              linarith
            · simpa [e₁,e₂,hb₁,hb₂] using h y₁ y₂ hg hb₁ hb₂
        exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hle hnn)
    _ = _ := by
      have hp₁ (y : Fin n₁ → Y₁ × Y₂) : p₁ y * e₁ y = if bad₁ y then p₁ y else 0 := by
        simp [e₁, mul_ite]
      have hp₂ (y : Fin n₂ → Y₁ × Y₂) : p₂ y * e₂ y = if bad₂ y then p₂ y else 0 := by
        simp [e₂, mul_ite]
      have hh (y₁ : Fin n₁ → Y₁ × Y₂) (y₂ : Fin n₂ → Y₁ × Y₂) :
          p₁ y₁ * p₂ y₂ * (e₁ y₁ + e₂ y₂ + extra) =
            (p₁ y₁ * e₁ y₁) * p₂ y₂ + p₁ y₁ * (p₂ y₂ * e₂ y₂) +
              p₁ y₁ * (p₂ y₂ * extra) := by ring
      simp only [hh, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hone₁, hone₂, one_mul, mul_one, hp₁, hp₂]
      rfl

end Concatenation

end InfoTheory.PaperProofs.CorrelatedSourcesBcSeparation
