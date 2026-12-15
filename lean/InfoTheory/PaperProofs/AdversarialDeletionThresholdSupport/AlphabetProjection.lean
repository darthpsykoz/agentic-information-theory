import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.OperationalRate
import InfoTheory.PaperProofs.AdversarialDeletionThresholdSupport.MultiClass

/-! Two-symbol projection for the finite q-ary deletion problem. -/
noncomputable section
namespace InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
open Filter Finset
open scoped List

variable {α : Type*} [Fintype α] [DecidableEq α] {n m L t s : ℕ}

def decode (p : α × α) (x : Bool) : α := if x then p.1 else p.2

omit [Fintype α] in
theorem pair_subword (a b : α) (hne : a ≠ b) (w : List α) :
    ∃ z : List Bool, z.length = w.count a + w.count b ∧ z.map (decode (a,b)) <+ w := by
  induction w with
  | nil => exact ⟨[],rfl,List.Sublist.refl _⟩
  | cons c w ih =>
    obtain ⟨z,hz,hy⟩ := ih
    by_cases ha : c = a
    · subst c
      refine ⟨true :: z,?_,hy.cons_cons a⟩
      simp [hne,hz,Nat.add_right_comm]
    by_cases hb : c = b
    · subst c
      refine ⟨false :: z,?_,hy.cons_cons b⟩
      simp [Ne.symm hne,hz,Nat.add_assoc]
    exact ⟨z,by simp [ha,hb,hz],hy.cons c⟩

theorem two_symbols (hq : 2 ≤ Fintype.card α) (w : List α) :
    ∃ p : α × α, ∃ z : List Bool, 2*w.length ≤ Fintype.card α*z.length ∧
      z.map (decode p) <+ w := by
  have hu : (univ : Finset α).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨a,ha,hmax⟩ := exists_max_image univ (fun x => w.count x) hu
  have hr : (univ.erase a).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem ha,card_univ]; omega)
  obtain ⟨b,hb,hb'⟩ := exists_max_image _ (fun x => w.count x) hr
  have hba : w.count b ≤ w.count a := hmax b (mem_univ _)
  obtain ⟨z,hz,hy⟩ := pair_subword a b (Ne.symm (mem_erase.mp hb).1) w
  refine ⟨(a,b),z,?_,hy⟩
  have total : ∑ x, w.count x = w.length := by
    clear hmax hb' hba hz hy
    induction w with
    | nil => simp
    | cons c w ih =>
      simp [List.count_cons,sum_add_distrib,ih]
  have hrest := sum_le_sum hb'
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem ha,card_univ] at hrest
  rw [← add_sum_erase _ _ ha] at total
  rw [hz]
  have he : Fintype.card α = Fintype.card α - 1 + 1 := by omega
  have hh := Nat.mul_le_mul_left (Fintype.card α - 2) hba
  have hq' : Fintype.card α - 1 = Fintype.card α - 2 + 1 := by omega
  rw [he,hq'] at hrest ⊢
  simp only [Nat.cast_id,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul,Nat.mul_add] at hrest ⊢
  omega

omit [Fintype α] in
theorem projected_size (C : Finset (List α)) (hC : DeletionListDecodable C n t L)
    (S : Finset (List α)) (hs : S ⊆ C) (p : α × α) (π : List α → List Bool)
    (hπ : ∀ w ∈ S, (π w).length = m ∧ (π w).map (decode p) <+ w)
    (hkeep : n-t ≤ m-s) : S.card ≤ maxDeletionListSize Bool m s L * L := by
  have bound (z : List Bool) (hz : m-s ≤ z.length) :
      (S.filter fun w => z <+ π w).card ≤ L := by
    refine commonSubsequence_card_le_of_listDecodable α hC (Subset.trans (filter_subset _ _) hs)
      (y:=z.map (decode p)) (by simpa using hkeep.trans hz) ?_
    intro w hw
    obtain ⟨hw',hsub⟩ := mem_filter.mp hw
    exact (hsub.map (decode p)).trans (hπ w hw').2
  have hcode : DeletionListDecodable (S.image π) m s L := by
    constructor
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      exact (hπ w hw).1
    · intro z hz
      have hsub : ((S.image π).filter fun u => z <+ u) ⊆
          (S.filter fun w => z <+ π w).image π := by
        intro u hu
        obtain ⟨hu',hh⟩ := mem_filter.mp hu
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hu'
        exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,hh⟩,rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans (bound z hz.ge))
  have hcard := card_le_maxDeletionListSize Bool hcode
  calc
    _ = ∑ z ∈ S.image π, (S.filter fun w => π w = z).card := card_eq_sum_card_image π S
    _ ≤ ∑ _z ∈ S.image π, L := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
      apply le_trans _ (bound (π w) (by rw [(hπ w hw).1]; omega))
      exact card_le_card fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,
        by rw [(mem_filter.mp hu).2]⟩
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right L hcard

/-- Pigeonhole over ordered pairs. The constant factor q² L suffices,
even with arbitrary ties and repeated binary projections. -/
theorem alphabet_transfer (α : Type*) [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) (hm : Fintype.card α*(m-1) < 2*n)
    (hkeep : n-t ≤ m-s) :
    maxDeletionListSize α n t L ≤ maxDeletionListSize Bool m s L * (Fintype.card α ^ 2 * L) := by
  obtain ⟨C,hC,hcard⟩ := exists_maxDeletionListSize_code α n t L
  choose p z hz hsub using two_symbols hq
  let π (w : List α) := (z w).take m
  rw [← hcard,card_eq_sum_card_fiberwise (t:=univ) (f:=p) (fun w _ => mem_univ _)]
  calc
    _ ≤ ∑ _i : α × α, maxDeletionListSize Bool m s L * L := by
      apply sum_le_sum
      intro i _
      apply projected_size C hC _ (filter_subset _ _) i π _ hkeep
      intro w hw
      obtain ⟨hw',hp⟩ := mem_filter.mp hw
      have hh := hz w
      rw [hC.1 w hw'] at hh
      have hlen : m ≤ (z w).length := by
        by_contra! h
        exact (hm.trans_le hh).not_ge (Nat.mul_le_mul_left _ (by omega))
      refine ⟨by simp [π,List.length_take,min_eq_left hlen],?_⟩
      rw [← hp]
      exact ((List.take_sublist m (z w)).map _).trans (hsub w)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_id]; ring

theorem projection_round {q : ℕ} (hq : 2 ≤ q) (hn : 0 < n) {β δ : ℝ}
    (hb₀ : 0 ≤ β) (hb : β ≤ 1) (hd : δ ≤ 1) (h : (1-δ)*q ≤ 2*(1-β)) :
    let m := ⌈2*(n:ℝ)/q⌉₊
    q*(m-1) < 2*n ∧ m ≤ n ∧ n-⌊δ*n⌋₊ ≤ m-⌊β*m⌋₊ := by
  let m := ⌈2*(n:ℝ)/q⌉₊
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by positivity
  have hce : 2*(n:ℝ) ≤ (m:ℝ)*q := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  refine ⟨?_,?_,nat_sub_floor_le_of_common_length hd ?_⟩
  · have hlt : (m:ℝ) < 2*(n:ℝ)/q + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh := (lt_div_iff₀ hp).mp (show (m:ℝ)-1 < 2*(n:ℝ)/q by linarith)
    rw [mul_comm] at hh
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub (show 1 ≤ m from hm)] at hh
    change q*(m-1) < 2*n
    exact_mod_cast hh
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hp,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right hq' (by positivity)
  · have hs : ⌊β*m⌋₊ ≤ m := Nat.floor_le_of_le
      (mul_le_of_le_one_left (Nat.cast_nonneg m) hb)
    have hβ : (1-β)*m ≤ ((m-⌊β*m⌋₊:ℕ):ℝ) := by
      rw [Nat.cast_sub hs]
      linarith only [Nat.floor_le (show 0 ≤ β*m by positivity)]
    apply le_trans _ hβ
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hce (sub_nonneg.mpr hb)]

open InfoTheory

/-- Absorb the alphabet and projection multiplicities into the extra
power of log n. The binary radius may equal its closed endpoint. -/
theorem projection_bound (α : Type*) [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) (hL : 1 ≤ L) {β δ A : ℝ}
    (hb : β ∈ Set.Icc (0:ℝ) 1) (hd : δ ≤ 1) (h : (1-δ)*Fintype.card α ≤ 2*(1-β))
    (hA : ∀ᶠ m : ℕ in atTop, (maxDeletionListSize Bool m ⌊β*m⌋₊ L:ℝ) ≤
      2^(log2 (m:ℝ)^A)) :
    ∃ A' : ℝ, ∀ᶠ n : ℕ in atTop,
      (maxDeletionListSize α n ⌊δ*n⌋₊ L:ℝ) ≤ 2^(log2 (n:ℝ)^A') := by
  let q := Fintype.card α
  let A₀ := max A 0
  have hqpos : 0 < q := by unfold q; omega
  have hA₀ : 0 ≤ A₀ := le_max_right _ _
  obtain ⟨M,hM⟩ := eventually_atTop.mp hA
  refine ⟨A₀+1,?_⟩
  filter_upwards [class_budget hA₀ (show 0 < q^2*L by positivity),
    eventually_ge_atTop (q*(M+2))] with n hbudget hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  let m := ⌈2*(n:ℝ)/q⌉₊
  obtain ⟨hwidth,hle,hkeep⟩ := projection_round hq hn' hb.1 hb.2 hd h
  have hh : M+2 ≤ m := by
    have hh' : (q:ℝ)*(M+2:ℝ) ≤ n := by exact_mod_cast hn
    have hce : 2*(n:ℝ) ≤ (m:ℝ)*q := (div_le_iff₀ (by positivity : 0 < (q:ℝ))).mp (Nat.le_ceil _)
    have he : (M:ℝ)+2 ≤ m := by
      apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ) by positivity)
      linarith
    exact_mod_cast he
  have hmn : (m:ℝ) ≤ n := Nat.cast_le.mpr hle
  have hmp : (2:ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hlog : (1:ℝ) ≤ Real.logb 2 m := by
    simpa [Real.logb_self_eq_one (b:=2) (by norm_num)] using
      Real.logb_le_logb_of_le (b:=2) (by norm_num) (by norm_num : (0:ℝ) < 2) hmp
  have hl := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by linarith : (0:ℝ) < m) hmn
  have hx : (log2 (m:ℝ))^A ≤ (Real.logb 2 n)^A₀ := by
    change (Real.logb 2 m)^A ≤ _
    exact (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left A 0)).trans
      (Real.rpow_le_rpow (by linarith) hl hA₀)
  have he := alphabet_transfer (L:=L) α hq hwidth hkeep
  apply le_trans (Nat.cast_le (α:=ℝ) |>.mpr he)
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right ((hM m (by omega)).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx))
      (Nat.cast_nonneg _)).trans hbudget

/-- Multiplication of ε by a fixed factor does not change the leading
coefficient in the list-size lower bound. -/
theorem rescale_log_ratio {C κ κ' : ℝ} (hC : 1 ≤ C) (hk : 0 < κ) (hk' : κ < κ') :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0:ℝ) ε₀,
      κ * Real.log (1/ε) / Real.log (Real.log (1/ε)) ≤
        κ' * Real.log (1/(C*ε)) / Real.log (Real.log (1/(C*ε))) := by
  let R := max (2+Real.log C) (κ'*Real.log C/(κ'-κ))
  refine ⟨Real.exp (-R),Real.exp_pos _,?_⟩
  intro ε hε
  have hpos : 0 < C := by linarith
  have hlog := Real.log_nonneg hC
  have hh : R < Real.log (1/ε) := by
    have hh' := Real.log_lt_log hε.1 hε.2
    rw [Real.log_exp] at hh'
    rw [one_div,Real.log_inv]
    linarith
  have h₁ := (le_max_left _ _).trans_lt hh
  have h₂ := (div_lt_iff₀ (sub_pos.mpr hk')).mp ((le_max_right _ _).trans_lt hh)
  have he : Real.log (1/(C*ε)) = Real.log (1/ε) - Real.log C := by
    rw [one_div,Real.log_inv,Real.log_mul hpos.ne' hε.1.ne',one_div,Real.log_inv]
    ring
  have hsmall : 1 < Real.log (1/(C*ε)) := by linarith
  have hc : Real.log (1/(C*ε)) ≤ Real.log (1/ε) := by linarith
  refine div_le_div₀ (mul_nonneg (hk.trans hk').le (by linarith)) ?_ (Real.log_pos hsmall)
    (Real.log_le_log (by linarith) hc)
  rw [he]
  linarith only [h₂]

run_cmd do
  for result in #[``pair_subword, ``two_symbols, ``projected_size, ``alphabet_transfer, ``projection_round, ``projection_bound, ``rescale_log_ratio] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.AdversarialDeletionThreshold.Rotation
